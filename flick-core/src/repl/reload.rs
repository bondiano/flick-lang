//! Incremental `:reload` planning, scheme-subsumption checking, dependent
//! session phrase analysis, and error-fingerprint deduplication.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};
use std::path::PathBuf;

use super::Session;
use super::project_load::LoadedModuleState;
use super::project_scope::build_private_view;
use crate::diagnostics::{Diagnostic, Severity};
use crate::iface::{Export, Interface, Namespace};
use crate::project::{Compilation, Compiled, Host, normalize};
use crate::sort::filled;
use crate::source::FileId;
use crate::types::hot_swap::check_scheme_subsumes;
use crate::types::{Type, builtins_of, show_signature};

/// Monotonic revision counter for accepted project / `:load` state in a REPL [`Session`].
///
/// Starts at [`ProjectRevision::NONE`] (`0`) before any project or file is
/// accepted, becomes [`ProjectRevision::INITIAL`] (`1`) on the first accepted
/// load, and increments strictly once per accepted reload or full-reload commit.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProjectRevision(u64);

impl ProjectRevision {
    /// Revision before any project or file has been accepted.
    pub const NONE: Self = Self(0);

    /// First accepted project revision.
    pub const INITIAL: Self = Self(1);

    /// Constructs a project revision from its raw counter value.
    #[must_use]
    pub const fn new(value: u64) -> Self {
        Self(value)
    }

    /// Returns the raw monotonic revision counter.
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }

    /// Returns `true` once at least one project or file revision has been accepted.
    #[must_use]
    pub const fn is_loaded(self) -> bool {
        self.0 > 0
    }

    /// Returns the next monotonic revision.
    #[must_use]
    pub const fn next(self) -> Self {
        Self(self.0.checked_add(1).expect("project revision overflow"))
    }
}

impl fmt::Display for ProjectRevision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "rev {}", self.0)
    }
}

/// One changed definition whose type or shape cannot be hot-swapped in place.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IncompatibleDef {
    pub module: String,
    pub name: String,
    pub reason: String,
}

/// One committed REPL phrase (`<repl:N>`) that depends on an incompatibly
/// changed module or definition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DependentPhrase {
    /// 1-based phrase number (`<repl:N>`).
    pub phrase_number: usize,
    pub module: String,
    pub preview: String,
}

/// One value binding in a reloaded module eligible for live hot swap or
/// incremental load.
#[derive(Debug, Clone)]
pub struct HotSwapTarget {
    pub module: String,
    pub name: String,
    pub scheme: Type,
    /// True when the binding did not exist before this reload.
    pub is_new: bool,
}

/// Structured outcome of [`Session::plan_reload`].
pub enum ReloadPlan {
    /// No loaded module changed; all tracked modules were reused from cache.
    Unchanged { reused_modules: Vec<String> },
    /// Only test files changed. Nothing in the session runs them, so the plan
    /// already accepted them as `revision`.
    TestsAccepted {
        revision: ProjectRevision,
        /// The changed test files, as the host shows them.
        files: Vec<String>,
        reused_modules: Vec<String>,
    },
    /// Re-checking failed; the previous loaded versions remain active.
    CompileError {
        diagnostics: Vec<Diagnostic>,
        /// True when the exact same broken state was already reported.
        already_reported: bool,
    },
    /// Every changed definition is type-compatible and can be hot-swapped live.
    HotSwap {
        compilation: Compilation,
        diagnostics: Vec<Diagnostic>,
        changed_modules: Vec<String>,
        reused_modules: Vec<String>,
        targets: Vec<HotSwapTarget>,
        updated_interfaces: Vec<Interface>,
    },
    /// At least one changed definition is incompatible with the live session.
    /// Old definitions stay active until the caller confirms a full reload.
    Incompatible {
        compilation: Compilation,
        diagnostics: Vec<Diagnostic>,
        changed_modules: Vec<String>,
        reused_modules: Vec<String>,
        incompatible: Vec<IncompatibleDef>,
        dependent_phrases: Vec<DependentPhrase>,
    },
}

impl Session {
    /// Re-checks tracked project and `:load`ed files via the persistent
    /// [`crate::project::ModuleCache`] and classifies the reload plan.
    pub fn plan_reload(&mut self) -> ReloadPlan {
        self.plan_reload_with_roots(None)
    }

    /// Like [`Session::plan_reload`], optionally refreshing `project_roots`
    /// with a newly discovered set of source files (for example when a new
    /// `.fl` file is added to a watched project).
    #[expect(
        clippy::too_many_lines,
        reason = "single-pass reload classifier over cached and re-checked modules"
    )]
    pub fn plan_reload_with_roots(
        &mut self,
        refreshed_project_roots: Option<&[PathBuf]>,
    ) -> ReloadPlan {
        let mut roots = Vec::new();
        if let Some(fresh) = refreshed_project_roots {
            for p in fresh {
                let norm = normalize(p);
                if !roots.contains(&norm) {
                    roots.push(norm);
                }
            }
            for p in &self.loaded_files {
                if !roots.contains(p) {
                    roots.push(p.clone());
                }
            }
        } else {
            roots = self.tracked_roots();
        }
        if roots.is_empty() {
            return ReloadPlan::Unchanged {
                reused_modules: Vec::new(),
            };
        }

        self.cache.explain(true);
        let (diagnostics, compilation) = self.compile_roots(&roots, true, false);
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            let fp = self.error_fingerprint(&roots, &diagnostics);
            let already_reported = self.last_failed_reload_fingerprint.as_deref() == Some(&fp);
            self.last_failed_reload_fingerprint = Some(fp);
            return ReloadPlan::CompileError {
                diagnostics,
                already_reported,
            };
        }
        self.last_failed_reload_fingerprint = None;

        let reasons: BTreeMap<String, String> = filled(self.cache.reasons());
        let stages_by_class = self.target.as_ref().and_then(|t| t.rt).unwrap_or(true);
        let builtin_ifaces = builtins_of(stages_by_class);
        let all_interfaces: Vec<Interface> = compilation
            .modules
            .iter()
            .filter(|m| !m.name.starts_with("Repl.") && !m.test)
            .map(|m| build_private_view(&m.interface, &m.declarations))
            .collect();

        let mut reused_modules = Vec::new();
        let mut changed_modules = Vec::new();
        let mut targets = Vec::new();
        let mut updated_interfaces = Vec::new();
        let mut incompatible = Vec::new();
        let mut incompatible_modules = BTreeSet::new();

        for compiled in &compilation.modules {
            if compiled.name.starts_with("Repl.") || compiled.test {
                continue;
            }
            let Some(old) = self.loaded_modules.get(&compiled.name) else {
                changed_modules.push(compiled.name.clone());
                updated_interfaces.push(build_private_view(
                    &compiled.interface,
                    &compiled.declarations,
                ));
                collect_new_module_targets(compiled, &mut targets);
                continue;
            };
            let was_reused = reasons.get(&compiled.name).is_some_and(|r| r == "reused");
            if was_reused && module_unchanged(old, compiled) {
                reused_modules.push(compiled.name.clone());
                continue;
            }
            if module_unchanged(old, compiled) {
                reused_modules.push(compiled.name.clone());
                continue;
            }
            changed_modules.push(compiled.name.clone());
            updated_interfaces.push(build_private_view(
                &compiled.interface,
                &compiled.declarations,
            ));
            let type_incompat = diff_module(
                old,
                compiled,
                &all_interfaces,
                builtin_ifaces,
                &mut targets,
                &mut incompatible,
            );
            if type_incompat {
                incompatible_modules.insert(compiled.name.clone());
            }
        }

        if changed_modules.is_empty() {
            let files = self.changed_tests();
            if files.is_empty() {
                return ReloadPlan::Unchanged { reused_modules };
            }
            let revision = self.commit_loaded_compilation(&compilation);
            return ReloadPlan::TestsAccepted {
                revision,
                files,
                reused_modules,
            };
        }
        if !incompatible.is_empty() {
            let dependent_phrases =
                self.find_dependent_phrases(&incompatible, &incompatible_modules);
            return ReloadPlan::Incompatible {
                compilation,
                diagnostics,
                changed_modules,
                reused_modules,
                incompatible,
                dependent_phrases,
            };
        }
        ReloadPlan::HotSwap {
            compilation,
            diagnostics,
            changed_modules,
            reused_modules,
            targets,
            updated_interfaces,
        }
    }

    fn error_fingerprint(&self, roots: &[PathBuf], diagnostics: &[Diagnostic]) -> String {
        let host = self.session_host();
        let mut out = String::new();
        for root in roots {
            let _ = write!(out, "F:{}=", root.display());
            if let Ok(bytes) = host.read(root) {
                // FNV-1a 64-bit over raw file bytes to detect any edit cleanly.
                let mut h: u64 = 0xcbf2_9ce4_8422_2325;
                for &b in &bytes {
                    h ^= u64::from(b);
                    h = h.wrapping_mul(0x0100_0000_01b3);
                }
                let _ = writeln!(out, "{h:016x}:{}", bytes.len());
            } else {
                out.push_str("<missing>\n");
            }
        }
        for d in diagnostics {
            if d.severity == Severity::Error {
                let _ = writeln!(out, "D:{}:{}", d.code, d.message);
            }
        }
        out
    }

    pub(super) fn find_dependent_phrases(
        &self,
        incompatible: &[IncompatibleDef],
        incompatible_modules: &BTreeSet<String>,
    ) -> Vec<DependentPhrase> {
        let mut dirty_globals: BTreeSet<(String, String)> = filled(
            incompatible
                .iter()
                .map(|d| (d.module.clone(), d.name.clone())),
        );
        let mut dirty_modules: BTreeSet<String> = incompatible_modules.clone();
        let mut dependent_indices: Vec<usize> = Vec::new();

        for (idx, phrase) in self.phrases.iter().enumerate() {
            let references_dirty = phrase.deps.iter().any(|(m, n)| {
                dirty_globals.contains(&(m.clone(), n.clone())) || dirty_modules.contains(m)
            });
            if references_dirty {
                dependent_indices.push(idx);
                dirty_modules.insert(phrase.module.clone());
                for exp in &phrase.names {
                    dirty_globals.insert((phrase.module.clone(), exp.entity.name.clone()));
                }
            }
        }

        dependent_indices
            .into_iter()
            .map(|idx| {
                let phrase = &self.phrases[idx];
                let raw = self.sources.get(phrase.input).text.as_str();
                let preview = first_line_preview(raw);
                DependentPhrase {
                    phrase_number: idx + 1,
                    module: phrase.module.clone(),
                    preview,
                }
            })
            .collect()
    }
}

/// Formats a concise human-readable report describing incompatible definitions
/// and every dependent session phrase (`<repl:N>`).
#[must_use]
pub fn format_incompatible_report(
    incompatible: &[IncompatibleDef],
    dependents: &[DependentPhrase],
) -> String {
    let mut out = String::from("cannot hot-swap due to incompatible change(s):\n");
    for def in incompatible {
        let _ = writeln!(out, "  - {}.{}: {}", def.module, def.name, def.reason);
    }
    if !dependents.is_empty() {
        out.push_str("affected session phrases:\n");
        for dep in dependents {
            if dep.preview.is_empty() {
                let _ = writeln!(out, "  - <repl:{}>", dep.phrase_number);
            } else {
                let _ = writeln!(out, "  - <repl:{}>: {}", dep.phrase_number, dep.preview);
            }
        }
    }
    out.push_str("previous definitions remain active until a full reload is confirmed.");
    out
}

pub(super) fn module_unchanged(old: &LoadedModuleState, new: &Compiled) -> bool {
    if old.interface != *new.interface || *old.declarations != *new.declarations {
        return false;
    }
    if old.file == new.file {
        return old.ir == new.ir;
    }
    let mut old_ir = (*old.ir).clone();
    old_ir.each_span_mut(&mut |span| {
        if span.file == old.file {
            span.file = FileId::default();
        }
    });
    let mut new_ir = (*new.ir).clone();
    new_ir.each_span_mut(&mut |span| {
        if span.file == new.file {
            span.file = FileId::default();
        }
    });
    old_ir == new_ir
}

fn collect_new_module_targets(compiled: &Compiled, targets: &mut Vec<HotSwapTarget>) {
    for export in &compiled.declarations.exports {
        if export.entity.namespace != Namespace::Value {
            continue;
        }
        if let Some(scheme) = &export.scheme {
            targets.push(HotSwapTarget {
                module: compiled.name.clone(),
                name: export.entity.name.clone(),
                scheme: scheme.clone(),
                is_new: true,
            });
        }
    }
}

pub(super) fn diff_module(
    old: &LoadedModuleState,
    new: &Compiled,
    all_interfaces: &[Interface],
    builtins: &[Interface],
    targets: &mut Vec<HotSwapTarget>,
    incompatible: &mut Vec<IncompatibleDef>,
) -> bool {
    let mut type_changed = false;
    // 1. Non-value definitions (types, constructors, classes, services, effects).
    let old_non_val = non_value_exports(&old.declarations);
    let new_non_val = non_value_exports(&new.declarations);
    for ((ns, name), old_exp) in &old_non_val {
        match new_non_val.get(&(*ns, name.clone())) {
            None => {
                type_changed = true;
                incompatible.push(IncompatibleDef {
                    module: new.name.clone(),
                    name: name.clone(),
                    reason: "type/constructor definition removed".to_owned(),
                });
            }
            Some(new_exp)
                if old_exp.scheme != new_exp.scheme
                    || old_exp.parent != new_exp.parent
                    || old_exp.definition != new_exp.definition =>
            {
                type_changed = true;
                incompatible.push(IncompatibleDef {
                    module: new.name.clone(),
                    name: name.clone(),
                    reason: "type/constructor definition changed".to_owned(),
                });
            }
            Some(_) => {}
        }
    }

    // 2. Value definitions (exact scheme subsumption check).
    let old_vals = value_exports(&old.declarations);
    let new_vals = value_exports(&new.declarations);
    for (name, old_scheme) in &old_vals {
        let Some(new_scheme) = new_vals.get(name) else {
            incompatible.push(IncompatibleDef {
                module: new.name.clone(),
                name: name.clone(),
                reason: "definition removed".to_owned(),
            });
            continue;
        };
        if let Err(err) = check_scheme_subsumes(new_scheme, old_scheme, all_interfaces, builtins) {
            incompatible.push(IncompatibleDef {
                module: new.name.clone(),
                name: name.clone(),
                reason: format!(
                    "type changed from `{}` to `{}` ({err})",
                    show_signature(old_scheme),
                    show_signature(new_scheme)
                ),
            });
        } else {
            targets.push(HotSwapTarget {
                module: new.name.clone(),
                name: name.clone(),
                scheme: new_scheme.clone(),
                is_new: false,
            });
        }
    }
    for (name, new_scheme) in &new_vals {
        if !old_vals.contains_key(name) {
            targets.push(HotSwapTarget {
                module: new.name.clone(),
                name: name.clone(),
                scheme: new_scheme.clone(),
                is_new: true,
            });
        }
    }
    type_changed
}

fn value_exports(iface: &Interface) -> BTreeMap<String, Type> {
    let mut map = BTreeMap::new();
    for export in &iface.exports {
        if export.entity.namespace == Namespace::Value
            && let Some(scheme) = &export.scheme
        {
            map.insert(export.entity.name.clone(), scheme.clone());
        }
    }
    map
}

fn non_value_exports(iface: &Interface) -> BTreeMap<(Namespace, String), Export> {
    let mut map = BTreeMap::new();
    for export in &iface.exports {
        if export.entity.namespace != Namespace::Value {
            map.insert(
                (export.entity.namespace, export.entity.name.clone()),
                export.clone(),
            );
        }
    }
    map
}

pub(super) fn first_line_preview(raw: &str) -> String {
    let line = raw
        .lines()
        .map(str::trim)
        .find(|l| !l.is_empty())
        .unwrap_or("");
    if line.chars().count() <= 60 {
        line.to_owned()
    } else {
        let mut s: String = line.chars().take(57).collect();
        s.push_str("...");
        s
    }
}
