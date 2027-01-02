//! Core `:redef` checking, compatibility verification (`σ_new ≤ σ_old`),
//! dependent-phrase reporting, and `redef-mode` detection on [`Session`].

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::sync::Arc;

use super::let_bang::has_top_let_bang;
use super::project_scope::{build_private_view, collect_ir_global_deps};
use super::redef_migrate::split_redef_migration;
use super::reload::DependentPhrase;
use super::render::{Layout, Space, starts_declaration};
use super::{PhraseOwn, Session};
use crate::diagnostics::{Diagnostic, Severity};
use crate::iface::{Export, Interface, Namespace};
use crate::project::Compilation;
use crate::resolve::{Declared, declarations};
use crate::sort::sort_unstable_dyn;
use crate::source::FileId;
use crate::syntax::parse_repl_phrase;
use crate::types::hot_swap::check_replacement;
use crate::types::{Type, builtins_of, show_signature};

/// One value binding accepted for live hot-swap via `:redef`.
#[derive(Debug, Clone)]
pub struct ValueRedefTarget {
    pub target_module: String,
    pub name: String,
    pub old_scheme: Type,
    pub new_scheme: Type,
}

impl ValueRedefTarget {
    fn update_exports(&self, exports: &mut [Export]) {
        for export in exports {
            if export.entity.namespace == Namespace::Value
                && export.entity.module == self.target_module
                && export.entity.name == self.name
            {
                export.scheme = Some(self.new_scheme.clone());
            }
        }
    }
}

/// One live state cell selected for atomic migration during `:redef type ... with <fn>`.
#[derive(Debug, Clone)]
pub struct MigratedCellTarget {
    pub source_module: String,
    pub name: String,
    pub is_ref: bool,
    pub old_inner_ty: Type,
    pub new_inner_ty: Type,
}

/// Plan returned by [`Session::plan_redef`] for `:redef <decl> [with <migration>]`.
pub enum RedefPlan {
    /// Compatible value/function redefinition ready for `VmSession::swap_definitions`.
    ValueSwap {
        new_decl_source: String,
        compilation: Compilation,
        check_module: String,
        targets: Vec<ValueRedefTarget>,
        dependents: Vec<DependentPhrase>,
        project_dependents: Vec<String>,
    },
    /// Incompatible value/function type change refused without mutating the session.
    Incompatible {
        target_module: String,
        name: String,
        old_scheme: Type,
        new_scheme: Type,
        reason: String,
        dependents: Vec<DependentPhrase>,
        project_dependents: Vec<String>,
    },
    /// Type redefinition accompanied by a pure `Old -> New` migration function.
    TypeMigration {
        type_name: String,
        old_type_module: String,
        new_decl_source: String,
        check_module: String,
        compilation: Compilation,
        migrate_entry: String,
        migrate_scheme: Type,
        old_type: Type,
        new_type: Type,
        cells: Vec<MigratedCellTarget>,
    },
    /// Value/cell redefinition accompanied by a pure `Old -> New` migration function.
    CellMigration(MigrateCellPlan),
}

/// Plan returned by [`Session::plan_migrate`] for `:migrate <cell> <fn>`.
pub struct MigrateCellPlan {
    pub source_module: String,
    pub name: String,
    pub is_ref: bool,
    pub old_inner_ty: Type,
    pub new_inner_ty: Type,
    pub new_full_ty: Type,
    pub check_module: String,
    pub compilation: Compilation,
    pub migrate_entry: String,
    pub migrate_scheme: Type,
}

impl Session {
    /// Unwraps `Forall` / `Captured` wrappers and extracts `T` if `ty` is `Ref T`.
    #[must_use]
    pub fn unwrap_ref_type(ty: &Type) -> Option<Type> {
        let mut cur = ty;
        loop {
            match cur {
                Type::Forall { body, .. }
                | Type::Captured { ty: body, .. }
                | Type::Bounded { ty: body, .. } => cur = body,
                Type::App { head, arg } => {
                    let is_ref_con = match head.as_ref() {
                        Type::Con { module, name } => {
                            name == "Ref"
                                && (module.is_empty() || module == "Prelude" || module == "Ref")
                        }
                        _ => false,
                    };
                    if is_ref_con {
                        return Some(strip_capture(arg).clone());
                    }
                    return None;
                }
                _ => return None,
            }
        }
    }

    /// Returns `true` when `input` is a plain value/function declaration that
    /// redefines at least one name already defined in the session (used when
    /// `:set redef-mode hotswap` / `:set redef on` is active).
    #[must_use]
    pub fn is_existing_value_redef(&self, input: &str) -> bool {
        let trimmed = input.trim();
        if trimmed.is_empty() || trimmed.starts_with(':') {
            return false;
        }
        let temp_file = FileId::new(0);
        if !starts_declaration(trimmed, temp_file) {
            return false;
        }
        let parsed = parse_repl_phrase(trimmed, temp_file);
        if has_top_let_bang(&parsed.tree) {
            return false;
        }
        let decls = declarations(&parsed.tree, trimmed, temp_file);
        let mut has_value = false;
        let mut any_type = false;
        for d in &decls {
            match d.namespace {
                Namespace::Value => has_value = true,
                Namespace::Type | Namespace::Constructor => any_type = true,
            }
        }
        if !has_value || any_type {
            return false;
        }
        decls
            .iter()
            .filter(|d| d.namespace == Namespace::Value)
            .any(|d| self.lookup_existing_value(&d.name).is_some())
    }

    /// Checks `:redef <declaration> [with <migration>]` against the live session
    /// without committing until the VM swap/migration succeeds.
    #[allow(clippy::too_many_lines)]
    pub fn plan_redef(&mut self, input: &str) -> Result<RedefPlan, Vec<Diagnostic>> {
        let trimmed = input.trim();
        let q = self.next_query_id();
        let file = self.sources.add(format!("<repl:redef:{q}>"), trimmed);
        if trimmed.is_empty() {
            return Err(vec![self.input_error(
                file,
                "expected a declaration after `:redef`".to_owned(),
            )]);
        }

        let (decl_src, mig_opt) = split_redef_migration(trimmed);
        let decl_file = self.sources.add(format!("<repl:redef-decl:{q}>"), decl_src);
        let parsed = parse_repl_phrase(decl_src, decl_file);
        if has_top_let_bang(&parsed.tree) {
            return Err(vec![
                self.input_error(
                    decl_file,
                    "`:redef` does not support `let!`; use `:migrate <cell> <fn>` for live cells"
                        .to_owned(),
                ),
            ]);
        }
        if !starts_declaration(decl_src, decl_file) {
            return Err(vec![
                self.input_error(
                    decl_file,
                    "`:redef` expects a declaration (such as `let f x = ...` or `type S = ...`)"
                        .to_owned(),
                ),
            ]);
        }

        let decls = declarations(&parsed.tree, decl_src, decl_file);
        let mut seen_types = BTreeSet::new();
        let type_names: Vec<String> = decls
            .iter()
            .filter(|d| d.namespace == Namespace::Type)
            .filter(|d| seen_types.insert(d.name.as_str()))
            .map(|d| d.name.clone())
            .collect();
        if !type_names.is_empty() {
            let Some(mig_expr) = mig_opt else {
                return Err(vec![self.input_error(
                    decl_file,
                    format!(
                        "redefining type `{}` requires a migration: `:redef {} with <Old -> New>`",
                        type_names[0], decl_src
                    ),
                )]);
            };
            return self.plan_type_redef_migration(
                q,
                decl_src,
                &type_names[0],
                mig_expr,
                decl_file,
            );
        }

        // A signature paired with its `let` yields two value entries with the
        // same name; deduplicate while preserving declaration order.
        let mut seen_values = BTreeSet::new();
        let value_names: Vec<String> = decls
            .iter()
            .filter(|d| d.namespace == Namespace::Value)
            .filter(|d| seen_values.insert(d.name.as_str()))
            .map(|d| d.name.clone())
            .collect();
        if value_names.is_empty() {
            return Err(vec![self.input_error(
                decl_file,
                "`:redef` found no value or type declaration to redefine".to_owned(),
            )]);
        }

        if let Some(mig_expr) = mig_opt {
            if value_names.len() != 1 {
                return Err(vec![
                    self.input_error(
                        decl_file,
                        "`:redef ... with <migration>` supports redefining one binding at a time"
                            .to_owned(),
                    ),
                ]);
            }
            let plan = self.plan_migrate(&value_names[0], mig_expr)?;
            return Ok(RedefPlan::CellMigration(plan));
        }

        // Resolve each value binding against existing session or loaded project definitions.
        let mut existing: Vec<(String, String, Type)> = Vec::with_capacity(value_names.len());
        for name in &value_names {
            let Some((target_mod, old_scheme)) = self.lookup_existing_value(name) else {
                return Err(vec![self.input_error(
                    decl_file,
                    format!(
                        "cannot `:redef`: `{name}` is not defined yet (define it normally first)"
                    ),
                )]);
            };
            existing.push((target_mod, name.clone(), old_scheme));
        }

        let check_module = format!("Repl.Redef{q}");
        let path = self.repl_module_path(&check_module);
        let PhraseOwn { imports, own, .. } =
            self.phrase_own(&parsed.tree, decl_src, decl_file, false);
        let head = format!(
            "module {check_module} exposing (..)\n{}",
            self.scope_imports(&own, &imports)
        );
        let initial_layout = Layout::declarations(&head, decl_src);
        let (layout, diagnostics, mut compilation) = self.check_and_sign(&path, initial_layout);
        let placed = self.place(diagnostics, &path, &layout, decl_file);
        self.files.remove(&path);
        if placed.iter().any(|d| d.severity == Severity::Error) {
            return Err(placed);
        }

        let stages_by_class = self.target.as_ref().and_then(|t| t.rt).unwrap_or(true);
        let builtin_ifaces = builtins_of(stages_by_class);
        let all_interfaces = self.all_session_interfaces();

        // A definition without a signature may be inferred a type that its
        // callers cannot use. The one that they were compiled for may fit too.
        let replaces = |compilation: &Compilation| {
            existing.iter().all(|(_, name, old_scheme)| {
                Self::binding_scheme(compilation, &check_module, name).is_some_and(|new_scheme| {
                    check_replacement(&new_scheme, old_scheme, &all_interfaces, builtin_ifaces)
                        .is_ok()
                })
            })
        };
        let mut new_decl_source = decl_src.to_owned();
        if !replaces(&compilation)
            && let Some(signed) = with_signatures(decl_src, &decls, &existing)
        {
            let layout = Layout::declarations(&head, &signed);
            let (layout, diagnostics, again) = self.check_and_sign(&path, layout);
            let placed = self.place(diagnostics, &path, &layout, decl_file);
            self.files.remove(&path);
            if placed.iter().all(|d| d.severity != Severity::Error) && replaces(&again) {
                (compilation, new_decl_source) = (again, signed);
            }
        }

        let mut targets = Vec::with_capacity(existing.len());
        for (target_module, name, old_scheme) in existing {
            let Some(new_scheme) = Self::binding_scheme(&compilation, &check_module, &name) else {
                return Err(vec![self.input_error(
                    decl_file,
                    format!("could not infer replacement type for `{name}`"),
                )]);
            };
            if let Err(compat) =
                check_replacement(&new_scheme, &old_scheme, &all_interfaces, builtin_ifaces)
            {
                let (dependents, project_dependents) =
                    self.find_dependents_of(&target_module, &name);
                return Ok(RedefPlan::Incompatible {
                    target_module,
                    name,
                    old_scheme,
                    new_scheme,
                    reason: compat.reason,
                    dependents,
                    project_dependents,
                });
            }
            targets.push(ValueRedefTarget {
                target_module,
                name,
                old_scheme,
                new_scheme,
            });
        }

        let mut all_deps = Vec::new();
        let mut all_proj_deps = BTreeSet::new();
        let mut seen_phrases = BTreeSet::new();
        for t in &targets {
            let (deps, proj_deps) = self.find_dependents_of(&t.target_module, &t.name);
            for d in deps {
                if seen_phrases.insert(d.phrase_number) {
                    all_deps.push(d);
                }
            }
            all_proj_deps.extend(proj_deps);
        }
        sort_unstable_dyn(&mut all_deps, &mut |a, b| {
            a.phrase_number.cmp(&b.phrase_number)
        });

        Ok(RedefPlan::ValueSwap {
            new_decl_source,
            compilation,
            check_module,
            targets,
            dependents: all_deps,
            project_dependents: all_proj_deps.into_iter().collect(),
        })
    }

    /// Updates committed session metadata after a live `:redef` value swap succeeds.
    pub fn commit_redef_value(&mut self, targets: &[ValueRedefTarget], new_decl_source: &str) {
        let mut touched_loaded = false;
        for t in targets {
            if t.new_scheme != t.old_scheme {
                Arc::make_mut(&mut self.live_schemes)
                    .entry(t.target_module.clone())
                    .or_default()
                    .insert(t.name.clone(), t.new_scheme.clone());
            }
            for phrase in &mut self.phrases {
                // An explicit import also keeps a copy of the exported name.
                t.update_exports(&mut phrase.names);
                t.update_exports(&mut phrase.interface.exports);
            }
            if let Some(state) = self.loaded_modules.get_mut(&t.target_module) {
                touched_loaded = true;
                t.update_exports(&mut state.interface.exports);
                t.update_exports(&mut state.private_view.exports);
                t.update_exports(&mut Arc::make_mut(&mut state.declarations).exports);
            }
        }
        if touched_loaded {
            self.rebuild_extra_interfaces();
        }
        let target_module = targets.first().map_or_default(|t| t.target_module.clone());
        self.push_phrase_log(
            target_module,
            super::phrase_log::SessionPhraseKind::Redef,
            new_decl_source.to_owned(),
            Vec::new(),
        );
    }

    /// An unloaded or reloaded module may reuse the same name for new code.
    pub(super) fn forget_redefinitions(&mut self, module: &str) {
        if self.live_schemes.contains_key(module) {
            Arc::make_mut(&mut self.live_schemes).remove(module);
        }
    }

    pub(super) fn lookup_existing_value(&self, name: &str) -> Option<(String, Type)> {
        if let Some((phrase_idx, source_mod)) =
            self.scope.names.get(&(Space::Value, name.to_owned()))
            && let Some(scheme) = self.phrases[*phrase_idx]
                .names
                .iter()
                .find(|e| e.entity.name == name && e.entity.namespace == Namespace::Value)
                .and_then(|e| e.scheme.clone())
        {
            return Some((source_mod.clone(), scheme));
        }
        if let Some(active) = self.active_module.as_deref()
            && let Some(state) = self.loaded_modules.get(active)
            && let Some(scheme) = state
                .private_view
                .find(Namespace::Value, name)
                .and_then(|e| e.scheme.clone())
        {
            return Some((active.to_owned(), scheme));
        }
        let mut found: Option<(String, Type)> = None;
        for (mod_name, state) in &self.loaded_modules {
            if let Some(scheme) = state
                .interface
                .find(Namespace::Value, name)
                .and_then(|e| e.scheme.clone())
            {
                if found.is_some() {
                    return None;
                }
                found = Some((mod_name.clone(), scheme));
            }
        }
        found
    }

    pub(super) fn all_session_interfaces(&self) -> Vec<Interface> {
        let mut out: Vec<Interface> = Vec::new();
        for p in &self.phrases {
            out.push(p.interface.clone());
            out.extend(p.sub_modules.iter().cloned());
        }
        for state in self.loaded_modules.values() {
            out.push(build_private_view(&state.interface, &state.declarations));
        }
        out
    }

    pub(super) fn find_dependents_of(
        &self,
        target_module: &str,
        name: &str,
    ) -> (Vec<DependentPhrase>, Vec<String>) {
        let mut dirty_globals: BTreeSet<(String, String)> = BTreeSet::new();
        dirty_globals.insert((target_module.to_owned(), name.to_owned()));
        let mut project_dependents = BTreeSet::new();
        for (mod_name, state) in &self.loaded_modules {
            if mod_name == target_module {
                continue;
            }
            let deps = collect_ir_global_deps(&state.ir);
            if deps.iter().any(|d| dirty_globals.contains(d)) {
                project_dependents.insert(format!(
                    "{mod_name} ({})",
                    self.sources.get(state.file).path
                ));
            }
        }

        let mut dependent_indices = Vec::new();
        for (idx, phrase) in self.phrases.iter().enumerate() {
            if phrase.module == target_module {
                continue;
            }
            if phrase.deps.iter().any(|d| dirty_globals.contains(d)) {
                dependent_indices.push(idx);
                for exp in &phrase.names {
                    dirty_globals.insert((phrase.module.clone(), exp.entity.name.clone()));
                }
            }
        }

        let phrases = dependent_indices
            .into_iter()
            .map(|idx| {
                let phrase = &self.phrases[idx];
                let raw = self.sources.get(phrase.input).text.as_str();
                let preview = raw
                    .lines()
                    .map(str::trim)
                    .find(|l| !l.is_empty())
                    .unwrap_or("")
                    .chars()
                    .take(60)
                    .collect();
                DependentPhrase {
                    phrase_number: idx + 1,
                    module: phrase.module.clone(),
                    preview,
                }
            })
            .collect();
        (phrases, project_dependents.into_iter().collect())
    }
}

/// Formats an incompatible `:redef` refusal report listing the type mismatch,
/// every dependent session phrase and project module, and suggested actions.
#[must_use]
pub fn format_redef_incompatible_report(
    target_module: &str,
    name: &str,
    old_scheme: &Type,
    new_scheme: &Type,
    reason: &str,
    dependents: &[DependentPhrase],
    project_dependents: &[String],
) -> String {
    let mut out = format!(
        "refused `:redef` for `{name}` (defined in `{target_module}`):\n  \
         old type: {}\n  \
         new type: {}\n  \
         reason: {reason}\n",
        show_signature(old_scheme),
        show_signature(new_scheme),
    );
    if !dependents.is_empty() || !project_dependents.is_empty() {
        out.push_str("dependent phrases and modules:\n");
        for dep in dependents {
            if dep.preview.is_empty() {
                let _ = writeln!(out, "  - <repl:{}>", dep.phrase_number);
            } else {
                let _ = writeln!(out, "  - <repl:{}>: {}", dep.phrase_number, dep.preview);
            }
        }
        for proj in project_dependents {
            let _ = writeln!(out, "  - {proj}");
        }
    }
    out.push_str(
        "hint: enter a plain declaration without `:redef` to shadow `{name}`, \
         or supply a migration (`:redef ... with <Old -> New>` / `:migrate <cell> <fn>`).",
    );
    out.replace("{name}", name)
}

fn strip_capture(ty: &Type) -> &Type {
    let mut cur = ty;
    while let Type::Captured { ty: inner, .. } | Type::Bounded { ty: inner, .. } = cur {
        cur = inner;
    }
    cur
}

/// `source` with the scheme of `existing` above each definition that has no
/// signature, or nothing when all of them have one.
fn with_signatures(
    source: &str,
    decls: &[Declared],
    existing: &[(String, String, Type)],
) -> Option<String> {
    let values = || decls.iter().filter(|d| d.namespace == Namespace::Value);
    let mut signed = source.to_owned();
    for decl in values().rev() {
        if values().any(|other| other.signature && other.name == decl.name) {
            continue;
        }
        let (_, name, scheme) = existing.iter().find(|(_, name, _)| *name == decl.name)?;
        let line = source[..decl.span.start as usize]
            .rfind('\n')
            .map_or(0, |end| end + 1);
        signed.insert_str(line, &format!("{name} : {}\n", show_signature(scheme)));
    }
    (signed != source).then_some(signed)
}
