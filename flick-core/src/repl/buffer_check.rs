//! Checking an unsaved project buffer against the accepted project revision
//! without committing anything to the session or running any code, and
//! saving one that checks as the next accepted revision.

use std::collections::BTreeSet;
use std::path::Path;

use super::Session;
use super::project_load::PreparedFile;
use super::project_scope::build_private_view;
use super::reload::{ProjectRevision, diff_module, format_incompatible_report, module_unchanged};
use crate::diagnostics::Severity;
use crate::iface::Interface;
use crate::project::{Compilation, Host, ModuleCache, normalize};
use crate::types::builtins_of;

/// Diagnostics of one unsaved buffer checked against an accepted revision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedBuffer {
    /// The accepted project revision the other modules were read from.
    pub revision: ProjectRevision,
    pub diagnostics: Vec<BufferDiagnostic>,
}

/// One diagnostic of a buffer check, placed as an editor counts positions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BufferDiagnostic {
    pub code: String,
    pub severity: Severity,
    pub message: String,
    /// The path of another module the edit breaks; `None` when the
    /// diagnostic is in the buffer or has no location.
    pub file: Option<String>,
    /// 0-based line and UTF-16 column of the start and the end.
    pub start: (u32, u32),
    pub end: (u32, u32),
}

impl Session {
    /// Checks `text` as the module file at `path`, with every other module
    /// read as the accepted revision has it, as `:reload` would check that
    /// edit. The session, its module cache, the files and the runtime stay
    /// as they were. Diagnostics of other modules are kept only for errors:
    /// their warnings are not about this edit.
    pub fn check_buffer(&mut self, path: &Path, text: &str) -> CheckedBuffer {
        self.checked_buffer(path, text).0
    }

    /// [`Session::check_buffer`] and the compilation it checked.
    pub(super) fn checked_buffer(
        &mut self,
        path: &Path,
        text: &str,
    ) -> (CheckedBuffer, Compilation) {
        let path = normalize(path);
        let mut roots = self.tracked_roots();
        if !roots.contains(&path) {
            roots.push(path.clone());
        }
        let mut cache = ModuleCache::default();
        let (diagnostics, compilation) =
            self.compile_roots_with(&roots, None, &mut cache, true, Some((&path, text)));
        let shown = self.session_host().display(&path);
        let diagnostics = diagnostics
            .into_iter()
            .filter_map(|d| {
                let (file, start, end) = match d.span {
                    None => (None, (0, 0), (0, 0)),
                    Some(span) => {
                        let source = self.sources.get(span.file);
                        if source.path != shown && d.severity != Severity::Error {
                            return None;
                        }
                        let other = (source.path != shown).then(|| {
                            let module = compilation.modules.iter().find(|m| m.file == span.file);
                            module.map_or_else(
                                || source.path.clone(),
                                |m| m.path.display().to_string(),
                            )
                        });
                        let at = |offset| source.utf16_position(offset);
                        (other, at(span.start), at(span.end))
                    }
                };
                Some(BufferDiagnostic {
                    code: d.code.to_string(),
                    severity: d.severity,
                    message: d.message,
                    file,
                    start,
                    end,
                })
            })
            .collect();
        let checked = CheckedBuffer {
            revision: self.project_revision,
            diagnostics,
        };
        (checked, compilation)
    }

    /// Saves `text` as the module file at `path`: checked as
    /// [`Session::check_buffer`] checks it and, when nothing is an error,
    /// committed as the next accepted revision, whose module later phrases
    /// import. Code runs nowhere. A refused save leaves the session as it was.
    ///
    /// # Errors
    /// The check, at the revision that stays accepted, when it finds an
    /// error; or the reload report when the save changes, in a way that
    /// cannot be hot-swapped, a definition committed phrases use.
    pub fn save_buffer(&mut self, path: &Path, text: &str) -> Result<SavedBuffer, SaveRefusal> {
        let (mut checked, compilation) = self.checked_buffer(path, text);
        let path = normalize(path);
        let module = (compilation.modules.iter())
            .find(|m| normalize(&m.path) == path)
            .map(|m| m.name.clone());
        let failed = (checked.diagnostics.iter()).any(|d| d.severity == Severity::Error);
        let Some(module) = module.filter(|_| !failed) else {
            if !failed {
                checked.diagnostics.push(BufferDiagnostic {
                    code: String::new(),
                    severity: Severity::Error,
                    message: "the buffer gives no Flick module".to_owned(),
                    file: None,
                    start: (0, 0),
                    end: (0, 0),
                });
            }
            return Err(SaveRefusal::Errors(checked));
        };
        if let Some(report) = self.incompatible_with_phrases(&compilation) {
            let revision = checked.revision;
            return Err(SaveRefusal::Incompatible { revision, report });
        }
        let was_loaded = self.loaded_modules.contains_key(&module);
        let loaded = self.commit_prepared_file(PreparedFile {
            module,
            path,
            compilation,
            diagnostics: Vec::new(),
            was_loaded,
        });
        Ok(SavedBuffer {
            module: loaded.module,
            revision: loaded.revision,
            diagnostics: checked.diagnostics,
        })
    }
}

impl Session {
    /// The `:reload` report of what accepting `compilation` would break: the
    /// changed definitions of loaded modules that cannot be hot-swapped and
    /// the committed phrases that use them. `None` when no phrase depends on
    /// such a change, so the compilation can be accepted in place.
    pub(super) fn incompatible_with_phrases(&self, compilation: &Compilation) -> Option<String> {
        let stages_by_class = self.target.as_ref().and_then(|t| t.rt).unwrap_or(true);
        let builtin_ifaces = builtins_of(stages_by_class);
        let project =
            || (compilation.modules.iter()).filter(|m| !m.name.starts_with("Repl.") && !m.test);
        let all_interfaces: Vec<Interface> = project()
            .map(|m| build_private_view(&m.interface, &m.declarations))
            .collect();
        let mut incompatible = Vec::new();
        let mut incompatible_modules = BTreeSet::new();
        let mut targets = Vec::new();
        for compiled in project() {
            let Some(old) = self.loaded_modules.get(&compiled.name) else {
                continue;
            };
            if !module_unchanged(old, compiled)
                && diff_module(
                    old,
                    compiled,
                    &all_interfaces,
                    builtin_ifaces,
                    &mut targets,
                    &mut incompatible,
                )
            {
                incompatible_modules.insert(compiled.name.clone());
            }
        }
        if incompatible.is_empty() {
            return None;
        }
        let dependents = self.find_dependent_phrases(&incompatible, &incompatible_modules);
        (!dependents.is_empty()).then(|| format_incompatible_report(&incompatible, &dependents))
    }
}

/// A buffer [`Session::save_buffer`] accepted.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SavedBuffer {
    pub module: String,
    /// The accepted revision the save became.
    pub revision: ProjectRevision,
    /// Its warnings.
    pub diagnostics: Vec<BufferDiagnostic>,
}

/// Why [`Session::save_buffer`] did not accept a buffer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SaveRefusal {
    /// The buffer does not check.
    Errors(CheckedBuffer),
    /// The buffer checks, but committed phrases use a definition it changes
    /// in a way that cannot be hot-swapped; `report` says which, as `:reload`
    /// does, and `revision` stays accepted.
    Incompatible {
        revision: ProjectRevision,
        report: String,
    },
}
