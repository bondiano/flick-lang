//! Checking an unsaved project buffer against the accepted project revision
//! without committing anything to the session or running any code.

use std::path::Path;

use super::Session;
use super::reload::ProjectRevision;
use crate::diagnostics::Severity;
use crate::project::{Compilation, Host, ModuleCache, normalize};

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
}
