//! The canonical forms an ordinary `flick fmt` writes before it lays a file
//! out (shorter functions and provider lists), for every file of a project: the check of each pass reads the texts
//! the passes before it wrote, all in memory.

use std::collections::{BTreeSet, HashMap};
use std::path::PathBuf;

use flick_core::diagnostics::{Diagnostic, Severity, apply_fixes, codes};
use flick_core::fmt::canonical::{CODES, PASSES, shortenings};
use flick_core::project;

use crate::args::CheckArguments;
use crate::commands::check::CheckCommand;
use crate::sources::FsHost;

/// `edits`, texts that stand for files on disk by normalized path, with the
/// Flick files `paths` selects (the project's roots without paths) shortened
/// to their canonical forms. A file outside the selection, a dependency, is
/// never shortened; one the check cannot type keeps the forms it cannot
/// verify, as `flick check --fix` does.
pub(super) fn canonical(
    project: Option<&str>,
    paths: &[String],
    mut edits: HashMap<PathBuf, String>,
) -> Result<HashMap<PathBuf, String>, Diagnostic> {
    let arguments = CheckArguments {
        paths: Vec::new(),
        watch: false,
        target: None,
        environment: None,
        // what one pass checked, the next one reads again: only a changed
        // module and what depends on it is checked anew
        fix: true,
        only: Vec::new(),
    };
    let check = CheckCommand::new(arguments, project.map(str::to_owned));
    for _ in 0..PASSES {
        let host = FsHost::new().with_edits(edits.clone());
        let (outcome, roots) = check.check(&host, paths);
        let files: BTreeSet<_> = (outcome.diagnostics.iter())
            .filter(|d| CODES.contains(&d.code))
            .filter_map(|d| d.span.map(|span| span.file))
            .collect();
        let mut changed = false;
        for file in files {
            let source = outcome.sources.get(file);
            let path = project::normalize(&host.cwd.join(&source.path));
            let shorter = shortenings(&outcome.diagnostics, file, &source.text);
            if roots.contains(&path) && !shorter.is_empty() {
                edits.insert(path, apply_fixes(&source.text, shorter));
                changed = true;
            }
        }
        if !changed {
            return Ok(edits);
        }
    }
    Err(Diagnostic::new(
        codes::P003,
        Severity::Error,
        format!("the canonical forms did not settle in {PASSES} passes"),
    ))
}
