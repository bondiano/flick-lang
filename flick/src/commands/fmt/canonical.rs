//! The canonical forms an ordinary `flick fmt` writes before it lays a file
//! out: the safe `FLICK-T097` fixes a check of the project reports, made and
//! checked again until none is left, all in memory.

use std::collections::{BTreeMap, HashMap};
use std::path::PathBuf;

use flick_core::diagnostics::{Diagnostic, Edit, Severity, codes};
use flick_core::project;
use flick_core::source::FileId;

use crate::args::CheckArguments;
use crate::commands::check::{CheckCommand, fixed};
use crate::sources::FsHost;

/// How many times the forms are checked and shortened at most: each pass
/// makes functions strictly shorter, so a fixed point comes long before.
const PASSES: usize = 10;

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
        // what one pass checked, the next one reads again
        fix: true,
        only: Vec::new(),
    };
    let check = CheckCommand::new(arguments, project.map(str::to_owned));
    for _ in 0..PASSES {
        let host = FsHost::new().with_edits(edits.clone());
        let (outcome, roots) = check.check(&host, paths);
        let mut by_file: BTreeMap<FileId, Vec<&[Edit]>> = BTreeMap::new();
        let fixes = (outcome.diagnostics.iter())
            .filter(|d| d.code == codes::T097)
            .flat_map(|d| &d.fixes);
        for fix in fixes.filter(|f| f.safe) {
            if let Some(first) = fix.edits.first() {
                by_file.entry(first.span.file).or_default().push(&fix.edits);
            }
        }
        let mut changed = false;
        for (file, fixes) in by_file {
            let source = outcome.sources.get(file);
            let path = project::normalize(&host.cwd.join(&source.path));
            if roots.contains(&path) {
                edits.insert(path, fixed(&source.text, fixes));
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
