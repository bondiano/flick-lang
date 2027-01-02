//! Both reports must describe the very same commit and working tree snapshot.

use std::fmt::Write;
use std::path::Path;
use std::process::ExitCode;

use flick_core::project::Project;
use flick_core::project::comparison::{Compared, Outcome, Reason, compare_public};

use super::{Behavior, DiffArguments, api, compare, version};
use crate::command;
use crate::commands::prove::{against, comparison};
use crate::revision::Baseline;
use crate::sources::FsHost;

pub(super) fn run(
    options: &DiffArguments,
    project: &Project,
    revision: &str,
) -> Result<ExitCode, command::Outcome> {
    let baseline = Baseline::open(project, revision)?;
    let load = |host: &FsHost, root: &Path| {
        let side = against::load(host, root)?;
        Ok((version(&side.project), side))
    };
    let (previous, old) = baseline.load(load)?;
    let working = against::working(&baseline, project, load)?;
    let (declared, new) = working.loaded?;
    let functions = compare_public(old.revision(), new.revision(), working.isolated);
    let behavior = Behavior::new(
        (revision, baseline.commit()),
        working.candidate,
        comparison::Scope::new(baseline.path(), &[]),
        functions,
        [Some(&old.sources), Some(&new.sources)],
    );
    let old = api(previous, old.definitions.compilation);
    let new = api(declared, new.definitions.compilation);
    let comparison = compare(old, new, Some(&behavior));
    Ok(comparison.print(options, revision, Some(&behavior)))
}

/// A different return value can be a bug fix. Only a confirmed regression
/// counts here. Even a refuted own contract can concern a pre-existing fault.
fn breaks(function: &Compared) -> bool {
    function.outcome == Outcome::Changed
        && matches!(
            function.reason,
            Some(
                Reason::Domain
                    | Reason::Guarantee
                    | Reason::Own
                    | Reason::Removed
                    | Reason::NoLongerExposed
                    | Reason::Signature
            )
        )
}

pub(super) fn breaking(proof: &Behavior<'_>) -> bool {
    proof.listed().any(breaks)
}

pub(super) fn write(out: &mut String, proof: &Behavior<'_>) {
    out.push_str("\nPublic behavior:\n");
    let mut listed = proof.listed().peekable();
    if listed.peek().is_none() {
        out.push_str(if proof.outcome == Outcome::Incomplete {
            "  INCOMPLETE  No public functions to compare.\n"
        } else {
            "  No public function was affected.\n"
        });
    }
    for function in listed {
        let status = if breaks(function) {
            "BREAKING".to_owned()
        } else {
            function.outcome.word().to_ascii_uppercase()
        };
        let _ = write!(out, "  {status}  {}.{}", function.module, function.name);
        if let Some(detail) = comparison::detail(function) {
            let _ = write!(out, "  {detail}");
        }
        out.push('\n');
    }
}
