//! `flick diff [REF]`: the changes of the project's public API since a git
//! revision (the latest tag by default), and the version they call for.
//! Both must check without errors.

use std::fmt::Write;
use std::path::Path;
use std::sync::Arc;

use flick_core::api_diff::{self, Bump, Change, ModuleChanges};
use flick_core::iface::Interface;
use flick_core::project::Project;

use super::inspect::compile;
use super::run::find_project;
use crate::args::{DiffArguments, GlobalArguments};
#[cfg(feature = "wasm-backends")]
use crate::backends;
use crate::command::Outcome;
use crate::revision::{Baseline, failure, latest_tag, working_tree};
use crate::sources::FsHost;

pub fn diff(options: &DiffArguments, global: &GlobalArguments) -> Outcome {
    let project = match find_project(global) {
        Ok(p) => p,
        Err((sources, diagnostics)) => {
            return Outcome {
                sources,
                diagnostics,
            };
        }
    };
    let revision = match &options.git_ref {
        Some(r) => r.clone(),
        None => match latest_tag(&project.root) {
            Some(tag) => tag,
            None => {
                return failure("no git tag to compare with; name a revision: `flick diff <ref>`")
                    .into();
            }
        },
    };
    let changes = match changes_since(&project, &revision) {
        Ok(c) => c,
        Err(outcome) => return outcome,
    };
    print!(
        "{}",
        report(&revision, &changes, version(&project).as_deref())
    );
    Outcome::default()
}

/// The API changes of `project` since `revision`.
pub fn changes_since(project: &Project, revision: &str) -> Result<Vec<ModuleChanges>, Outcome> {
    let baseline = Baseline::open(project, revision)?;
    let old = baseline.load(interfaces)?;
    let new = working_tree(&project.root, interfaces)?;
    Ok(api_diff::diff(&old, &new))
}

/// The interfaces of the project's source modules, after a clean check.
fn interfaces(host: &FsHost, root: &Path) -> Result<Vec<Interface>, Outcome> {
    Ok(compile(host, root)?
        .modules
        .into_iter()
        .filter(|m| !m.test && !m.interface.private)
        .map(|m| Arc::unwrap_or_clone(m.interface))
        .collect())
}

/// The changes, a line per change, and the version they call for.
pub fn report(revision: &str, changes: &[ModuleChanges], version: Option<&str>) -> String {
    let mut out = format!("API changes since {revision}:\n");
    if changes.is_empty() {
        out.push_str("\n  none\n");
    }
    for m in changes {
        let _ = write!(out, "\n{}\n", m.module);
        for c in &m.changes {
            let _ = match c {
                Change::Added(what) => writeln!(out, "  MINOR  added {what}"),
                Change::Removed(what) => writeln!(out, "  MAJOR  removed {what}"),
                Change::Changed { name, was, now } => writeln!(
                    out,
                    "  MAJOR  changed {name}\n           was: {was}\n           now: {now}"
                ),
            };
        }
    }
    let bump = api_diff::bump(changes);
    let next = version.and_then(|v| Some(format!(": {v} -> {}", api_diff::next_version(v, bump)?)));
    let _ = writeln!(out, "\nThis is a {bump} change{}", next.unwrap_or_default());
    out
}

/// Whether `changes` break importers.
pub fn breaking(changes: &[ModuleChanges]) -> bool {
    api_diff::bump(changes) == Bump::Major
}

/// The version of `project`: `[package].version`, else what the backend reports.
fn version(project: &Project) -> Option<String> {
    if let Some(package) = &project.config.package {
        return Some(package.version.clone());
    }
    #[cfg(feature = "wasm-backends")]
    {
        backends::foreign(project).version
    }
    #[cfg(not(feature = "wasm-backends"))]
    {
        None
    }
}
