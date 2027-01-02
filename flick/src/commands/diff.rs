//! `flick diff [REF]`: the changes of the project's public API since a git
//! revision (the previous package release by default), and the version they call for.
//! Both must check without errors.

use std::fmt::Write;
use std::path::Path;

use flick_core::api_diff::{self, Bump, Change, ModuleChanges};
use flick_core::iface::Interface;
use flick_core::project::Project;

use super::inspect::compile_on;
use super::run::find_project;
use crate::args::{DiffArguments, GlobalArguments};
#[cfg(feature = "wasm-backends")]
use crate::backends;
use crate::command::Outcome;
use crate::revision::{Baseline, failure, release_tag, working_tree};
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
    let revision =
        match &options.git_ref {
            Some(r) => r.clone(),
            None => match release_tag(&project) {
                Ok(Some(tag)) => tag,
                Ok(None) => return failure(
                    "no previous release tag to compare with; name a revision: `flick diff <ref>`",
                )
                .into(),
                Err(why) => return failure(why).into(),
            },
        };
    let comparison = match changes_since(&project, &revision) {
        Ok(c) => c,
        Err(outcome) => return outcome,
    };
    print!(
        "{}",
        report(
            &revision,
            &comparison.changes,
            comparison.previous.as_deref()
        )
    );
    Outcome::default()
}

pub(super) struct Comparison {
    pub changes: Vec<ModuleChanges>,
    previous: Option<String>,
}

/// The version and exports must come from the same checked revision.
struct Api {
    version: Option<String>,
    interfaces: Vec<Interface>,
}

pub(super) fn changes_since(project: &Project, revision: &str) -> Result<Comparison, Outcome> {
    let baseline = Baseline::open(project, revision)?;
    let old = baseline.load(interfaces)?;
    let new = working_tree(&project.root, interfaces)?;
    Ok(Comparison {
        changes: api_diff::diff(&old.interfaces, &new.interfaces),
        previous: old.version,
    })
}

fn interfaces(host: &FsHost, root: &Path) -> Result<Api, Outcome> {
    let explicit = root.to_string_lossy();
    let (_, project, compilation) = compile_on(host, Some(&explicit), &[], &[], None)?;
    Ok(Api {
        version: project.as_ref().and_then(version),
        interfaces: compilation
            .modules
            .into_iter()
            .filter(|m| !m.test && m.package.is_none() && !m.interface.private)
            .map(|m| m.interface.into_owned())
            .collect(),
    })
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
