//! `flick diff [REF]`: the changes of the project's public API since a git
//! revision (the previous package release by default), and the version they call for.
//! Both must check without errors.

mod behavior;

use std::fmt::Write;
use std::path::Path;
use std::process::ExitCode;

use semver::Version;
use serde_json::{Value, json};

use flick_core::api_diff::{self, Bump, Change, ModuleChanges, PackageApi};
use flick_core::iface::Interface;
use flick_core::project::{Compilation, Project};
use flick_core::types::NativeOverrideEnv;

use super::inspect::compile_on;
use super::prove::comparison::Comparison as Behavior;
use super::run::find_project;
use crate::args::{DiffArguments, GlobalArguments};
#[cfg(feature = "wasm-backends")]
use crate::backends;
use crate::command::Outcome;
use crate::revision::{Baseline, failure, release_tag, working_tree};
use crate::sources::FsHost;

pub fn diff(options: &DiffArguments, global: &GlobalArguments) -> Result<ExitCode, Outcome> {
    let project = find_project(global).map_err(|(sources, diagnostics)| Outcome {
        sources,
        diagnostics,
    })?;
    let revision = match &options.git_ref {
        Some(r) => r.clone(),
        None => release_tag(&project).map_err(failure)?.ok_or_else(|| {
            failure("no previous release tag to compare with; name a revision: `flick diff <ref>`")
        })?,
    };
    if options.prove {
        return behavior::run(options, &project, &revision);
    }
    let comparison = changes_since(&project, &revision)?;
    Ok(comparison.print(options, &revision, None))
}

/// Advice for pack is based on the same minimum as a strict diff in CI.
struct Comparison {
    changes: Vec<ModuleChanges>,
    bump: Bump,
    previous: Option<String>,
    declared: Option<String>,
    required: Option<Version>,
}

/// The version and exports must come from the same checked revision.
struct Api {
    version: Option<String>,
    interfaces: Vec<Interface>,
    when: Option<String>,
    environment: Option<NativeOverrideEnv>,
}

impl Api {
    fn package(&self) -> PackageApi<'_> {
        PackageApi {
            interfaces: &self.interfaces,
            when: self.when.as_deref(),
            environment: self.environment.as_ref(),
        }
    }
}

fn changes_since(project: &Project, revision: &str) -> Result<Comparison, Outcome> {
    let baseline = Baseline::open(project, revision)?;
    let old = baseline.load(interfaces)?;
    let new = working_tree(&project.root, interfaces)?;
    Ok(compare(old, new, None))
}

fn compare(old: Api, new: Api, behavior: Option<&Behavior<'_>>) -> Comparison {
    let changes = api_diff::diff_packages(old.package(), new.package());
    let bump = if behavior.is_some_and(behavior::breaking) {
        Bump::Major
    } else {
        api_diff::bump(&changes)
    };
    let required = old.version.as_deref().and_then(|v| {
        let version = Version::parse(v).ok()?;
        if !version.pre.is_empty() {
            return None;
        }
        let stable = v.split('+').next()?;
        Version::parse(&api_diff::next_version(stable, bump)?).ok()
    });
    Comparison {
        changes,
        bump,
        previous: old.version,
        declared: new.version,
        required,
    }
}

fn interfaces(host: &FsHost, root: &Path) -> Result<Api, Outcome> {
    let explicit = root.to_string_lossy();
    let (_, project, compilation) = compile_on(host, Some(&explicit), &[], &[], None)?;
    Ok(api(project.as_ref().and_then(version), compilation))
}

fn api(version: Option<String>, compilation: Compilation) -> Api {
    Api {
        version,
        when: compilation.own_package_when.map(|(_, condition)| condition),
        environment: compilation.native_overrides,
        interfaces: compilation
            .modules
            .into_iter()
            .filter(|m| !m.test && m.package.is_none() && !m.interface.private)
            .map(|m| m.interface.into_owned())
            .collect(),
    }
}

impl Comparison {
    fn print(
        &self,
        options: &DiffArguments,
        revision: &str,
        behavior: Option<&Behavior<'_>>,
    ) -> ExitCode {
        if options.json {
            let mut report = self.json(revision);
            if let Some(proof) = behavior {
                report["behavior"] = json!(proof.event_data());
                report["behavior"]["breaking"] = json!(behavior::breaking(proof));
            }
            println!("{report}");
        } else {
            print!("{}", self.report(revision, options.check_version, behavior));
        }
        if options.check_version && self.sufficient() != Some(true) {
            ExitCode::FAILURE
        } else {
            ExitCode::SUCCESS
        }
    }

    fn sufficient(&self) -> Option<bool> {
        let declared = Version::parse(self.declared.as_deref()?).ok()?;
        Some(!declared.cmp_precedence(self.required.as_ref()?).is_lt())
    }

    fn problem(&self) -> Option<String> {
        match (self.sufficient(), &self.declared, &self.required) {
            (Some(true), _, _) => None,
            (Some(false), Some(declared), Some(required)) => Some(format!(
                "declared version {declared} is insufficient; this {} change requires at least {required}",
                self.bump
            )),
            _ => Some("could not check versions: a stable previous version and a declared SemVer version are required".into()),
        }
    }

    fn report(&self, revision: &str, check: bool, behavior: Option<&Behavior<'_>>) -> String {
        let mut out = format!("API changes since {revision}:\n");
        if self.changes.is_empty() {
            out.push_str("\n  none\n");
        }
        for m in &self.changes {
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
        if let Some(proof) = behavior {
            behavior::write(&mut out, proof);
        }
        let _ = write!(out, "\nThis is a {} change", self.bump);
        if let (Some(previous), Some(required)) = (&self.previous, &self.required) {
            let _ = write!(out, ": {previous} -> {required}");
        }
        out.push('\n');
        if check || self.declared.is_some() || self.previous.is_some() {
            if let Some(problem) = self.problem() {
                let _ = writeln!(out, "{problem}");
            } else if let Some(declared) = &self.declared {
                let _ = writeln!(out, "Declared version {declared} is sufficient.");
            }
        }
        out
    }

    fn json(&self, revision: &str) -> Value {
        let mut changes = Vec::new();
        for m in &self.changes {
            for c in &m.changes {
                let mut change = match c {
                    Change::Added(name) => json!({"kind": "added", "name": name, "bump": "MINOR"}),
                    Change::Removed(name) => {
                        json!({"kind": "removed", "name": name, "bump": "MAJOR"})
                    }
                    Change::Changed { name, was, now } => json!({
                        "kind": "changed", "name": name, "was": was, "now": now, "bump": "MAJOR"
                    }),
                };
                change["module"] = json!(m.module);
                changes.push(change);
            }
        }
        json!({
            "schema-version": 1, "revision": revision, "bump": self.bump.to_string(),
            "previous": self.previous, "declared": self.declared,
            "required": self.required.as_ref().map(ToString::to_string),
            "sufficient": self.sufficient(), "changes": changes,
        })
    }
}

/// No previous release is normal for a new library. A broken comparison
/// against an existing release must not look like a successful check.
pub(super) fn pack_warning(project: &Project) -> Option<String> {
    let tag = match release_tag(project) {
        Ok(tag) => tag?,
        Err(why) => return Some(format!("could not compare the public API: {why}")),
    };
    let problem = match changes_since(project, &tag) {
        Ok(comparison) => comparison.problem()?,
        Err(_) => {
            return Some(format!(
                "could not compare the public API with {tag}; run `flick diff {tag}` for details"
            ));
        }
    };
    Some(format!(
        "API changes since {tag}: {problem}. Run `flick diff {tag}` for details"
    ))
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
