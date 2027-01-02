//! `flick prove --against <rev>`: the functions of a commit beside those of
//! the working tree, each checked as a project of its own.

use std::cell::Cell;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::comparison::{Outcome as Compared, Revision, compare};
use flick_core::project::{self, Definitions, Project};
use flick_core::source::SourceMap;

use super::comparison::{Candidate, Comparison, Scope};
use crate::args::{DiagnosticsFormat, GlobalArguments};
use crate::builtins;
use crate::command::{Outcome, finish};
use crate::commands::run::find_project;
use crate::commands::select;
use crate::report;
use crate::revision::{Baseline, changed, head, working_tree};
use crate::sources::FsHost;

/// A commit, read once, which each state of the working tree is compared with.
pub struct Against<'a> {
    paths: &'a [String],
    global: &'a GlobalArguments,
    baseline: Baseline,
    old: Result<Loaded, Outcome>,
}

/// A revision without errors.
pub struct Loaded {
    pub sources: SourceMap,
    pub definitions: Definitions,
    pub project: Project,
    /// Its source modules.
    files: Vec<PathBuf>,
}

impl<'a> Against<'a> {
    pub fn open(
        revision: &str,
        paths: &'a [String],
        global: &'a GlobalArguments,
    ) -> Result<Self, Outcome> {
        let baseline = Baseline::open(&project(global)?, revision)?;
        let old = baseline.load(load);
        Ok(Self {
            paths,
            global,
            baseline,
            old,
        })
    }

    /// Compares the working tree as it is now and reports it.
    pub fn run(&self) -> ExitCode {
        (self.compared()).unwrap_or_else(|outcome| finish(outcome, self.global))
    }

    fn compared(&self) -> Result<ExitCode, Outcome> {
        let project = project(self.global)?;
        let paths = self.selection(&project)?;
        let Working {
            loaded: new,
            candidate,
            isolated,
        } = working(&self.baseline, &project, load)?;

        let sides = [&self.old, &new].map(|side| side.as_ref().ok());
        let selected = sides.map(|side| side.map_or_else(Vec::new, |s| s.selected(&paths)));
        let [old, new_revision] = [0, 1].map(|side| Revision {
            definitions: sides[side].map(|s| &s.definitions),
            selected: &selected[side],
        });
        let comparison = Comparison::new(
            (self.baseline.revision(), self.baseline.commit()),
            candidate,
            Scope::new(self.baseline.path(), &paths),
            compare(old, new_revision, isolated),
            sides.map(|side| side.map(|s| &s.sources)),
        );
        for broken in [&self.old, &new]
            .into_iter()
            .filter_map(|s| s.as_ref().err())
        {
            report::render(self.global, &broken.sources, &broken.diagnostics);
        }
        match self.global.diagnostics {
            DiagnosticsFormat::Human => print!("{comparison}"),
            DiagnosticsFormat::Json => eprintln!("{}", comparison.event()),
        }
        let failed = [&self.old, &new].map(|side| {
            (side.as_ref().err()).map_or(0, |outcome| report::code(&outcome.diagnostics))
        });
        Ok(ExitCode::from(match failed {
            [3, _] | [_, 3] => 3,
            // the manifest of a commit is no part of the invocation
            [_, 2] => 2,
            _ => u8::from(comparison.outcome != Compared::Preserved),
        }))
    }

    /// The paths of the command from the directory of the project.
    fn selection(&self, project: &Project) -> Result<Vec<PathBuf>, Diagnostic> {
        let cwd = FsHost::new().cwd;
        let inside = |path: &String| {
            let from = project::normalize(&cwd.join(path));
            let inside = from.strip_prefix(&project.root).ok();
            let roots = [&project.root, &self.baseline.root()];
            (inside.filter(|inside| roots.iter().any(|root| root.join(inside).exists())))
                .map(Path::to_path_buf)
                .ok_or_else(|| {
                    let message = format!(
                        "the project has no `{path}`, in `{}` or in the working tree",
                        self.baseline.revision()
                    );
                    Diagnostic::new(codes::P001, Severity::Error, message)
                })
        };
        self.paths.iter().map(inside).collect()
    }
}

/// The checked working tree and the identity of the snapshot it used.
pub struct Working<T> {
    pub loaded: Result<T, Outcome>,
    pub candidate: Candidate,
    pub isolated: bool,
}

pub fn working<T>(
    baseline: &Baseline,
    project: &Project,
    load: impl Fn(&FsHost, &Path) -> Result<T, Outcome>,
) -> Result<Working<T>, Outcome> {
    let depth = baseline.path().components().count();
    let top = project.root.ancestors().nth(depth).unwrap_or(&project.root);
    let state = Cell::new(None);
    let new = working_tree(&project.root, |host, root| {
        let loaded = load(host, root);
        #[cfg(feature = "wasm-backends")]
        let isolated = baseline.isolated(project, host);
        #[cfg(not(feature = "wasm-backends"))]
        let isolated = true;
        // before the files are looked at again, so that it is of the same
        let candidate = changed(root).map(|dirty| Candidate {
            commit: head(root),
            dirty,
            digest: host.digest(top),
        });
        state.set(Some((candidate, isolated)));
        loaded
    });
    let (candidate, isolated) = state.take().expect("the working tree is read");
    let candidate = candidate?;
    Ok(Working {
        loaded: new,
        candidate,
        isolated,
    })
}

impl Loaded {
    pub fn revision(&self) -> Revision<'_> {
        Revision {
            definitions: Some(&self.definitions),
            selected: &self.files,
        }
    }

    /// The source modules at or under `paths`, or all of them without paths.
    fn selected(&self, paths: &[PathBuf]) -> Vec<PathBuf> {
        let asked = |file: &&PathBuf| {
            paths.is_empty()
                || paths
                    .iter()
                    .any(|p| file.starts_with(self.project.root.join(p)))
        };
        self.files.iter().filter(asked).cloned().collect()
    }
}

fn project(global: &GlobalArguments) -> Result<Project, Outcome> {
    find_project(global).map_err(|(sources, diagnostics)| Outcome {
        sources,
        diagnostics,
    })
}

/// Checks every source module of the project at `root`, also those that no
/// path selects: a function may have moved to one, or be offered by it.
pub fn load(host: &FsHost, root: &Path) -> Result<Loaded, Outcome> {
    let mut sources = SourceMap::default();
    let (project, mut files) = match select(host, &mut sources, Some(&root.to_string_lossy()), &[])
    {
        Ok((project, files)) => (project.expect("the one at `root`"), files),
        Err(diagnostic) => {
            return Err(Outcome {
                sources,
                diagnostics: vec![diagnostic],
            });
        }
    };
    let source_root = project.source_root();
    let others = [project.test_root(), project.proof_root()];
    files.retain(|file| {
        let other = |root: &PathBuf| *root != source_root && file.starts_with(root);
        file.starts_with(&source_root) && !others.iter().any(other)
    });
    let stages = project::stages_by_class(host, Some(&project), None);
    let (diagnostics, definitions) = match builtins::prepare_to_lower(stages) {
        Ok(()) => project::definitions(host, &mut sources, Some(&project), &files, None),
        Err(diagnostic) => (vec![diagnostic], None),
    };
    match definitions {
        Some(definitions) => Ok(Loaded {
            sources,
            definitions,
            project,
            files,
        }),
        None => Err(Outcome {
            sources,
            diagnostics,
        }),
    }
}
