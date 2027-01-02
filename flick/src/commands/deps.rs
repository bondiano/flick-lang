//! `install`, `add`, `remove`, `update` and `deps`. The core does its part
//! on the Flick libraries of `[dependencies]` and `flick.lock` first:
//! `install` and `update` fetch what the lock pins, `remove` removes the
//! libraries it names, `deps` lists them. What is left goes to the plan
//! command of the same name of the project's backend, which owns the
//! packages of its ecosystem, with what the closure's
//! `[target.<name>.dependencies]` ask of it. `add` with a source option
//! adds a Flick library instead, in `libraries`.

mod updates;

use std::cell::{Cell, RefCell};
#[cfg(feature = "wasm-backends")]
use std::io::{self, Write};
use std::process::ExitCode;
use std::time::Duration;

use flick_backend::command::Argument;
#[cfg(feature = "wasm-backends")]
use flick_backend::command::Dependency;
use flick_core::diagnostics::{Code, Diagnostic, Severity, codes};
use flick_core::project::Project;
#[cfg(feature = "wasm-backends")]
use flick_core::project::{self, target};
use flick_core::source::SourceMap;
use tracing::info;

use super::libraries;
use super::run::find_project;
use crate::args::GlobalArguments;
#[cfg(feature = "wasm-backends")]
use crate::backends;
use crate::backends::options;
use crate::command::{Command, Outcome, done, has_errors, plural, run_command};
#[cfg(feature = "wasm-backends")]
use crate::commands::contributed;
use crate::fetch;
use crate::progress::{Mode, Progress};
use crate::report;
#[cfg(feature = "wasm-backends")]
use crate::sources::FsHost;
#[cfg(feature = "wasm-backends")]
use crate::stdlib;

/// A dependency verb of flick.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verb {
    Install { locked: bool, offline: bool },
    Add { packages: Vec<String>, dev: bool },
    Remove { packages: Vec<String> },
    Update { packages: Vec<String> },
    Deps { why: Option<String> },
}

/// `flick install`, `add`, `remove`, `update` and `deps`, one run each.
pub struct DepsCommand<'a> {
    verb: &'a Verb,
    global: &'a GlobalArguments,
    /// Fetched packages, changes to their pins and whether the backend
    /// ran its own command: what the summary may claim.
    fetched: RefCell<updates::Summary>,
    ran: Cell<bool>,
}

impl<'a> DepsCommand<'a> {
    pub fn new(verb: &'a Verb, global: &'a GlobalArguments) -> Self {
        Self {
            verb,
            global,
            fetched: RefCell::default(),
            ran: Cell::new(false),
        }
    }

    /// The Flick packages the verb fetches, with a spinner of its own: it
    /// stops before the backend writes anything to the same stderr.
    fn fetch(&self, project: &Project) -> Option<Outcome> {
        if !matches!(self.verb, Verb::Install { .. } | Verb::Update { .. }) {
            return None;
        }
        let progress = Progress::new(Mode::for_cli(self.global));
        let result = fetch(project, self.verb, &progress, self.global.offline);
        drop(progress);
        match result {
            Ok(summary) => {
                for warning in &summary.warnings {
                    report::log(self.global, warning);
                }
                self.fetched.replace(summary);
                None
            }
            Err(failed) => Some(failed),
        }
    }

    /// Runs the backend's command, remembering whether it ran at all: a
    /// backend that did its part says what it did itself.
    fn delegated(&self, project: &Project, name: &str, arguments: Vec<Argument>) -> Outcome {
        let (outcome, executed) = delegated(project, self.verb, name, arguments, self.global);
        self.ran.set(executed);
        outcome
    }
}

impl Command for DepsCommand<'_> {
    fn run(&self) -> Outcome {
        let project = match find_project(self.global) {
            Ok(p) => p,
            Err((sources, diagnostics)) => {
                return Outcome {
                    sources,
                    diagnostics,
                };
            }
        };
        if let Some(failed) = self.fetch(&project) {
            return failed;
        }
        match backend_part(&project, self.verb) {
            Ok(Some((name, arguments))) => self.delegated(&project, name, arguments),
            Ok(None) => Outcome::default(),
            Err(failed) => failed,
        }
    }

    /// What `install` and `update` did, as `fmt` says what it formatted; the
    /// verbs that list or plan say what they found themselves.
    fn summary(&self, outcome: &Outcome, took: Duration, color: bool) -> Option<String> {
        if has_errors(outcome) {
            return None;
        }
        let past = match self.verb {
            Verb::Install { .. } => "Installed",
            Verb::Update { .. } => "Updated",
            _ => return None,
        };
        let fetched = self.fetched.borrow();
        let what = match (fetched.count, self.ran.get()) {
            (0, false) => "Everything is up to date".to_owned(),
            // the backend's command said what it did of its own packages
            (0, true) => return None,
            (n, _) => format!("{past} {}", plural(n, "package")),
        };
        let mut summary = done(&what, Some(took), color);
        summary.push_str(&fetched.details);
        Some(summary)
    }
}

fn failure(code: Code, message: String) -> Outcome {
    Outcome {
        sources: SourceMap::default(),
        diagnostics: vec![Diagnostic::new(code, Severity::Error, message)],
    }
}

/// Fetch the libraries and pin the official backend before reporting changes.
fn fetch(
    project: &Project,
    verb: &Verb,
    progress: &Progress,
    offline: bool,
) -> Result<updates::Summary, Outcome> {
    let (update, options) = match verb {
        Verb::Install { locked, offline } => (
            Vec::new(),
            fetch::Options {
                locked: *locked,
                offline: *offline,
            },
        ),
        Verb::Update { packages } => (
            packages.clone(),
            fetch::Options {
                locked: false,
                offline,
            },
        ),
        _ => return Ok(updates::Summary::default()),
    };
    let lock = || fetch::lock_of(&project.root).map_err(|message| failure(codes::P034, message));
    let before = matches!(verb, Verb::Update { .. }).then(lock).transpose()?;
    let names = fetch::install(
        &project.root,
        &project.config.dependencies,
        &update,
        options,
        progress,
    )
    .map_err(|message| failure(codes::P034, message))?;
    for name in &names {
        info!("fetched {name}");
    }
    // `update` with no names, or naming the backend, moves its pin too
    let moved = matches!(verb, Verb::Update { packages }
        if packages.is_empty() || packages.iter().any(|p| p.starts_with("flick/")));
    #[cfg(feature = "wasm-backends")]
    backends::pin_official(project, moved, options.locked, options.offline)?;
    #[cfg(not(feature = "wasm-backends"))]
    let _ = moved;
    match before {
        Some(old) => Ok(updates::changes(&old, &lock()?, &names)),
        None => Ok(updates::Summary {
            count: names.len(),
            ..updates::Summary::default()
        }),
    }
}

/// The verb's name and arguments as the backend's command takes them, or
/// none when the core did all of it.
fn backend_part(
    project: &Project,
    verb: &Verb,
) -> Result<Option<(&'static str, Vec<Argument>)>, Outcome> {
    let flag = |name: &str, on: bool| {
        on.then(|| Argument {
            name: name.into(),
            values: vec!["true".into()],
        })
    };
    let list = |name: &str, values: Vec<String>| {
        (!values.is_empty()).then(|| Argument {
            name: name.into(),
            values,
        })
    };
    let (name, arguments) = match verb {
        Verb::Install { locked, offline } => (
            "install",
            [flag("locked", *locked), flag("offline", *offline)],
        ),
        Verb::Add { packages, dev } => (
            "add",
            [list("packages", packages.clone()), flag("dev", *dev)],
        ),
        Verb::Remove { packages } => match libraries::remove(project, packages)? {
            rest if rest.is_empty() => return Ok(None),
            rest => ("remove", [list("packages", rest), None]),
        },
        Verb::Update { packages } => {
            // the libraries of `[dependencies]` and official backends were updated with the lock
            let rest: Vec<String> = (packages.iter())
                .filter(|p| {
                    !p.starts_with("flick/")
                        && !project.config.dependencies.iter().any(|d| &d.name == *p)
                })
                .cloned()
                .collect();
            if !packages.is_empty() && rest.is_empty() {
                return Ok(None);
            }
            ("update", [list("packages", rest), None])
        }
        Verb::Deps { why } => {
            if why.is_none() {
                libraries::print_locked(project);
            }
            (
                "deps",
                [
                    why.clone().map(|w| Argument {
                        name: "why".into(),
                        values: vec![w],
                    }),
                    None,
                ],
            )
        }
    };
    Ok(Some((name, arguments.into_iter().flatten().collect())))
}

/// What the closure asks of the backend's ecosystem, checked by it first;
/// the failure.
#[cfg(feature = "wasm-backends")]
fn asked(project: &Project, global: &GlobalArguments) -> Result<Vec<Dependency>, Outcome> {
    if let Err(message) = stdlib::prepare(global.project.as_deref()) {
        return Err(failure(codes::P034, message));
    }
    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let discovered =
        match project::discover(&host, &mut sources, &project.root, Some(&project.root)) {
            Ok(Some(p)) => p,
            Ok(None) => return Ok(Vec::new()),
            Err(diagnostic) => {
                return Err(Outcome {
                    sources,
                    diagnostics: vec![diagnostic],
                });
            }
        };
    let mut diagnostics = Vec::new();
    let wanted = target::wanted(&host, &mut sources, &discovered, &mut diagnostics);
    diagnostics.extend(target::conflicts(&wanted));
    diagnostics.extend(backends::verify(&discovered, &wanted, false));
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return Err(Outcome {
            sources,
            diagnostics,
        });
    }
    Ok(backends::asked(&discovered, &wanted))
}

/// Runs `flick install`, `add`, `remove`, `update` or `deps`; its exit code.
pub fn deps(verb: &Verb, global: &GlobalArguments) -> ExitCode {
    run_command(&DepsCommand::new(verb, global), global)
}

/// Runs the backend's command `name` for `verb`, and whether it ran: a
/// backend without the command, or one whose part the core did, has none.
#[cfg(feature = "wasm-backends")]
fn delegated(
    project: &Project,
    verb: &Verb,
    name: &str,
    arguments: Vec<Argument>,
    global: &GlobalArguments,
) -> (Outcome, bool) {
    let dependencies = if matches!(verb, Verb::Install { .. } | Verb::Update { .. }) {
        match asked(project, global) {
            Ok(asked) => asked,
            Err(failed) => return (failed, false),
        }
    } else {
        Vec::new()
    };
    let has_target_deps = !dependencies.is_empty();
    let Some(mut ran) = contributed::delegate(project, name, arguments, dependencies, global)
    else {
        return (unsupported(project, verb, has_target_deps), false);
    };
    let _ = io::stdout().write_all(&ran.stdout);
    let writes = !matches!(verb, Verb::Deps { .. });
    if writes
        && ran.executed
        && !ran
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
        && let Some(problem) = backends::check_runtime_project(project)
    {
        ran.diagnostics.push(problem);
    }
    let executed = ran.executed;
    (
        Outcome {
            sources: ran.sources,
            diagnostics: ran.diagnostics,
        },
        executed,
    )
}

/// Runs the backend's command `name` for `verb`, and whether it ran.
#[cfg(not(feature = "wasm-backends"))]
fn delegated(
    project: &Project,
    verb: &Verb,
    _: &str,
    _: Vec<Argument>,
    _: &GlobalArguments,
) -> (Outcome, bool) {
    (unsupported(project, verb, false), false)
}

/// A backend without the command: packages it would add or remove have
/// nowhere to go, and there is nothing else to do.
fn unsupported(project: &Project, verb: &Verb, has_target_deps: bool) -> Outcome {
    let needed = match verb {
        Verb::Add { packages, .. } | Verb::Remove { packages } | Verb::Update { packages } => {
            !packages.is_empty() || has_target_deps
        }
        Verb::Deps { why } => why.is_some(),
        Verb::Install { .. } => has_target_deps,
    };
    if !needed {
        return Outcome::default();
    }
    let backend = options::resolve_target(None, Some(project)).map_or_else(
        |_| project.config.default_target().to_owned(),
        |(choice, _)| choice.id().to_owned(),
    );
    let diagnostic = Diagnostic::new(
        codes::P063,
        Severity::Error,
        format!("the backend `{backend}` manages no packages of its own"),
    )
    .with_fix(|| {
        (
            "name a Flick library with `--path`, `--git` or `--url`".to_owned(),
            Vec::new(),
        )
    });
    Outcome {
        sources: SourceMap::default(),
        diagnostics: vec![diagnostic],
    }
}
