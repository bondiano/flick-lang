//! `flick dev`: watches the project, builds each change into a new
//! generation and replaces the running app with it. A failed build leaves
//! the running version alone. A good one first stops the old version
//! (SIGTERM: the runner interrupts `main`, joins its fibers and runs its
//! finalizers) and starts the new one only after that shutdown ends; a
//! shutdown that fails stops the restarts, and its cause stays on stderr.
//!
//! A project with several entries, none named, runs each that is not a
//! client's, and delegates its client entries to the selected backend's
//! `dev-client` runner.

use std::cell::RefCell;
use std::process::ExitCode;
use std::rc::Rc;
use std::slice;
use std::sync::atomic::{AtomicUsize, Ordering};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::{ModuleCache, Project};
use flick_core::source::SourceMap;
use signal_hook::consts::SIGTERM;

#[cfg(feature = "wasm-backends")]
use super::contributed;
use super::run::{
    Generation, build_into_generation_for, dev_entries, find_project, find_project_at, launch,
};
use super::watch::{Watcher, watched_roots};
use crate::args::{GlobalArguments, RunArguments};
use crate::child::{self, Running};
use crate::{report, timings, vm};

/// A running generation: a process per entry it started.
struct Live {
    generation: Generation,
    running: Vec<Running>,
}

impl Live {
    /// Stops the app the way a signal does and removes its generation once
    /// every process has ended; the first exit code that is not a clean
    /// stop, else the first.
    fn stop(mut self, signal: usize) -> u8 {
        for running in &self.running {
            child::send(running.child.id(), signal);
        }
        let codes: Vec<u8> = self
            .running
            .iter_mut()
            .map(|running| {
                let code = running.child.wait().map_or(1, child::code);
                running.drain();
                code
            })
            .collect();
        drop(self.generation);
        let clean = |code: &&u8| **code == 0 || usize::from(**code) == 128 + signal;
        codes
            .iter()
            .find(|code| !clean(code))
            .or(codes.first())
            .copied()
            .unwrap_or(0)
    }
}

pub fn dev(options: &RunArguments, global: &GlobalArguments) -> ExitCode {
    let signals = child::signals();
    let project = match find_project(global) {
        Ok(p) => p,
        Err((sources, diagnostics)) => {
            report::render(global, &sources, &diagnostics);
            return report::exit_code(&diagnostics);
        }
    };
    if let Some(code) = reject_unsupported_dev_flags(options, &project, global) {
        return code;
    }
    let names = match dev_entries(&project, options) {
        Ok(names) => names,
        Err(message) => {
            let d = Diagnostic::new(codes::P007, Severity::Error, message);
            report::render(global, &SourceMap::default(), &[d]);
            return ExitCode::from(2);
        }
    };
    if options.entry.is_none()
        && let [only] = names.as_slice()
        && project
            .config
            .entries
            .iter()
            .any(|e| e.name == *only && e.client)
    {
        return dev_client_only(&project, options, only, &signals, global);
    }
    let several = options.name.is_none() && options.entry.is_none();
    let mut pages = match start_dev_pages(&project, options, several, global) {
        Ok(running) => running,
        Err(code) => return code,
    };
    let mut watcher = watcher(&project);
    let mut live: Option<Live> = None;
    let mut seen = None;
    // what the builds of this session compiled: a change compiles what it reaches
    let modules: Rc<RefCell<ModuleCache>> = Rc::default();
    loop {
        if seen.as_ref().is_none_or(|seen| watcher.changed(seen)) {
            // the version running until now is no phase of the next build
            if seen.is_some() {
                timings::discard();
            }
            // a write during the build is no part of it: the next look finds it
            seen = Some(watcher.settled());
            let built =
                build_into_generation_for(&project, options, global, Some(modules.clone()), true);
            // each build reports itself, before the version it built starts
            timings::report(global, timings::Status::of(built.is_ok()));
            if let Ok(generation) = built {
                if let Some(old) = live.take()
                    && let Err(exit) = stop_previous(old, global)
                {
                    return exit;
                }
                report::log(global, "dev: starting the new version");
                let running: Vec<Running> = names
                    .iter()
                    .filter_map(|name| launch(&generation, name, options, global, None))
                    .collect();
                live = (!running.is_empty()).then_some(Live {
                    generation,
                    running,
                });
            } else if live.is_some() {
                report::log(global, "dev: the build failed; the running version stays");
            }
        }
        let signal = signals.load(Ordering::Relaxed);
        if signal != 0 {
            if let Some(mut pages) = pages.take() {
                child::send(pages.child.id(), signal);
                let _ = pages.child.wait();
                pages.drain();
            }
            return ExitCode::from(
                live.map_or(128 + u8::try_from(signal).unwrap_or(0), |l| l.stop(signal)),
            );
        }
        // one entry ending stops the version, which a change starts again
        let ended = live.as_mut().and_then(|l| {
            l.running
                .iter_mut()
                .find_map(|r| r.child.try_wait().ok().flatten())
        });
        if let Some(status) = ended {
            let code = child::code(status);
            report::log(
                global,
                &format!("dev: the app ended with exit code {code}; waiting for a change"),
            );
            if let Some(l) = live.take() {
                l.stop(SIGTERM as usize);
            }
        }
        watcher.pause();
    }
}

/// Follows the files of `project`, whose configuration may change.
fn watcher(project: &Project) -> Watcher<'_> {
    let now = || find_project_at(Some(&project.root)).ok();
    Watcher::new(
        move || now().map(|p| watched_roots(&p)),
        watched_roots(project),
    )
}

fn reject_unsupported_dev_flags(
    options: &RunArguments,
    project: &Project,
    global: &GlobalArguments,
) -> Option<ExitCode> {
    if vm::is_vm_target(options.target.as_deref(), Some(project)) {
        let diag = vm::unsupported_dev_diagnostic();
        report::render(global, &SourceMap::default(), &[diag]);
        return Some(ExitCode::from(2));
    }
    if options.attach.is_some() || options.attach_token_file.is_some() {
        let diag = Diagnostic::new(
            codes::P012,
            Severity::Error,
            "`--attach` is only supported on `flick run --target vm`",
        );
        report::render(global, &SourceMap::default(), &[diag]);
        return Some(ExitCode::from(2));
    }
    if options.resources {
        let diag = Diagnostic::new(
            codes::P012,
            Severity::Error,
            "`--resources` is only supported on `flick run`",
        );
        report::render(global, &SourceMap::default(), &[diag]);
        return Some(ExitCode::from(2));
    }
    None
}

fn stop_previous(old: Live, global: &GlobalArguments) -> Result<(), ExitCode> {
    report::log(global, "dev: stopping the running version");
    let code = old.stop(SIGTERM as usize);
    // 143: interrupted and cleaned up; 0: it had ended
    if code != 143 && code != 0 {
        let d = Diagnostic::new(
            codes::P021,
            Severity::Error,
            format!(
                "the running version did not shut down cleanly (exit code {code}): restarts stop"
            ),
        );
        report::render(global, &SourceMap::default(), &[d]);
        return Err(ExitCode::from(1));
    }
    Ok(())
}

fn dev_client_only(
    project: &Project,
    options: &RunArguments,
    only: &str,
    signals: &AtomicUsize,
    global: &GlobalArguments,
) -> ExitCode {
    match spawn_client(project, options, Some(only), &options.args, global) {
        Ok(Some(running)) => match running.wait(signals) {
            Ok(status) => ExitCode::from(child::code(status)),
            Err(_) => ExitCode::from(1),
        },
        Ok(None) => ExitCode::from(2),
        Err(diag) => {
            let code = report::exit_code(slice::from_ref(&diag));
            report::render(global, &SourceMap::default(), &[diag]);
            code
        }
    }
}

fn start_dev_pages(
    project: &Project,
    options: &RunArguments,
    several: bool,
    global: &GlobalArguments,
) -> Result<Option<Running>, ExitCode> {
    if !(several && project.config.entries.iter().any(|e| e.client)) {
        return Ok(None);
    }
    spawn_client(project, options, None, &[], global).map_err(|diag| {
        let code = report::exit_code(slice::from_ref(&diag));
        report::render(global, &SourceMap::default(), &[diag]);
        code
    })
}

fn spawn_client(
    project: &Project,
    options: &RunArguments,
    entry: Option<&str>,
    args: &[String],
    global: &GlobalArguments,
) -> Result<Option<Running>, Diagnostic> {
    #[cfg(feature = "wasm-backends")]
    {
        contributed::spawn_dev_client(project, options.target.as_deref(), entry, args, global)
    }
    #[cfg(not(feature = "wasm-backends"))]
    {
        let _ = (project, options, entry, args, global);
        Err(Diagnostic::new(
            codes::P067,
            Severity::Error,
            "client entries require WebAssembly backend support",
        ))
    }
}
