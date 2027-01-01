//! Client transport and [`super::ReplEngine`] implementation for `flick repl --attach`.

mod client;
mod debugger;
mod engine;
mod engine_eval;
mod redef;

use std::env;
use std::io;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

use flick_core::repl::PrintOptions;
use signal_hook::consts::SIGINT;
use signal_hook::{flag, low_level};

use crate::args::{GlobalArguments, ReplArguments};
use crate::repl::{LoopOptions, RunSummary, editor, history, run_eval_phrases, run_loop};

pub use engine::AttachReplEngine;

const DEFAULT_EVAL_TIMEOUT: Duration = Duration::from_secs(60);

/// Connects to an attached VM process and runs `--eval`, interactive, or piped REPL input.
pub fn run_attach_repl(
    attach_raw: &str,
    token_file: Option<&Path>,
    options: &ReplArguments,
    global: &GlobalArguments,
    print_options: PrintOptions,
    color: bool,
    interactive: bool,
) -> ExitCode {
    let mut engine = match AttachReplEngine::connect(attach_raw, token_file, print_options) {
        Ok(engine) => engine,
        Err(err) => {
            eprintln!("repl attach error: {err}");
            return ExitCode::from(1);
        }
    };

    let interrupt = Arc::new(AtomicBool::new(false));
    let sigint_id = flag::register(SIGINT, Arc::clone(&interrupt)).ok();

    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    let code = if !options.eval.is_empty() {
        let loop_opts = LoopOptions {
            interactive: false,
            keep_going: options.keep_going,
            color,
            timeout: Some(DEFAULT_EVAL_TIMEOUT),
            diagnostics: global.diagnostics,
        };
        finish_summary(run_eval_phrases(
            &mut engine,
            &options.eval,
            &mut stdout,
            &mut stderr,
            &loop_opts,
            &interrupt,
        ))
    } else if interactive {
        let start_dir = global
            .project
            .as_deref()
            .map(PathBuf::from)
            .or_else(|| env::current_dir().ok());
        let project_root = start_dir.as_deref().and_then(history::find_project_root);
        let interactive_opts = editor::InteractiveOptions {
            project_root,
            color,
            watch: false,
            diagnostics: global.diagnostics,
        };
        match editor::run_interactive_loop(
            &mut engine,
            &mut stdout,
            &mut stderr,
            &interrupt,
            &interactive_opts,
        ) {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("repl I/O error: {err}");
                ExitCode::from(1)
            }
        }
    } else {
        let stdin = io::stdin();
        let loop_opts = LoopOptions {
            interactive: false,
            keep_going: options.keep_going,
            color,
            timeout: None,
            diagnostics: global.diagnostics,
        };
        finish_summary(run_loop(
            &mut engine,
            stdin.lock(),
            &mut stdout,
            &mut stderr,
            &loop_opts,
            &interrupt,
        ))
    };

    if let Some(id) = sigint_id {
        let _ = low_level::unregister(id);
    }
    code
}

fn finish_summary(outcome: io::Result<RunSummary>) -> ExitCode {
    match outcome {
        Ok(summary) if summary.had_error => ExitCode::from(1),
        Ok(_) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("repl I/O error: {err}");
            ExitCode::from(1)
        }
    }
}
