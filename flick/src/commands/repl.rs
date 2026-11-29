//! `flick repl`: interactive REPL session driven by a backend-neutral [`ReplEngine`].

#[cfg(feature = "vm")]
use std::io;
use std::process::ExitCode;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::source::SourceMap;

#[cfg(feature = "vm")]
use crate::args::Color;
use crate::args::{GlobalArguments, ReplArguments};
#[cfg(feature = "vm")]
use crate::repl::{self, vm_engine::VmReplEngine};
use crate::report;
use crate::vm;

/// Runs `flick repl`.
pub fn repl(options: &ReplArguments, global: &GlobalArguments) -> ExitCode {
    if let Some(target) = options.target.as_deref()
        && target != "vm"
    {
        let diag = Diagnostic::new(
            codes::P012,
            Severity::Error,
            format!(
                "`flick repl --target {target}` is not supported yet; use `--target vm` (default)"
            ),
        );
        report::render(global, &SourceMap::default(), &[diag]);
        return ExitCode::from(2);
    }

    #[cfg(not(feature = "vm"))]
    {
        let _ = options;
        let diag = vm::disabled_diagnostic();
        report::render(global, &SourceMap::default(), &[diag]);
        ExitCode::from(2)
    }

    #[cfg(feature = "vm")]
    {
        run_vm_repl(options, global)
    }
}

#[cfg(feature = "vm")]
fn run_vm_repl(options: &ReplArguments, global: &GlobalArguments) -> ExitCode {
    use std::env;
    use std::io::IsTerminal as _;
    use std::path::PathBuf;
    use std::sync::Arc;
    use std::sync::atomic::AtomicBool;
    use std::time::Duration;

    use flick_core::repl::PrintOptions;
    use signal_hook::consts::SIGINT;
    use signal_hook::flag;

    use crate::repl::LoopOptions;
    use crate::repl::output::{DEFAULT_MAX_VALUE_BYTES, current_terminal_width};
    use crate::repl::worker::SessionWorker;

    const DEFAULT_EVAL_TIMEOUT: Duration = Duration::from_secs(60);

    if let Some(code) = check_repl_tier(options, global) {
        return code;
    }

    let interrupt = Arc::new(AtomicBool::new(false));
    let _ = flag::register(SIGINT, Arc::clone(&interrupt));

    let stdin = io::stdin();
    let eval_mode = !options.eval.is_empty();
    let interactive = !eval_mode && stdin.is_terminal();
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    let color = resolve_repl_color(global.color, interactive, stdout.is_terminal());
    let print_options = PrintOptions::plain()
        .with_width(current_terminal_width())
        .with_color(color);
    let mut worker = SessionWorker::new(
        move || VmReplEngine::with_print_options(print_options),
        print_options,
        DEFAULT_MAX_VALUE_BYTES,
    );

    if eval_mode {
        let loop_opts = LoopOptions {
            interactive: false,
            keep_going: options.keep_going,
            color,
            timeout: Some(DEFAULT_EVAL_TIMEOUT),
        };
        return finish_repl_summary(repl::run_eval_phrases(
            &mut worker,
            &options.eval,
            &mut stdout,
            &mut stderr,
            &loop_opts,
            &interrupt,
        ));
    }

    if interactive {
        let start_dir = global
            .project
            .as_deref()
            .map(PathBuf::from)
            .or_else(|| env::current_dir().ok());
        let project_root = start_dir
            .as_deref()
            .and_then(repl::history::find_project_root);
        let interactive_opts = repl::editor::InteractiveOptions {
            project_root,
            color,
        };
        return match repl::editor::run_interactive_loop(
            &mut worker,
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
        };
    }

    let loop_opts = LoopOptions {
        interactive: false,
        keep_going: options.keep_going,
        color,
        timeout: None,
    };
    finish_repl_summary(repl::run_loop(
        &mut worker,
        stdin.lock(),
        &mut stdout,
        &mut stderr,
        &loop_opts,
        &interrupt,
    ))
}

#[cfg(feature = "vm")]
fn check_repl_tier(options: &ReplArguments, global: &GlobalArguments) -> Option<ExitCode> {
    match vm::resolve_tier(options.vm_tier.as_deref().or(Some("0")), None) {
        Ok(vm::VmTier::Tier0) => None,
        Ok(vm::VmTier::Tier1) => {
            let diag = Diagnostic::new(
                codes::P012,
                Severity::Error,
                "`flick repl --vm-tier 1` is not supported yet; use `--vm-tier 0`",
            );
            report::render(global, &SourceMap::default(), &[diag]);
            Some(ExitCode::from(2))
        }
        Err(diagnostics) => {
            report::render(global, &SourceMap::default(), &diagnostics);
            Some(report::exit_code(&diagnostics))
        }
    }
}

#[cfg(feature = "vm")]
fn resolve_repl_color(color: Color, interactive: bool, stdout_tty: bool) -> bool {
    use std::env;

    match color {
        Color::Always => true,
        Color::Never => false,
        Color::Auto => {
            interactive
                && stdout_tty
                && env::var_os("NO_COLOR").is_none()
                && env::var("TERM").ok().as_deref() != Some("dumb")
        }
    }
}

#[cfg(feature = "vm")]
fn finish_repl_summary(outcome: io::Result<repl::RunSummary>) -> ExitCode {
    match outcome {
        Ok(summary) if summary.had_error => ExitCode::from(1),
        Ok(_) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("repl I/O error: {err}");
            ExitCode::from(1)
        }
    }
}
