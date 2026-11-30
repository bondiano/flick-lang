//! `flick repl`: interactive REPL session driven by a backend-neutral [`ReplEngine`].

use std::env;
use std::io::{self, IsTerminal as _};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::repl::PrintOptions;
use flick_core::source::SourceMap;
use signal_hook::consts::SIGINT;
use signal_hook::flag;

use crate::args::{Color, GlobalArguments, ReplArguments};
use crate::repl::LoopOptions;
use crate::repl::backend_switch::{SwitchingReplEngine, resolve_cli_backend};
use crate::repl::output::current_terminal_width;
#[cfg(feature = "vm")]
use crate::repl::vm_project::ProjectContext;
use crate::repl::{self};
use crate::report;
use crate::vm;

const DEFAULT_EVAL_TIMEOUT: Duration = Duration::from_secs(60);

/// Runs `flick repl`.
pub fn repl(options: &ReplArguments, global: &GlobalArguments) -> ExitCode {
    let target = options.target.as_deref().unwrap_or("vm");
    let stdin = io::stdin();
    let eval_mode = !options.eval.is_empty();
    let interactive = !eval_mode && stdin.is_terminal();
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    let color = resolve_repl_color(global.color, interactive, stdout.is_terminal());
    let print_options = PrintOptions::plain()
        .with_width(current_terminal_width())
        .with_color(color);

    let mut engine = if target == "vm" {
        match start_vm_engine(options, global, print_options) {
            Ok(engine) => engine,
            Err(code) => return code,
        }
    } else {
        match resolve_cli_backend(target, print_options) {
            Ok(backend_engine) => SwitchingReplEngine::new_backend(
                backend_engine,
                print_options,
                Box::new(resolve_cli_backend),
            ),
            Err(message) => {
                let diag = Diagnostic::new(codes::P012, Severity::Error, message);
                report::render(global, &SourceMap::default(), &[diag]);
                return ExitCode::from(2);
            }
        }
    };

    let interrupt = Arc::new(AtomicBool::new(false));
    let _ = flag::register(SIGINT, Arc::clone(&interrupt));

    if eval_mode {
        let loop_opts = LoopOptions {
            interactive: false,
            keep_going: options.keep_going,
            color,
            timeout: Some(DEFAULT_EVAL_TIMEOUT),
        };
        return finish_repl_summary(repl::run_eval_phrases(
            &mut engine,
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
            watch: options.watch,
        };
        return match repl::editor::run_interactive_loop(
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
        };
    }

    let loop_opts = LoopOptions {
        interactive: false,
        keep_going: options.keep_going,
        color,
        timeout: None,
    };
    finish_repl_summary(repl::run_loop(
        &mut engine,
        stdin.lock(),
        &mut stdout,
        &mut stderr,
        &loop_opts,
        &interrupt,
    ))
}

fn start_vm_engine(
    options: &ReplArguments,
    global: &GlobalArguments,
    print_options: PrintOptions,
) -> Result<SwitchingReplEngine, ExitCode> {
    #[cfg(not(feature = "vm"))]
    {
        let _ = (options, print_options);
        let diag = vm::disabled_diagnostic();
        report::render(global, &SourceMap::default(), &[diag]);
        Err(ExitCode::from(2))
    }

    #[cfg(feature = "vm")]
    {
        match vm::resolve_tier(options.vm_tier.as_deref().or(Some("0")), None) {
            Ok(vm::VmTier::Tier0) => {}
            Ok(vm::VmTier::Tier1) => {
                let diag = Diagnostic::new(
                    codes::P012,
                    Severity::Error,
                    "`flick repl --vm-tier 1` is not supported yet; use `--vm-tier 0`",
                );
                report::render(global, &SourceMap::default(), &[diag]);
                return Err(ExitCode::from(2));
            }
            Err(diagnostics) => {
                report::render(global, &SourceMap::default(), &diagnostics);
                return Err(report::exit_code(&diagnostics));
            }
        }
        let start_dir = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
        let project_context = ProjectContext {
            start_dir,
            explicit_project: global.project.as_deref().map(PathBuf::from),
        };
        Ok(SwitchingReplEngine::new_vm_with_project(
            print_options,
            Box::new(resolve_cli_backend),
            project_context,
        ))
    }
}

fn resolve_repl_color(color: Color, interactive: bool, stdout_tty: bool) -> bool {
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
