//! Shared REPL phrase and `:` command dispatch, `:fix` confirmation, and
//! bounded response rendering.

use std::io::{self, BufRead, Write};
use std::sync::Arc;
use std::sync::atomic::Ordering;

use super::config;
use super::debug_command;
#[cfg(feature = "vm")]
use super::dispatch_inspect::browse_bytecode;
use super::dispatch_inspect::{display_page, inspect_command, open_inspector, page_inspection};
pub(super) use super::dispatch_response::{
    finish_response, record_error, write_error_message, write_notices,
};
use super::dispatch_runtime::dispatch_runtime_command;
use super::engine::{EngineResponse, FixPreview, ReplEngine};
use super::project_cmds::dispatch_project_command;
use super::promote_cmd;
use super::session_io::{self, TranscriptEntry};
use super::spinner::{WaitSpinner, with_spinner};
use super::terminal;
use super::watches::dispatch_watch_command;
use super::{DispatchOutcome, DispatchState, InterruptHandle};

#[derive(Clone, Copy)]
enum FixMode {
    Confirm,
    Force,
}

enum InputOrigin<'a> {
    Terminal,
    Stream(Option<&'a mut dyn BufRead>),
}

pub(crate) fn dispatch_input<E, WOut, WErr>(
    engine: &mut E,
    phrase: &str,
    confirm_reader: Option<&mut dyn BufRead>,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    dispatch(
        engine,
        phrase,
        InputOrigin::Stream(confirm_reader),
        state,
        stdout,
        stderr,
        interrupt,
    )
}

pub(super) fn dispatch_terminal_input<E, WOut, WErr>(
    engine: &mut E,
    phrase: &str,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    dispatch(
        engine,
        phrase,
        InputOrigin::Terminal,
        state,
        stdout,
        stderr,
        interrupt,
    )
}

fn dispatch<E, WOut, WErr>(
    engine: &mut E,
    phrase: &str,
    origin: InputOrigin<'_>,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    let trimmed = phrase.trim();
    if trimmed.is_empty() {
        return Ok(DispatchOutcome::Continue);
    }
    // Refresh live terminal width and settings before every phrase.
    state.sync_engine(engine);
    state.last_failed = false;
    state.last_result = None;
    let spinner = WaitSpinner::for_repl(state, matches!(origin, InputOrigin::Terminal));
    if trimmed.starts_with(':') {
        let cmd = trimmed.split_whitespace().next().unwrap_or("");
        let outcome = dispatch_command(
            engine, trimmed, origin, spinner, state, stdout, stderr, interrupt,
        )?;
        // `:stash` writes a pin as the transcript's header, not as a step
        let record_cmd = !matches!(cmd, ":stash" | ":pin" | ":quit" | ":q" | ":tui" | ":debug")
            && (state.last_failed
                || (!matches!(cmd, ":load" | ":edit")
                    && session_io::is_replayable_command(trimmed)));
        if record_cmd {
            state.transcript.push(TranscriptEntry {
                input: trimmed.to_owned(),
                succeeded: !state.last_failed,
                is_command: true,
            });
        }
        return Ok(outcome);
    }
    interrupt.store(false, Ordering::Release);
    let response = with_spinner(spinner, "evaluating", || {
        engine.eval(trimmed, Arc::clone(interrupt))
    });
    interrupt.store(false, Ordering::Release);
    let succeeded = matches!(response, EngineResponse::Output { .. });
    state.transcript.push(TranscriptEntry {
        input: trimmed.to_owned(),
        succeeded,
        is_command: false,
    });
    write_notices(engine.replay_notices(), stderr)?;
    finish_response(
        engine,
        response,
        engine.interrupt_note(),
        state,
        stdout,
        stderr,
    )
}

#[expect(clippy::too_many_arguments, reason = "REPL command dispatch state")]
fn dispatch_command<E, WOut, WErr>(
    engine: &mut E,
    line: &str,
    origin: InputOrigin<'_>,
    spinner: WaitSpinner,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    let (screen, confirm_reader) = match origin {
        InputOrigin::Terminal => (terminal::available(), None),
        InputOrigin::Stream(reader) => (false, reader),
    };
    let (cmd, rest) = match line.find(char::is_whitespace) {
        Some(idx) => (&line[..idx], line[idx..].trim()),
        None => (line, ""),
    };
    match cmd {
        ":quit" | ":q" => Ok(DispatchOutcome::Quit),
        ":paste" => {
            let msg = if rest.is_empty() {
                "`:paste` is only available in interactive terminal or piped sessions"
            } else {
                "usage: :paste"
            };
            write_error_message(state, stderr, msg)?;
            stderr.flush()?;
            Ok(record_error(state))
        }
        ":help" | ":h" | ":?" => {
            let help = super::help::HELP;
            if !screen || !display_page("REPL guide", help, stdout, stderr, state.color, interrupt)?
            {
                writeln!(stdout, "Flick REPL\n\n{help}")?;
                stdout.flush()?;
            }
            Ok(DispatchOutcome::Continue)
        }
        ":tui" | ":debug" => {
            dispatch_tui_command(engine, cmd, rest, screen, state, stdout, stderr, interrupt)
        }
        ":save" | ":stash" | ":load" | ":edit" | ":image" => {
            session_io::dispatch_session_io_command(
                engine,
                cmd,
                rest,
                confirm_reader,
                state,
                stdout,
                stderr,
                interrupt,
            )
        }
        ":promote" => promote_cmd::dispatch_promote(engine, rest, state, stdout, stderr),
        ":output" => {
            state.output.show_last(stdout, stderr)?;
            Ok(DispatchOutcome::Continue)
        }
        ":set" => dispatch_set_command(engine, rest, state, stdout, stderr),
        #[cfg(feature = "vm")]
        ":bc" | ":bytecode" if screen => {
            browse_bytecode(engine, rest, spinner, state, stdout, stderr, interrupt)
        }
        ":t" | ":type" | ":k" | ":kind" | ":i" | ":info" | ":browse" | ":b" | ":ls" | ":doc"
        | ":search" | ":deps" | ":dependents" | ":impact" | ":js" | ":go" | ":ir" | ":bc"
        | ":bytecode" => {
            let outcome = inspect_command(engine, cmd, rest);
            if screen && page_inspection(&outcome, cmd, state, stdout, stderr, interrupt)? {
                return Ok(DispatchOutcome::Continue);
            }
            finish_response(engine, outcome, None, state, stdout, stderr)
        }
        ":fix" | ":fix!" => dispatch_fix_command(
            engine,
            if cmd == ":fix!" {
                FixMode::Force
            } else {
                FixMode::Confirm
            },
            confirm_reader,
            spinner,
            state,
            stdout,
            stderr,
            interrupt,
        ),
        ":watch" | ":watches" | ":unwatch" => {
            dispatch_watch_command(engine, cmd, rest, state, stdout, stderr, interrupt)
        }
        ":reload" | ":reload!" | ":module" | ":pin" | ":redef" | ":migrate" => {
            dispatch_project_command(
                engine,
                cmd,
                rest,
                confirm_reader,
                spinner,
                state,
                stdout,
                stderr,
            )
        }
        ":handle" | ":provide" | ":bg" | ":jobs" | ":kill" | ":backend" | ":restart" | ":rerun"
        | ":compare" | ":time" | ":test" | ":alloc" | ":profile" => {
            dispatch_runtime_command(engine, cmd, rest, spinner, state, stdout, stderr, interrupt)
        }
        other => dispatch_debug_command(engine, other, rest, state, stdout, stderr, interrupt),
    }
}

/// Opens `:tui` / `:debug`, reporting usage or non-terminal errors cleanly.
#[expect(clippy::too_many_arguments, reason = "REPL TUI command dispatch state")]
fn dispatch_tui_command<E, WOut, WErr>(
    engine: &mut E,
    cmd: &str,
    rest: &str,
    screen: bool,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    if cmd == ":debug" && rest.is_empty() {
        write_error_message(state, stderr, "usage: :debug <expr>")?;
        return Ok(record_error(state));
    }
    if !screen {
        write_error_message(
            state,
            stderr,
            &format!("`{cmd}` requires a local interactive terminal"),
        )?;
        return Ok(record_error(state));
    }
    open_inspector(engine, rest, state, stdout, stderr, interrupt)
}

/// A debugger command, or else an unknown one.
fn dispatch_debug_command<E, WOut, WErr>(
    engine: &mut E,
    cmd: &str,
    rest: &str,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    match debug_command::parse(cmd, rest) {
        Some(Ok(command)) => {
            interrupt.store(false, Ordering::Release);
            let outcome = engine.debugger(command, Arc::clone(interrupt));
            interrupt.store(false, Ordering::Release);
            finish_response(engine, outcome, None, state, stdout, stderr)
        }
        Some(Err(usage)) => {
            write_error_message(state, stderr, &usage)?;
            Ok(record_error(state))
        }
        None => {
            write_error_message(
                state,
                stderr,
                &format!("unknown command `{cmd}` (try `:help`)"),
            )?;
            Ok(record_error(state))
        }
    }
}

fn dispatch_set_command<E, WOut, WErr>(
    engine: &mut E,
    rest: &str,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    match config::apply_set_session(rest, &mut state.settings, state.config_path.as_deref()) {
        config::SetOutcome::Ok {
            message,
            changed_mode,
        } => {
            state.sync_engine(engine);
            writeln!(stdout, "{message}")?;
            stdout.flush()?;
            Ok(changed_mode.map_or(DispatchOutcome::Continue, DispatchOutcome::SwitchEditMode))
        }
        config::SetOutcome::Error(msg) => {
            write_error_message(state, stderr, &msg)?;
            stderr.flush()?;
            Ok(record_error(state))
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "REPL :fix dispatch state")]
fn dispatch_fix_command<E, WOut, WErr>(
    engine: &mut E,
    mode: FixMode,
    confirm_reader: Option<&mut dyn BufRead>,
    spinner: WaitSpinner,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    match engine.prepare_fix() {
        FixPreview::NothingToFix => {
            write_error_message(state, stderr, "no failed phrase to fix")?;
            stderr.flush()?;
            Ok(record_error(state))
        }
        FixPreview::NoSafeFixes { report } => {
            write_error_message(state, stderr, &report)?;
            stderr.flush()?;
            Ok(record_error(state))
        }
        FixPreview::Ready { report, rewritten } => {
            writeln!(stdout, "{report}")?;
            let confirmed = match mode {
                FixMode::Force => true,
                FixMode::Confirm => {
                    write!(stdout, "Apply fix and resubmit? [y/N] ")?;
                    stdout.flush()?;
                    let mut reply = String::new();
                    let read = if let Some(reader) = confirm_reader {
                        reader.read_line(&mut reply)?
                    } else if state.is_interactive() {
                        io::stdin().lock().read_line(&mut reply)?
                    } else {
                        0
                    };
                    read > 0 && matches!(reply.trim().to_ascii_lowercase().as_str(), "y" | "yes")
                }
            };
            stdout.flush()?;
            if !confirmed {
                writeln!(stderr, "fix cancelled")?;
                stderr.flush()?;
                return Ok(DispatchOutcome::Continue);
            }
            interrupt.store(false, Ordering::Release);
            let outcome = with_spinner(spinner, "evaluating", || {
                engine.eval(&rewritten, Arc::clone(interrupt))
            });
            interrupt.store(false, Ordering::Release);
            finish_response(
                engine,
                outcome,
                engine.interrupt_note(),
                state,
                stdout,
                stderr,
            )
        }
    }
}
