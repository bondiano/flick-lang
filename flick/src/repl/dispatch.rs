//! Shared REPL phrase and `:` command dispatch, `:fix` confirmation, and
//! bounded response rendering.

use std::io::{self, BufRead, Write};
use std::sync::Arc;
use std::sync::atomic::Ordering;

use flick_core::diagnostics::render as diag_render;
use serde::Serialize;

use crate::args::DiagnosticsFormat;

use super::config;
use super::debug_command;
#[cfg(feature = "vm")]
use super::dispatch_inspect::browse_bytecode;
use super::dispatch_inspect::{display_page, inspect_command, open_inspector, page_inspection};
use super::dispatch_runtime::dispatch_runtime_command;
use super::engine::{EngineResponse, FixPreview, ReplEngine, StructuredDiag};
use super::output::OutputBuffer;
use super::project_cmds::dispatch_project_command;
use super::promote_cmd;
use super::session_io::{self, TranscriptEntry};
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
    if trimmed.starts_with(':') {
        let cmd = trimmed.split_whitespace().next().unwrap_or("");
        let outcome = dispatch_command(engine, trimmed, origin, state, stdout, stderr, interrupt)?;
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
    let response = engine.eval(trimmed, Arc::clone(interrupt));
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

fn dispatch_command<E, WOut, WErr>(
    engine: &mut E,
    line: &str,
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
            browse_bytecode(engine, rest, state, stdout, stderr, interrupt)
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
            state,
            stdout,
            stderr,
            interrupt,
        ),
        ":watch" | ":watches" | ":unwatch" => {
            dispatch_watch_command(engine, cmd, rest, state, stdout, stderr, interrupt)
        }
        ":reload" | ":reload!" | ":module" | ":pin" | ":redef" | ":migrate" => {
            dispatch_project_command(engine, cmd, rest, confirm_reader, state, stdout, stderr)
        }
        ":handle" | ":provide" | ":bg" | ":jobs" | ":kill" | ":backend" | ":restart" | ":rerun"
        | ":compare" | ":time" | ":test" | ":alloc" | ":profile" => {
            dispatch_runtime_command(engine, cmd, rest, state, stdout, stderr, interrupt)
        }
        other => dispatch_debug_command(engine, other, rest, state, stdout, stderr, interrupt),
    }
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

fn dispatch_fix_command<E, WOut, WErr>(
    engine: &mut E,
    mode: FixMode,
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
            let outcome = engine.eval(&rewritten, Arc::clone(interrupt));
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

pub(super) fn write_notices<WErr: Write>(notices: &[String], stderr: &mut WErr) -> io::Result<()> {
    for notice in notices {
        writeln!(stderr, "{notice}")?;
    }
    if !notices.is_empty() {
        stderr.flush()?;
    }
    Ok(())
}

pub(super) fn write_error_message<WErr: Write>(
    state: &DispatchState,
    stderr: &mut WErr,
    message: &str,
) -> io::Result<()> {
    match state.diagnostics {
        DiagnosticsFormat::Human => writeln!(stderr, "{message}"),
        DiagnosticsFormat::Json => {
            write_json_fallback(stderr, None, "error", &strip_ansi(message), None)
        }
    }
}

pub(super) fn finish_response<E, WOut, WErr>(
    engine: &E,
    response: EngineResponse,
    interrupt_note: Option<&str>,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine + ?Sized,
    WOut: Write,
    WErr: Write,
{
    let errored = matches!(
        response,
        EngineResponse::TypedError { .. }
            | EngineResponse::UnhandledEffect { .. }
            | EngineResponse::Error { .. }
    );
    if let EngineResponse::Output { result, .. } = &response {
        state.last_result.clone_from(result);
    }
    let last_diags = if state.diagnostics == DiagnosticsFormat::Json
        && matches!(response, EngineResponse::Error { .. })
    {
        engine.last_diagnostics()
    } else {
        Vec::new()
    };
    write_response(
        response,
        interrupt_note,
        &last_diags,
        state.diagnostics,
        &mut state.output,
        stdout,
        stderr,
    )?;
    if errored {
        return Ok(record_error(state));
    }
    Ok(DispatchOutcome::Continue)
}

pub(super) fn record_error(state: &mut DispatchState) -> DispatchOutcome {
    state.had_error = true;
    state.last_failed = true;
    if state.stop_on_error() {
        DispatchOutcome::Quit
    } else {
        DispatchOutcome::Continue
    }
}

fn write_response<WOut: Write, WErr: Write>(
    response: EngineResponse,
    interrupt_note: Option<&str>,
    last_diags: &[StructuredDiag],
    diagnostics_format: DiagnosticsFormat,
    output: &mut OutputBuffer,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<()> {
    match response {
        EngineResponse::Output {
            stdout: captured,
            result,
        } => {
            output.write_stdout(&captured, stdout)?;
            if let Some(line) = result {
                writeln!(stdout, "{line}")?;
            }
            stdout.flush()?;
        }
        EngineResponse::TypedError {
            stdout: captured,
            message,
        } => {
            output.write_stdout(&captured, stdout)?;
            stdout.flush()?;
            match diagnostics_format {
                DiagnosticsFormat::Human => writeln!(stderr, "error: {message}")?,
                DiagnosticsFormat::Json => {
                    let clean = format!("error: {}", strip_ansi(&message));
                    write_json_fallback(stderr, None, "error", &clean, None)?;
                }
            }
            stderr.flush()?;
        }
        EngineResponse::UnhandledEffect {
            stdout: captured,
            hint,
            ..
        } => {
            output.write_stdout(&captured, stdout)?;
            stdout.flush()?;
            match diagnostics_format {
                DiagnosticsFormat::Human => writeln!(stderr, "{hint}")?,
                DiagnosticsFormat::Json => {
                    write_json_fallback(stderr, None, "error", &strip_ansi(&hint), None)?;
                }
            }
            stderr.flush()?;
        }
        EngineResponse::Interrupted { stdout: captured } => {
            output.write_stdout(&captured, stdout)?;
            stdout.flush()?;
            let line = match interrupt_note {
                Some(note) => format!("interrupted ({note})"),
                None => "interrupted".to_owned(),
            };
            match diagnostics_format {
                DiagnosticsFormat::Human => writeln!(stderr, "{line}")?,
                DiagnosticsFormat::Json => {
                    write_json_fallback(stderr, None, "error", &strip_ansi(&line), None)?;
                }
            }
            stderr.flush()?;
        }
        EngineResponse::Error {
            stdout: captured,
            message,
        } => {
            output.write_stdout(&captured, stdout)?;
            stdout.flush()?;
            match diagnostics_format {
                DiagnosticsFormat::Human => writeln!(stderr, "{message}")?,
                DiagnosticsFormat::Json => {
                    if last_diags.is_empty() {
                        write_json_fallback(stderr, None, "error", &strip_ansi(&message), None)?;
                    } else {
                        for diag in last_diags {
                            if let Some(line) = &diag.json {
                                writeln!(stderr, "{line}")?;
                            } else {
                                write_json_fallback(
                                    stderr,
                                    Some(&diag.code),
                                    diag.severity,
                                    &diag.message,
                                    Some(JsonRange {
                                        start: diag.start,
                                        end: diag.end,
                                    }),
                                )?;
                            }
                        }
                    }
                }
            }
            stderr.flush()?;
        }
    }
    Ok(())
}

#[derive(Serialize)]
struct JsonRange {
    start: u32,
    end: u32,
}

#[derive(Serialize)]
#[serde(rename_all = "kebab-case")]
struct FallbackJsonDiag<'a> {
    schema_version: u32,
    #[serde(rename = "type")]
    kind: &'static str,
    code: Option<&'a str>,
    severity: &'a str,
    message: &'a str,
    path: Option<&'a str>,
    range: Option<JsonRange>,
    related: [(); 0],
    fixes: [(); 0],
}

fn write_json_fallback<WErr: Write>(
    stderr: &mut WErr,
    code: Option<&str>,
    severity: &str,
    message: &str,
    range: Option<JsonRange>,
) -> io::Result<()> {
    let event = FallbackJsonDiag {
        schema_version: diag_render::SCHEMA_VERSION,
        kind: "diagnostic",
        code,
        severity,
        message,
        path: None,
        range,
        related: [],
        fixes: [],
    };
    let line = serde_json::to_string(&event).expect("fallback diagnostic serializes");
    writeln!(stderr, "{line}")
}

fn strip_ansi(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let mut chars = input.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\x1b' && chars.peek() == Some(&'[') {
            let _ = chars.next();
            for c in chars.by_ref() {
                if ('@'..='~').contains(&c) {
                    break;
                }
            }
        } else {
            out.push(ch);
        }
    }
    out
}
