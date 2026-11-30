//! Shared REPL phrase and `:` command dispatch, `:fix` confirmation, and
//! bounded response rendering.

use std::io::{self, BufRead, Write};
use std::sync::Arc;
use std::sync::atomic::Ordering;

use flick_core::repl::SearchLimit;

use super::config;
use super::engine::{EngineResponse, FixPreview, ReplEngine};
use super::output::OutputBuffer;
use super::project_cmds::dispatch_project_command;
use super::session_io::{self, TranscriptEntry};
use super::view::{CodeViewKind, parse_view_args};
use super::{DispatchOutcome, DispatchState, InterruptHandle};

#[derive(Clone, Copy)]
enum FixMode {
    Confirm,
    Force,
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
    let trimmed = phrase.trim();
    if trimmed.is_empty() {
        return Ok(DispatchOutcome::Continue);
    }
    // Refresh live terminal width and settings before every phrase.
    state.sync_engine(engine);
    state.last_failed = false;
    if trimmed.starts_with(':') {
        let cmd = trimmed.split_whitespace().next().unwrap_or("");
        let outcome = dispatch_command(
            engine,
            trimmed,
            confirm_reader,
            state,
            stdout,
            stderr,
            interrupt,
        )?;
        let record_cmd = !matches!(cmd, ":stash" | ":quit" | ":q")
            && (!matches!(cmd, ":load" | ":edit") || state.last_failed);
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
    finish_response(response, engine.interrupt_note(), state, stdout, stderr)
}

fn dispatch_command<E, WOut, WErr>(
    engine: &mut E,
    line: &str,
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
    let (cmd, rest) = match line.find(char::is_whitespace) {
        Some(idx) => (&line[..idx], line[idx..].trim()),
        None => (line, ""),
    };
    match cmd {
        ":quit" | ":q" => Ok(DispatchOutcome::Quit),
        ":help" | ":h" => {
            super::help::write_help(stdout)?;
            Ok(DispatchOutcome::Continue)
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
        ":output" => {
            state.output.show_last(stdout, stderr)?;
            Ok(DispatchOutcome::Continue)
        }
        ":set" => dispatch_set_command(engine, rest, state, stdout, stderr),
        ":t" | ":type" | ":k" | ":kind" | ":i" | ":info" | ":browse" | ":b" | ":doc"
        | ":search" => dispatch_inspect_command(engine, cmd, rest, state, stdout, stderr),
        ":js" | ":go" | ":lua" | ":ir" | ":bc" => {
            dispatch_view_command(engine, cmd, rest, state, stdout, stderr)
        }
        ":fix" => dispatch_fix_command(
            engine,
            FixMode::Confirm,
            confirm_reader,
            state,
            stdout,
            stderr,
            interrupt,
        ),
        ":fix!" => dispatch_fix_command(
            engine,
            FixMode::Force,
            confirm_reader,
            state,
            stdout,
            stderr,
            interrupt,
        ),
        ":reload" | ":reload!" | ":module" | ":redef" | ":migrate" => {
            dispatch_project_command(engine, cmd, rest, confirm_reader, state, stdout, stderr)
        }
        ":handle" | ":provide" | ":bg" | ":jobs" | ":kill" | ":backend" | ":restart" | ":rerun"
        | ":compare" | ":time" | ":alloc" | ":profile" => {
            dispatch_runtime_command(engine, cmd, rest, state, stdout, stderr, interrupt)
        }
        other => {
            writeln!(stderr, "unknown command `{other}` (try `:help`)")?;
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
            writeln!(stderr, "{msg}")?;
            stderr.flush()?;
            Ok(record_error(state))
        }
    }
}

#[allow(clippy::too_many_lines)]
fn dispatch_runtime_command<E, WOut, WErr>(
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
    match cmd {
        ":handle" => {
            if rest.is_empty() {
                writeln!(stderr, "usage: :handle <handler expr>")?;
                return Ok(record_error(state));
            }
            interrupt.store(false, Ordering::Release);
            let outcome = engine.handle(rest, Arc::clone(interrupt));
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(outcome, engine.interrupt_note(), state, stdout, stderr)
        }
        ":provide" => {
            if rest.is_empty() {
                writeln!(stderr, "usage: :provide <layer expr>")?;
                return Ok(record_error(state));
            }
            interrupt.store(false, Ordering::Release);
            let outcome = engine.provide(rest, Arc::clone(interrupt));
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(outcome, engine.interrupt_note(), state, stdout, stderr)
        }
        ":bg" => {
            if rest.is_empty() {
                writeln!(stderr, "usage: :bg <task expr>")?;
                return Ok(record_error(state));
            }
            let outcome = engine.spawn_bg(rest);
            finish_response(outcome, None, state, stdout, stderr)
        }
        ":jobs" => {
            let jobs = engine.list_jobs();
            if jobs.is_empty() {
                writeln!(stdout, "(no background jobs)")?;
            } else {
                for job in jobs {
                    writeln!(stdout, "{job}")?;
                }
            }
            stdout.flush()?;
            Ok(DispatchOutcome::Continue)
        }
        ":kill" => {
            if let Ok(id) = rest.parse::<u64>() {
                let outcome = engine.kill_job(id);
                return finish_response(outcome, None, state, stdout, stderr);
            }
            writeln!(stderr, "usage: :kill <job-id>")?;
            Ok(record_error(state))
        }
        ":backend" => {
            if rest.is_empty() {
                writeln!(stdout, "{}", engine.list_backends())?;
                stdout.flush()?;
                return Ok(DispatchOutcome::Continue);
            }
            let outcome = engine.switch_backend(rest);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(outcome, None, state, stdout, stderr)
        }
        ":restart" => {
            if !rest.is_empty() {
                writeln!(stderr, "usage: :restart")?;
                return Ok(record_error(state));
            }
            let outcome = engine.restart();
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(outcome, None, state, stdout, stderr)
        }
        ":rerun" => {
            let Ok(id) = rest.parse::<usize>() else {
                writeln!(stderr, "usage: :rerun <phrase-number>")?;
                return Ok(record_error(state));
            };
            if id == 0 {
                writeln!(stderr, "usage: :rerun <phrase-number>")?;
                return Ok(record_error(state));
            }
            interrupt.store(false, Ordering::Release);
            let outcome = engine.rerun(id, Arc::clone(interrupt));
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(outcome, engine.interrupt_note(), state, stdout, stderr)
        }
        ":compare" => {
            interrupt.store(false, Ordering::Release);
            let outcome = engine.compare(rest, Arc::clone(interrupt));
            interrupt.store(false, Ordering::Release);
            finish_response(outcome, engine.interrupt_note(), state, stdout, stderr)
        }
        ":time" => {
            interrupt.store(false, Ordering::Release);
            let outcome = engine.measure_time(rest, Arc::clone(interrupt));
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(outcome, engine.interrupt_note(), state, stdout, stderr)
        }
        ":alloc" => {
            interrupt.store(false, Ordering::Release);
            let outcome = engine.measure_alloc(rest, Arc::clone(interrupt));
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(outcome, engine.interrupt_note(), state, stdout, stderr)
        }
        ":profile" => {
            interrupt.store(false, Ordering::Release);
            let outcome = engine.measure_profile(rest, Arc::clone(interrupt));
            interrupt.store(false, Ordering::Release);
            write_notices(engine.replay_notices(), stderr)?;
            finish_response(outcome, engine.interrupt_note(), state, stdout, stderr)
        }
        _ => Ok(DispatchOutcome::Continue),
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
            writeln!(stderr, "no failed phrase to fix")?;
            stderr.flush()?;
            Ok(record_error(state))
        }
        FixPreview::NoSafeFixes { report } => {
            writeln!(stderr, "{report}")?;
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
            finish_response(outcome, engine.interrupt_note(), state, stdout, stderr)
        }
    }
}

fn dispatch_inspect_command<E, WOut, WErr>(
    engine: &mut E,
    cmd: &str,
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
    let outcome = match cmd {
        ":t" | ":type" => {
            if rest.is_empty() {
                writeln!(stderr, "usage: :t <expr>")?;
                return Ok(record_error(state));
            }
            engine.type_of(rest)
        }
        ":k" | ":kind" => {
            if rest.is_empty() {
                writeln!(stderr, "usage: :k <type>")?;
                return Ok(record_error(state));
            }
            engine.kind_of(rest)
        }
        ":i" | ":info" => {
            if rest.is_empty() {
                writeln!(stderr, "usage: :i <name>")?;
                return Ok(record_error(state));
            }
            engine.info_of(rest)
        }
        ":browse" | ":b" => engine.browse(rest),
        ":doc" => {
            if rest.is_empty() {
                writeln!(stderr, "usage: :doc <name>")?;
                return Ok(record_error(state));
            }
            engine.doc_of(rest)
        }
        ":search" => {
            let (query, limit) = parse_search_args(rest);
            if query.is_empty() {
                writeln!(stderr, "usage: :search [--all] <type-or-name>")?;
                return Ok(record_error(state));
            }
            engine.search(query, limit)
        }
        _ => return Ok(DispatchOutcome::Continue),
    };
    finish_response(outcome, None, state, stdout, stderr)
}

fn parse_search_args(rest: &str) -> (&str, SearchLimit) {
    let trimmed = rest.trim();
    if let Some(after) = trimmed.strip_prefix("--all")
        && (after.is_empty() || after.starts_with(char::is_whitespace))
    {
        return (after.trim(), SearchLimit::All);
    }
    if let Some(before) = trimmed.strip_suffix("--all")
        && (before.is_empty() || before.ends_with(char::is_whitespace))
    {
        return (before.trim(), SearchLimit::All);
    }
    (trimmed, SearchLimit::Default)
}

fn dispatch_view_command<E, WOut, WErr>(
    engine: &mut E,
    cmd: &str,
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
    let Some(kind) = CodeViewKind::from_command(cmd) else {
        return Ok(DispatchOutcome::Continue);
    };
    let (expr, options) = match parse_view_args(kind, rest) {
        Ok(parsed) => parsed,
        Err(message) => {
            writeln!(stderr, "{message}")?;
            stderr.flush()?;
            return Ok(record_error(state));
        }
    };
    let outcome = engine.code_view(kind, expr, options);
    finish_response(outcome, None, state, stdout, stderr)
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

pub(super) fn finish_response<WOut: Write, WErr: Write>(
    response: EngineResponse,
    interrupt_note: Option<&str>,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<DispatchOutcome> {
    let errored = matches!(
        response,
        EngineResponse::TypedError { .. }
            | EngineResponse::UnhandledEffect { .. }
            | EngineResponse::Error { .. }
    );
    write_response(response, interrupt_note, &mut state.output, stdout, stderr)?;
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
            writeln!(stderr, "error: {message}")?;
            stderr.flush()?;
        }
        EngineResponse::UnhandledEffect {
            stdout: captured,
            hint,
            ..
        } => {
            output.write_stdout(&captured, stdout)?;
            writeln!(stderr, "{hint}")?;
            stderr.flush()?;
        }
        EngineResponse::Interrupted { stdout: captured } => {
            output.write_stdout(&captured, stdout)?;
            if let Some(note) = interrupt_note {
                writeln!(stderr, "interrupted ({note})")?;
            } else {
                writeln!(stderr, "interrupted")?;
            }
            stderr.flush()?;
        }
        EngineResponse::Error {
            stdout: captured,
            message,
        } => {
            output.write_stdout(&captured, stdout)?;
            writeln!(stderr, "{message}")?;
            stderr.flush()?;
        }
    }
    Ok(())
}
