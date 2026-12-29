//! Command dispatch for `:load`, `:reload`, `:reload!`, `:module`, `:pin`, `:redef`, and `:migrate`.

use std::io::{self, BufRead, Write};

use super::dispatch::{finish_response, record_error, write_notices};
use super::engine::{ReloadMode, ReloadOutcome, ReplEngine};
use super::spinner::{WaitSpinner, with_spinner};
use super::{DispatchOutcome, DispatchState};

#[expect(
    clippy::too_many_arguments,
    reason = "REPL project command dispatch state"
)]
pub(crate) fn dispatch_project_command<E, WOut, WErr>(
    engine: &mut E,
    cmd: &str,
    rest: &str,
    confirm_reader: Option<&mut dyn BufRead>,
    spinner: WaitSpinner,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    match cmd {
        ":load" => {
            if rest.trim().is_empty() {
                writeln!(stderr, "usage: :load <file.fl>")?;
                stderr.flush()?;
                return Ok(record_error(state));
            }
            let response = with_spinner(spinner, "loading", || engine.load_file(rest));
            finish_response(engine, response, None, state, stdout, stderr)
        }
        ":module" => {
            let response = engine.set_module(rest);
            finish_response(engine, response, None, state, stdout, stderr)
        }
        ":pin" => {
            let response = engine.pin(rest);
            finish_response(engine, response, None, state, stdout, stderr)
        }
        ":reload" => {
            let mode = if rest.trim() == "--force" || rest.trim() == "-f" {
                ReloadMode::ForceFull
            } else if rest.trim().is_empty() {
                ReloadMode::HotSwap
            } else {
                writeln!(stderr, "usage: :reload [--force]  (or `:reload!`)")?;
                stderr.flush()?;
                return Ok(record_error(state));
            };
            dispatch_reload(engine, mode, confirm_reader, spinner, state, stdout, stderr)
        }
        ":reload!" => dispatch_reload(
            engine,
            ReloadMode::ForceFull,
            confirm_reader,
            spinner,
            state,
            stdout,
            stderr,
        ),
        ":redef" => {
            if rest.trim().is_empty() {
                writeln!(stderr, "usage: :redef <declaration> [with <Old -> New>]")?;
                stderr.flush()?;
                return Ok(record_error(state));
            }
            let response = with_spinner(spinner, "redefining", || engine.redef(rest));
            finish_response(engine, response, None, state, stdout, stderr)
        }
        ":migrate" => {
            let trimmed = rest.trim();
            let Some((cell, expr)) = trimmed.split_once(char::is_whitespace) else {
                writeln!(stderr, "usage: :migrate <cell> <migration_fn>")?;
                stderr.flush()?;
                return Ok(record_error(state));
            };
            let expr = expr.trim();
            if cell.is_empty() || expr.is_empty() {
                writeln!(stderr, "usage: :migrate <cell> <migration_fn>")?;
                stderr.flush()?;
                return Ok(record_error(state));
            }
            let response = with_spinner(spinner, "migrating", || engine.migrate(cell, expr));
            finish_response(engine, response, None, state, stdout, stderr)
        }
        _ => Ok(DispatchOutcome::Continue),
    }
}

fn dispatch_reload<E, WOut, WErr>(
    engine: &mut E,
    mode: ReloadMode,
    confirm_reader: Option<&mut dyn BufRead>,
    spinner: WaitSpinner,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    match with_spinner(spinner, "reloading", || engine.reload(mode)) {
        ReloadOutcome::Unchanged => {
            writeln!(stdout, "no changes to reload")?;
            stdout.flush()?;
            Ok(DispatchOutcome::Continue)
        }
        ReloadOutcome::HotSwapped { summary, .. } => {
            writeln!(stdout, "{summary}")?;
            stdout.flush()?;
            Ok(DispatchOutcome::Continue)
        }
        ReloadOutcome::FullReloaded {
            summary, notices, ..
        } => {
            write_notices(&notices, stderr)?;
            writeln!(stdout, "{summary}")?;
            stdout.flush()?;
            Ok(DispatchOutcome::Continue)
        }
        ReloadOutcome::NeedsConfirmation { report, .. } => {
            writeln!(stderr, "{report}")?;
            stderr.flush()?;
            let confirmed = prompt_full_reload_confirmation(confirm_reader, state, stdout)?;
            if !confirmed {
                writeln!(stderr, "full reload cancelled (previous definitions kept)")?;
                stderr.flush()?;
                return Ok(DispatchOutcome::Continue);
            }
            match with_spinner(spinner, "reloading", || {
                engine.reload(ReloadMode::ForceFull)
            }) {
                ReloadOutcome::FullReloaded {
                    summary, notices, ..
                } => {
                    write_notices(&notices, stderr)?;
                    writeln!(stdout, "{summary}")?;
                    stdout.flush()?;
                    Ok(DispatchOutcome::Continue)
                }
                ReloadOutcome::HotSwapped { summary, .. } => {
                    writeln!(stdout, "{summary}")?;
                    stdout.flush()?;
                    Ok(DispatchOutcome::Continue)
                }
                ReloadOutcome::Unchanged => {
                    writeln!(stdout, "no changes to reload")?;
                    stdout.flush()?;
                    Ok(DispatchOutcome::Continue)
                }
                ReloadOutcome::NeedsConfirmation { report, .. } => {
                    writeln!(stderr, "{report}")?;
                    stderr.flush()?;
                    Ok(record_error(state))
                }
                ReloadOutcome::Error { message, .. } => {
                    writeln!(stderr, "{message}")?;
                    stderr.flush()?;
                    Ok(record_error(state))
                }
            }
        }
        ReloadOutcome::Error {
            message,
            already_reported,
            ..
        } => {
            if already_reported {
                writeln!(stderr, "reload failed (same errors as previous check)")?;
            } else {
                writeln!(stderr, "{message}")?;
            }
            stderr.flush()?;
            Ok(record_error(state))
        }
    }
}

fn prompt_full_reload_confirmation<WOut: Write>(
    confirm_reader: Option<&mut dyn BufRead>,
    state: &DispatchState,
    stdout: &mut WOut,
) -> io::Result<bool> {
    if confirm_reader.is_none() && !state.is_interactive() {
        return Ok(false);
    }
    write!(
        stdout,
        "Perform full reload and replay session declarations? [y/N] "
    )?;
    stdout.flush()?;
    let mut reply = String::new();
    let read = if let Some(reader) = confirm_reader {
        reader.read_line(&mut reply)?
    } else {
        io::stdin().lock().read_line(&mut reply)?
    };
    Ok(read > 0 && matches!(reply.trim().to_ascii_lowercase().as_str(), "y" | "yes"))
}
