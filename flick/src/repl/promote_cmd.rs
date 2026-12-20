//! `:promote <name> <module>` and `:promote apply`: the session works out and
//! checks the promotion; only apply writes, atomically, the text it checked.

use std::io::{self, Write};

use flick_core::repl::{PromoteCommand, Promoted};

use super::dispatch::{record_error, write_error_message};
use super::engine::ReplEngine;
use super::{DispatchOutcome, DispatchState};
use crate::saved;

pub(super) fn dispatch_promote<E, WOut, WErr>(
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
    let command = match rest.split_whitespace().collect::<Vec<_>>()[..] {
        ["apply"] => PromoteCommand::Apply,
        [name, module] => PromoteCommand::Preview {
            name: name.to_owned(),
            module: module.to_owned(),
        },
        _ => {
            let usage = "usage: :promote <name> <module>, then :promote apply";
            write_error_message(state, stderr, usage)?;
            return Ok(record_error(state));
        }
    };
    let message = match engine.promote(command) {
        Ok(Promoted::Preview(report)) => {
            write!(stdout, "{report}")?;
            return Ok(DispatchOutcome::Continue);
        }
        Ok(Promoted::Write { path, text, report }) => match saved::write(&path, text.as_bytes()) {
            Ok(()) => {
                write!(stdout, "{report}")?;
                return Ok(DispatchOutcome::Continue);
            }
            Err(err) => format!("failed to write {}: {err}", path.display()),
        },
        Err(message) => message,
    };
    write_error_message(state, stderr, &message)?;
    Ok(record_error(state))
}
