//! Non-evaluating REPL commands and their terminal presentation.

use std::io::{self, Write};
use std::sync::atomic::Ordering;

use crossterm::terminal::size;
use flick_core::repl::{DependencyQuery, SearchLimit};

#[cfg(feature = "vm")]
use super::bytecode;
use super::dispatch::finish_response;
use super::engine::{EngineResponse, ReplEngine};
use super::pager;
#[cfg(feature = "vm")]
use super::spinner::{WaitSpinner, with_spinner};
#[cfg(feature = "vm")]
use super::terminal;
use super::view::{CodeViewKind, parse_view_args};
use super::{DispatchOutcome, DispatchState, InterruptHandle, tui};

pub(super) fn inspect_command(
    engine: &mut impl ReplEngine,
    cmd: &str,
    rest: &str,
) -> EngineResponse {
    let usage = |args| EngineResponse::Error {
        stdout: String::new(),
        message: format!("usage: {args}"),
    };
    match cmd {
        ":t" | ":type" => {
            if rest.is_empty() {
                return usage(":t <expr>");
            }
            engine.type_of(rest)
        }
        ":k" | ":kind" => {
            if rest.is_empty() {
                return usage(":k <type>");
            }
            engine.kind_of(rest)
        }
        ":i" | ":info" => {
            if rest.is_empty() {
                return usage(":i <name>");
            }
            engine.info_of(rest)
        }
        ":deps" | ":dependents" | ":impact" => {
            let query = match cmd {
                ":deps" => DependencyQuery::Uses,
                ":dependents" => DependencyQuery::UsedBy,
                _ => DependencyQuery::Impact,
            };
            if rest.is_empty() {
                return usage(&format!("{cmd} <name>"));
            }
            engine.dependencies(query, rest)
        }
        ":browse" | ":b" => engine.browse(rest),
        ":ls" => engine.list_scope(rest),
        ":doc" => {
            if rest.is_empty() {
                return usage(":doc <name>");
            }
            engine.doc_of(rest)
        }
        ":search" => {
            let (query, limit) = parse_search_args(rest);
            if query.is_empty() {
                return usage(":search [--all] <type-or-name>");
            }
            engine.search(query, limit)
        }
        _ => {
            let Some(kind) = CodeViewKind::from_command(cmd) else {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("unknown inspection command `{cmd}`"),
                };
            };
            match parse_view_args(kind, rest) {
                Ok((expr, options)) => engine.code_view(kind, expr, options),
                Err(message) => EngineResponse::Error {
                    stdout: String::new(),
                    message,
                },
            }
        }
    }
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

fn overflows_screen(text: &str) -> bool {
    size().is_ok_and(|(_, height)| text.lines().count() > usize::from(height.saturating_sub(2)))
}

pub(super) fn open_inspector(
    engine: &mut impl ReplEngine,
    phrase: &str,
    state: &mut DispatchState,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
    interrupt: &InterruptHandle,
) -> io::Result<DispatchOutcome> {
    stdout.flush()?;
    interrupt.store(false, Ordering::Release);
    let result = tui::run(engine, phrase, state, interrupt);
    interrupt.store(false, Ordering::Release);
    match result {
        Ok(edit) => Ok(edit.map_or(DispatchOutcome::Continue, DispatchOutcome::EditInput)),
        Err(message) => finish_response(
            engine,
            EngineResponse::Error {
                stdout: String::new(),
                message,
            },
            None,
            state,
            stdout,
            stderr,
        ),
    }
}

#[cfg(feature = "vm")]
pub(super) fn browse_bytecode(
    engine: &mut impl ReplEngine,
    args: &str,
    spinner: WaitSpinner,
    state: &mut DispatchState,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
    interrupt: &InterruptHandle,
) -> io::Result<DispatchOutcome> {
    let result = parse_view_args(CodeViewKind::Bytecode, args).and_then(|(phrase, options)| {
        with_spinner(spinner, "compiling", || {
            engine.inspect_bytecode(phrase, options)
        })
    });
    let mut view = match result {
        Ok(view) => view,
        Err(message) => {
            return finish_response(
                engine,
                EngineResponse::Error {
                    stdout: String::new(),
                    message,
                },
                None,
                state,
                stdout,
                stderr,
            );
        }
    };

    stdout.flush()?;
    let edit = terminal::with_terminal(|screen| {
        bytecode::browse_on_screen(screen, engine, &mut view, state.color, interrupt)
    });
    let outcome = match edit {
        Ok(edit) => edit.map_or(DispatchOutcome::Continue, DispatchOutcome::EditInput),
        Err(error) => {
            writeln!(stderr, "could not open bytecode inspector: {error}")?;
            writeln!(stdout, "{}", view.raw_text(view.options.scope))?;
            stdout.flush()?;
            DispatchOutcome::Continue
        }
    };
    state.last_bytecode = Some(view);
    Ok(outcome)
}

pub(super) fn page_inspection(
    response: &EngineResponse,
    cmd: &str,
    state: &mut DispatchState,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
    interrupt: &InterruptHandle,
) -> io::Result<bool> {
    let EngineResponse::Output {
        stdout: captured,
        result: Some(text),
    } = response
    else {
        return Ok(false);
    };
    if !captured.is_empty() {
        return Ok(false);
    }
    let title = match cmd {
        ":ls" if overflows_screen(text) => "Names in scope",
        ":doc" if overflows_screen(text) => "Documentation",
        _ => return Ok(false),
    };
    display_page(title, text, stdout, stderr, state.color, interrupt)
}

pub(super) fn display_page(
    title: &str,
    text: &str,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
    color: bool,
    interrupt: &InterruptHandle,
) -> io::Result<bool> {
    stdout.flush()?;
    match pager::show(title, text, color, interrupt) {
        Ok(()) => Ok(true),
        Err(error) => {
            writeln!(stderr, "could not open REPL pager: {error}")?;
            Ok(false)
        }
    }
}
