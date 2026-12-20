//! Command handlers for `:save`, `:stash`, `:load`, `:edit`, and `:image`.

use std::fs;
use std::io::{self, BufRead, Write};
use std::sync::Arc;

use flick_core::project::is_module_name;
use flick_core::repl::split_fl_declarations;

use super::super::dispatch::{dispatch_input, finish_response};
use super::super::engine::{EngineResponse, ReplEngine};
use super::super::transcript::{Pins, parse_transcript};
use super::super::{DispatchOutcome, DispatchState, InterruptHandle};
use super::{
    ImageCommand, edit_phrase_in_editor, format_stash, is_replayable_command, parse_image_args,
    parse_path_arg, parse_save_args,
};

fn extract_loaded_module_name(msg: &str) -> Option<&str> {
    let candidate = msg.strip_prefix("loaded ")?.split_whitespace().next()?;
    is_module_name(candidate).then_some(candidate)
}

#[allow(clippy::too_many_arguments)]
pub(in super::super) fn dispatch_session_io_command<E, WOut, WErr>(
    engine: &mut E,
    cmd: &str,
    rest: &str,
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
    match cmd {
        ":save" => handle_save(engine, rest, state, stdout, stderr),
        ":stash" => handle_stash(&engine.pinned_header(), rest, state, stdout, stderr),
        ":load" => handle_load(
            engine,
            rest,
            confirm_reader,
            state,
            stdout,
            stderr,
            interrupt,
        ),
        ":edit" => handle_edit(
            engine,
            rest,
            confirm_reader,
            state,
            stdout,
            stderr,
            interrupt,
        ),
        ":image" => handle_image(engine, rest, state, stdout, stderr),
        _ => Ok(DispatchOutcome::Continue),
    }
}

fn handle_save<E, WOut, WErr>(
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
    let (path, module_name) = match parse_save_args(rest) {
        Ok(parsed) => parsed,
        Err(msg) => {
            writeln!(stderr, "{msg}")?;
            return Ok(record_err(state));
        }
    };
    let source = match engine.render_saved_module(&module_name) {
        Ok(src) => src,
        Err(msg) => {
            writeln!(stderr, "{msg}")?;
            return Ok(record_err(state));
        }
    };
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
        && let Err(err) = fs::create_dir_all(parent)
    {
        writeln!(stderr, "failed to create `{}`: {err}", parent.display())?;
        return Ok(record_err(state));
    }
    if let Err(err) = fs::write(&path, &source) {
        writeln!(stderr, "failed to write `{}`: {err}", path.display())?;
        return Ok(record_err(state));
    }
    writeln!(stdout, "saved module `{module_name}` to {}", path.display())?;
    stdout.flush()?;
    Ok(DispatchOutcome::Continue)
}

fn handle_stash<WOut, WErr>(
    header: &[String],
    rest: &str,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<DispatchOutcome>
where
    WOut: Write,
    WErr: Write,
{
    let path = match parse_path_arg(rest, "usage: :stash <path>") {
        Ok(path) => path,
        Err(msg) => {
            writeln!(stderr, "{msg}")?;
            return Ok(record_err(state));
        }
    };
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
        && let Err(err) = fs::create_dir_all(parent)
    {
        writeln!(stderr, "failed to create `{}`: {err}", parent.display())?;
        return Ok(record_err(state));
    }
    let text = format_stash(header, &state.transcript);
    if let Err(err) = fs::write(&path, &text) {
        writeln!(stderr, "failed to write `{}`: {err}", path.display())?;
        return Ok(record_err(state));
    }
    writeln!(
        stdout,
        "stashed {} entries to {}",
        state.transcript.len(),
        path.display()
    )?;
    stdout.flush()?;
    Ok(DispatchOutcome::Continue)
}

#[allow(clippy::too_many_arguments)]
fn handle_load<E, WOut, WErr>(
    engine: &mut E,
    rest: &str,
    mut confirm_reader: Option<&mut dyn BufRead>,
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
    let raw_path = match parse_path_arg(rest, "usage: :load <path>") {
        Ok(path) => path,
        Err(msg) => {
            writeln!(stderr, "{msg}")?;
            return Ok(record_err(state));
        }
    };
    let path = engine.resolve_load_path(&raw_path);
    let path_str = path.to_string_lossy().into_owned();
    let content = match fs::read_to_string(&path) {
        Ok(text) => text,
        Err(err) => {
            writeln!(stderr, "failed to read `{}`: {err}", path.display())?;
            return Ok(record_err(state));
        }
    };
    if let Some(parsed) = parse_transcript(&content) {
        let stashed = match parsed {
            Ok(transcript) if transcript.pins != Pins::default() || transcript.writes_files() => {
                let what = if transcript.pins == Pins::default() {
                    "sets up project files, which `:load` does not write"
                } else {
                    "pins code or a sandbox, which `:load` does not change"
                };
                let path = path.display();
                writeln!(
                    stderr,
                    "`{path}` {what}; run it with `flick repl --replay {path}`"
                )?;
                return Ok(record_err(state));
            }
            Ok(transcript) => transcript,
            Err(err) => {
                writeln!(stderr, "{}", err.describe(&path))?;
                return Ok(record_err(state));
            }
        };
        let mut loaded = 0usize;
        for entry in stashed
            .inputs()
            .filter(|entry| !entry.starts_with(':') || is_replayable_command(entry))
        {
            let reader = confirm_reader
                .as_mut()
                .map(|r| &mut **r as &mut dyn BufRead);
            match dispatch_input(engine, entry, reader, state, stdout, stderr, interrupt)? {
                DispatchOutcome::Quit => return Ok(DispatchOutcome::Quit),
                DispatchOutcome::Continue
                | DispatchOutcome::SwitchEditMode(_)
                | DispatchOutcome::EditInput(_) => loaded += 1,
            }
        }
        writeln!(stdout, "loaded {loaded} phrase(s) from {}", path.display())?;
        stdout.flush()?;
        return Ok(DispatchOutcome::Continue);
    }

    let response = engine.load_file(&path_str);
    let unsupported = matches!(
        &response,
        EngineResponse::Error { message, .. } if message.contains("is not supported by this REPL engine")
    );
    if !unsupported {
        if let EngineResponse::Output {
            result: Some(ref msg),
            ..
        } = response
            && let Some(mod_name) = extract_loaded_module_name(msg)
        {
            let _ = engine.eval(
                &format!("import {mod_name} exposing (..)"),
                Arc::clone(interrupt),
            );
        }
        return finish_response(engine, response, None, state, stdout, stderr);
    }

    let entries = match split_fl_declarations(&content) {
        Ok(decls) => decls,
        Err(err) => {
            writeln!(stderr, "{err}")?;
            return Ok(record_err(state));
        }
    };
    let mut loaded = 0usize;
    for entry in &entries {
        let reader = confirm_reader
            .as_mut()
            .map(|r| &mut **r as &mut dyn BufRead);
        match dispatch_input(engine, entry, reader, state, stdout, stderr, interrupt)? {
            DispatchOutcome::Quit => return Ok(DispatchOutcome::Quit),
            DispatchOutcome::Continue
            | DispatchOutcome::SwitchEditMode(_)
            | DispatchOutcome::EditInput(_) => loaded += 1,
        }
    }
    writeln!(stdout, "loaded {loaded} phrase(s) from {}", path.display())?;
    stdout.flush()?;
    Ok(DispatchOutcome::Continue)
}

#[allow(clippy::too_many_arguments)]
fn handle_edit<E, WOut, WErr>(
    engine: &mut E,
    rest: &str,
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
    let trimmed = rest.trim();
    let initial = if trimmed.is_empty() {
        engine.phrase_source(None).unwrap_or_default()
    } else if let Ok(id) = trimmed.parse::<usize>() {
        if id == 0 {
            writeln!(stderr, "usage: :edit [phrase-number | text]")?;
            return Ok(record_err(state));
        }
        let Some(src) = engine.phrase_source(Some(id)) else {
            writeln!(stderr, "no phrase {id} in session history")?;
            return Ok(record_err(state));
        };
        src
    } else {
        trimmed.to_owned()
    };

    let edited = match edit_phrase_in_editor(&initial) {
        Ok(Some(text)) => text,
        Ok(None) => return Ok(DispatchOutcome::Continue),
        Err(msg) => {
            writeln!(stderr, "{msg}")?;
            return Ok(record_err(state));
        }
    };
    dispatch_input(
        engine,
        &edited,
        confirm_reader,
        state,
        stdout,
        stderr,
        interrupt,
    )
}

fn handle_image<E, WOut, WErr>(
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
    let cmd = match parse_image_args(rest) {
        Ok(cmd) => cmd,
        Err(msg) => {
            writeln!(stderr, "{msg}")?;
            return Ok(record_err(state));
        }
    };
    let response = match cmd {
        ImageCommand::Save(path) => engine.save_image(&path),
        ImageCommand::Load(path) => engine.load_image(&path),
    };
    match response {
        EngineResponse::Output {
            stdout: captured,
            result,
        } => {
            state.output.write_stdout(&captured, stdout)?;
            if let Some(line) = result {
                writeln!(stdout, "{line}")?;
            }
            stdout.flush()?;
            Ok(DispatchOutcome::Continue)
        }
        EngineResponse::Error {
            stdout: captured,
            message,
        }
        | EngineResponse::TypedError {
            stdout: captured,
            message,
        } => {
            state.output.write_stdout(&captured, stdout)?;
            writeln!(stderr, "{message}")?;
            stderr.flush()?;
            Ok(record_err(state))
        }
        EngineResponse::UnhandledEffect {
            stdout: captured,
            hint,
            ..
        } => {
            state.output.write_stdout(&captured, stdout)?;
            writeln!(stderr, "{hint}")?;
            stderr.flush()?;
            Ok(record_err(state))
        }
        EngineResponse::Interrupted { stdout: captured } => {
            state.output.write_stdout(&captured, stdout)?;
            writeln!(stderr, "interrupted")?;
            stderr.flush()?;
            Ok(DispatchOutcome::Continue)
        }
    }
}

fn record_err(state: &mut DispatchState) -> DispatchOutcome {
    state.had_error = true;
    state.last_failed = true;
    if state.stop_on_error() {
        DispatchOutcome::Quit
    } else {
        DispatchOutcome::Continue
    }
}
