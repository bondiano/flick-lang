//! Session persistence and editing commands (`:save`, `:stash`, `:load`,
//! `:edit`, `:image`) plus shared `:help` output (`#1022`).

use std::fmt::Write as _;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::{env, fs, mem, process};

use flick_core::repl::split_fl_declarations;

use super::dispatch::{dispatch_input, finish_response};
use super::engine::{EngineResponse, ReplEngine};
use super::{DispatchOutcome, DispatchState, InterruptHandle};

const STASH_HEADER: &str = "-- flick-repl-stash v1";
static EDIT_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

/// One raw submitted phrase or command captured for `:stash <path>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct TranscriptEntry {
    pub input: String,
    pub succeeded: bool,
    pub is_command: bool,
}

/// Parsed `:image` subcommand.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImageCommand {
    Save(PathBuf),
    Load(PathBuf),
}

/// Parses `:save <path.fl> [Module.Name]`.
pub fn parse_save_args(rest: &str) -> Result<(PathBuf, String), String> {
    let mut parts = rest.split_whitespace();
    let Some(path_str) = parts.next() else {
        return Err("usage: :save <path.fl> [Module.Name]".to_owned());
    };
    let path = PathBuf::from(path_str);
    let module_name = match parts.next() {
        Some(explicit) => {
            if parts.next().is_some() {
                return Err("usage: :save <path.fl> [Module.Name]".to_owned());
            }
            explicit.to_owned()
        }
        None => derive_module_name(&path),
    };
    Ok((path, module_name))
}

/// Parses `:image save <path.fvm>` or `:image load <path.fvm>`.
pub fn parse_image_args(rest: &str) -> Result<ImageCommand, String> {
    let mut parts = rest.split_whitespace();
    let Some(sub) = parts.next() else {
        return Err("usage: :image save <path.fvm> | :image load <path.fvm>".to_owned());
    };
    let Some(path) = parts.next() else {
        return Err(format!("usage: :image {sub} <path.fvm>"));
    };
    if parts.next().is_some() {
        return Err("usage: :image save <path.fvm> | :image load <path.fvm>".to_owned());
    }
    match sub {
        "save" => Ok(ImageCommand::Save(PathBuf::from(path))),
        "load" => Ok(ImageCommand::Load(PathBuf::from(path))),
        other => Err(format!(
            "unknown `:image` subcommand `{other}` (expected `save` or `load`)"
        )),
    }
}

/// Derives a valid `UpperCamel` Flick module name from a file path stem.
#[must_use]
pub fn derive_module_name(path: &Path) -> String {
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("SavedSession");
    let mut out = String::new();
    for part in stem.split(|c: char| !c.is_ascii_alphanumeric()) {
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            for ch in chars {
                if ch.is_ascii_alphanumeric() {
                    out.push(ch);
                }
            }
        }
    }
    if out.is_empty() || !out.starts_with(|c: char| c.is_ascii_uppercase()) {
        "SavedSession".to_owned()
    } else {
        out
    }
}

/// Formats a raw session transcript for `:stash <path>`, preserving every
/// phrase and command verbatim and clearly commenting failed entries.
#[must_use]
pub(crate) fn format_stash(entries: &[TranscriptEntry]) -> String {
    let mut out = format!("{STASH_HEADER}\n");
    let mut phrase_num = 0usize;
    for entry in entries {
        out.push('\n');
        if !entry.succeeded {
            out.push_str("-- failed:\n");
            for line in entry.input.lines() {
                let _ = writeln!(out, "-- {line}");
            }
        } else if entry.is_command {
            out.push_str("-- command:\n");
            let _ = writeln!(out, "{}", entry.input.trim_end());
        } else {
            phrase_num += 1;
            let _ = writeln!(out, "-- phrase {phrase_num}");
            let _ = writeln!(out, "{}", entry.input.trim_end());
        }
    }
    out
}

/// Parses a `:stash` transcript into replayable phrases and commands, skipping
/// failed entries and non-replayable meta-commands (`:stash`, `:save`, `:load`,
/// `:edit`, `:quit`). Returns `None` when `text` is not a stash transcript.
#[must_use]
pub fn parse_stash(text: &str) -> Option<Vec<String>> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Section {
        None,
        Phrase,
        Command,
        Failed,
    }

    let first_non_empty = text.lines().find(|l| !l.trim().is_empty())?.trim();
    if first_non_empty != STASH_HEADER {
        return None;
    }

    let mut out = Vec::new();
    let mut section = Section::None;
    let mut buf = String::new();

    let flush = |sec: Section, buf: &mut String, out: &mut Vec<String>| {
        let trimmed = buf.trim();
        if !trimmed.is_empty()
            && matches!(sec, Section::Phrase | Section::Command)
            && !is_non_replayable_command(trimmed)
        {
            out.push(trimmed.to_owned());
        }
        buf.clear();
    };

    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed == STASH_HEADER {
            continue;
        }
        if trimmed.starts_with("-- phrase ") {
            flush(section, &mut buf, &mut out);
            section = Section::Phrase;
            continue;
        }
        if trimmed == "-- command:" {
            flush(section, &mut buf, &mut out);
            section = Section::Command;
            continue;
        }
        if trimmed == "-- failed:" {
            flush(section, &mut buf, &mut out);
            section = Section::Failed;
            continue;
        }
        if section == Section::Failed {
            continue;
        }
        if !buf.is_empty() {
            buf.push('\n');
        }
        buf.push_str(line);
    }
    flush(section, &mut buf, &mut out);
    Some(out)
}

fn is_non_replayable_command(input: &str) -> bool {
    let cmd = input.split_whitespace().next().unwrap_or("");
    matches!(
        cmd,
        ":stash" | ":save" | ":load" | ":edit" | ":quit" | ":q" | ":help" | ":h" | ":image"
    )
}

/// Opens `initial` in a temp `.fl` file using `$VISUAL` then `$EDITOR`
/// (defaulting to `vi`), returning `Ok(Some(edited))` only when the editor
/// exits cleanly and the file content changed and is non-empty.
pub fn edit_phrase_in_editor(initial: &str) -> Result<Option<String>, String> {
    let editor_spec = env::var("VISUAL")
        .ok()
        .filter(|v| !v.trim().is_empty())
        .or_else(|| env::var("EDITOR").ok().filter(|v| !v.trim().is_empty()))
        .unwrap_or_else(|| "vi".to_owned());
    let parts = split_editor_command(&editor_spec);
    let Some((program, args)) = parts.split_first() else {
        return Err("no editor configured in `$VISUAL` or `$EDITOR`".to_owned());
    };

    let seq = EDIT_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_path = env::temp_dir().join(format!("flick-repl-edit-{}-{seq}.fl", process::id()));
    fs::write(&tmp_path, initial).map_err(|err| {
        format!(
            "failed to write temp edit file `{}`: {err}",
            tmp_path.display()
        )
    })?;

    let status = Command::new(program).args(args).arg(&tmp_path).status();
    let read_res = fs::read_to_string(&tmp_path);
    let _ = fs::remove_file(&tmp_path);

    let status = status.map_err(|err| format!("failed to launch editor `{editor_spec}`: {err}"))?;
    if !status.success() {
        return Err(format!("editor `{editor_spec}` exited with {status}"));
    }
    let edited = read_res.map_err(|err| format!("failed to read edited temp file: {err}"))?;
    if edited == initial || edited.trim().is_empty() {
        Ok(None)
    } else {
        Ok(Some(edited))
    }
}

fn split_editor_command(spec: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut quote: Option<char> = None;
    for ch in spec.chars() {
        match (quote, ch) {
            (Some(q), c) if c == q => quote = None,
            (None, '\'' | '"') => quote = Some(ch),
            (None, c) if c.is_whitespace() => {
                if !cur.is_empty() {
                    parts.push(mem::take(&mut cur));
                }
            }
            (_, c) => cur.push(c),
        }
    }
    if !cur.is_empty() {
        parts.push(cur);
    }
    parts
}

#[allow(clippy::too_many_arguments)]
pub(super) fn dispatch_session_io_command<E, WOut, WErr>(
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
        ":stash" => handle_stash(rest, state, stdout, stderr),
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
    rest: &str,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<DispatchOutcome>
where
    WOut: Write,
    WErr: Write,
{
    let path_str = rest.trim();
    if path_str.is_empty() {
        writeln!(stderr, "usage: :stash <path>")?;
        return Ok(record_err(state));
    }
    let path = PathBuf::from(path_str);
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
        && let Err(err) = fs::create_dir_all(parent)
    {
        writeln!(stderr, "failed to create `{}`: {err}", parent.display())?;
        return Ok(record_err(state));
    }
    let text = format_stash(&state.transcript);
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
    let path_str = rest.trim();
    if path_str.is_empty() {
        writeln!(stderr, "usage: :load <path>")?;
        return Ok(record_err(state));
    }
    let path = PathBuf::from(path_str);
    let content = match fs::read_to_string(&path) {
        Ok(text) => text,
        Err(err) => {
            writeln!(stderr, "failed to read `{}`: {err}", path.display())?;
            return Ok(record_err(state));
        }
    };
    if let Some(stashed) = parse_stash(&content) {
        let mut loaded = 0usize;
        for entry in &stashed {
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

    let response = engine.load_file(path_str);
    let unsupported = matches!(
        &response,
        EngineResponse::Error { message, .. } if message.contains("is not supported by this REPL engine")
    );
    if !unsupported {
        if let EngineResponse::Output {
            result: Some(ref msg),
            ..
        } = response
            && let Some(mod_name) = msg.strip_prefix("loaded ").map(str::trim)
            && !mod_name.is_empty()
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
