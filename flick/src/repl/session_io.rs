//! Session persistence and editing commands (`:save`, `:stash`, `:load`,
//! `:edit`, `:image`) plus shared `:help` output (`#1022`).

mod handlers;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::{env, fs, mem, process};

#[cfg(test)]
use super::transcript::parse_transcript;
use super::transcript::{STASH_HEADER, is_directive};
pub(super) use handlers::dispatch_session_io_command;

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

/// Splits command arguments supporting `'...'` and `"..."` quoting while
/// preserving backslashes verbatim (for Windows paths).
fn split_quoted_args(spec: &str) -> Result<Vec<String>, String> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut in_token = false;
    let mut quote: Option<char> = None;
    for ch in spec.chars() {
        match (quote, ch) {
            (Some(q), c) if c == q => quote = None,
            (None, '\'' | '"') => {
                quote = Some(ch);
                in_token = true;
            }
            (None, c) if c.is_whitespace() => {
                if in_token {
                    parts.push(mem::take(&mut cur));
                    in_token = false;
                }
            }
            (_, c) => {
                cur.push(c);
                in_token = true;
            }
        }
    }
    if let Some(q) = quote {
        return Err(format!("unterminated `{q}` quote in arguments"));
    }
    if in_token {
        parts.push(cur);
    }
    Ok(parts)
}

/// Parses a single path argument for `:stash <path>` / `:load <path>`,
/// unquoting `"..."` or `'...'` paths while preserving unquoted paths with
/// spaces and Windows backslashes.
pub(crate) fn parse_path_arg(rest: &str, usage: &str) -> Result<PathBuf, String> {
    let trimmed = rest.trim();
    if trimmed.is_empty() {
        return Err(usage.to_owned());
    }
    if trimmed.starts_with('"') || trimmed.starts_with('\'') {
        let parts = split_quoted_args(trimmed)?;
        if parts.len() != 1 || parts[0].is_empty() {
            return Err(usage.to_owned());
        }
        Ok(PathBuf::from(&parts[0]))
    } else {
        Ok(PathBuf::from(trimmed))
    }
}

/// Parses `:save <path.fl> [Module.Name]`.
pub fn parse_save_args(rest: &str) -> Result<(PathBuf, String), String> {
    let parts = split_quoted_args(rest)?;
    let mut iter = parts.into_iter();
    let Some(path_str) = iter.next().filter(|s| !s.is_empty()) else {
        return Err("usage: :save <path.fl> [Module.Name]".to_owned());
    };
    let path = PathBuf::from(path_str);
    let module_name = match iter.next() {
        Some(explicit) => {
            if iter.next().is_some() {
                return Err("usage: :save <path.fl> [Module.Name]".to_owned());
            }
            explicit
        }
        None => derive_module_name(&path),
    };
    Ok((path, module_name))
}

/// Parses `:image save <path.fvm>` or `:image load <path.fvm>`.
pub fn parse_image_args(rest: &str) -> Result<ImageCommand, String> {
    let parts = split_quoted_args(rest)?;
    let mut iter = parts.into_iter();
    let Some(sub) = iter.next() else {
        return Err("usage: :image save <path.fvm> | :image load <path.fvm>".to_owned());
    };
    let Some(path) = iter.next().filter(|s| !s.is_empty()) else {
        return Err(format!("usage: :image {sub} <path.fvm>"));
    };
    if iter.next().is_some() {
        return Err("usage: :image save <path.fvm> | :image load <path.fvm>".to_owned());
    }
    match sub.as_str() {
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
/// phrase and command verbatim and clearly commenting failed entries, after
/// the `header` lines that pin its code and sandbox.
#[must_use]
pub(crate) fn format_stash(header: &[String], entries: &[TranscriptEntry]) -> String {
    let mut out = format!("{STASH_HEADER}\n");
    for line in header {
        let _ = writeln!(out, "{line}");
    }
    let mut phrase_num = 0usize;
    for entry in entries {
        out.push('\n');
        let body = entry.input.trim_end_matches(['\r', '\n']);
        let lines: Vec<&str> = if body.is_empty() {
            Vec::new()
        } else {
            body.split('\n')
                .map(|l| l.strip_suffix('\r').unwrap_or(l))
                .collect()
        };
        let (prefix, counted) = if entry.succeeded {
            if entry.is_command {
                out.push_str("-- command:");
            } else {
                phrase_num += 1;
                let _ = write!(out, "-- phrase {phrase_num}");
            }
            ("", lines.len() > 1)
        } else {
            out.push_str("-- failed:");
            ("-- ", false)
        };
        // A counted section is read as text, so lines that look like sections stay text.
        if counted
            || lines
                .iter()
                .any(|line| is_directive(&format!("{prefix}{line}")))
        {
            let _ = write!(out, " (lines: {})", lines.len());
        }
        out.push('\n');
        for line in lines {
            let _ = writeln!(out, "{prefix}{line}");
        }
    }
    out
}

/// Parses a `:stash` transcript into state-restoring phrases and commands for
/// `:load`, skipping failed entries and non-state commands. Returns `None`
/// when `text` is not a stash transcript or fails to parse.
#[cfg(test)]
#[must_use]
pub(crate) fn parse_stash(text: &str) -> Option<Vec<String>> {
    let transcript = parse_transcript(text)?.ok()?;
    Some(
        transcript
            .inputs()
            .filter(|entry| !entry.starts_with(':') || is_replayable_command(entry))
            .map(str::to_owned)
            .collect(),
    )
}

/// Returns `true` when a `:` REPL command mutates session state and should be
/// replayed when `:load`ing a stashed transcript.
#[must_use]
pub(crate) fn is_replayable_command(input: &str) -> bool {
    let mut parts = input.split_whitespace();
    let Some(cmd) = parts.next() else {
        return false;
    };
    let has_arg = parts.next().is_some();
    match cmd {
        ":handle" | ":provide" | ":redef" | ":migrate" | ":reload" | ":reload!" | ":restart" => {
            true
        }
        ":set" | ":backend" | ":module" => has_arg,
        _ => false,
    }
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
