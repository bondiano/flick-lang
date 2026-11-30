//! Project-relative `.fl` file path completion for REPL `:load` commands.

use std::fs;
use std::path::Path;

use reedline::{Span, Suggestion};

/// Parses a `:load <path>` argument at `pos`, returning `(dir_prefix, file_prefix,
/// replace_start)` when the cursor is inside `:load`'s file argument.
pub(super) fn parse_load_arg(line: &str, pos: usize) -> Option<(&str, &str, usize)> {
    let clamped = pos.min(line.len());
    let lead = line.len() - line.trim_start().len();
    let after_lead = &line[lead..];
    let cmd_len = after_lead
        .find(char::is_whitespace)
        .unwrap_or(after_lead.len());
    let cmd_end = lead + cmd_len;
    let cmd = &line[lead..cmd_end];
    if cmd != ":load" || clamped <= cmd_end {
        return None;
    }
    let rest_raw = &line[cmd_end..];
    let gap = rest_raw.len() - rest_raw.trim_start().len();
    let arg_start = (cmd_end + gap).min(clamped);
    let typed = &line[arg_start..clamped];
    // Do not try to complete a second whitespace-separated argument.
    if typed.contains(char::is_whitespace) {
        return None;
    }
    let (dir_part, file_prefix, replace_start) = match typed.rfind(['/', '\\']) {
        Some(sep) => (&typed[..=sep], &typed[sep + 1..], arg_start + sep + 1),
        None => ("", typed, arg_start),
    };
    Some((dir_part, file_prefix, replace_start))
}

/// Completes subdirectories and `.fl` files under `base_dir` for `:load`.
pub(super) fn complete_load_paths(
    base_dir: &Path,
    line: &str,
    pos: usize,
) -> Option<Vec<Suggestion>> {
    let (dir_part, file_prefix, replace_start) = parse_load_arg(line, pos)?;
    let search_dir = if dir_part.is_empty() {
        base_dir.to_path_buf()
    } else {
        base_dir.join(dir_part)
    };
    let entries = fs::read_dir(&search_dir).ok()?;
    let show_hidden = file_prefix.starts_with('.');
    let span = Span::new(replace_start, pos.min(line.len()));

    let mut dirs = Vec::new();
    let mut files = Vec::new();
    for entry in entries.flatten() {
        let Ok(name) = entry.file_name().into_string() else {
            continue;
        };
        if !show_hidden && name.starts_with('.') {
            continue;
        }
        if !name.starts_with(file_prefix) {
            continue;
        }
        let is_dir = entry.file_type().is_ok_and(|ft| ft.is_dir());
        if is_dir {
            dirs.push(name);
        } else if Path::new(&name)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("fl"))
        {
            files.push(name);
        }
    }
    dirs.sort();
    files.sort();

    let mut out = Vec::with_capacity(dirs.len() + files.len());
    for dir in dirs {
        let value = format!("{dir}/");
        out.push(Suggestion {
            display_override: Some(format!("[dir] {value}")),
            value,
            description: Some("directory".to_owned()),
            span,
            append_whitespace: false,
            ..Suggestion::default()
        });
    }
    for file in files {
        out.push(Suggestion {
            display_override: Some(format!("[fl]  {file}")),
            value: file,
            description: Some("Flick source file".to_owned()),
            span,
            append_whitespace: false,
            ..Suggestion::default()
        });
    }
    Some(out)
}
