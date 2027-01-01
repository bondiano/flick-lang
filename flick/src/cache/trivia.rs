//! Trivia-invariant build cache key (`#2550`): allows comment-only edits to
//! reuse linked executable artifacts when no plugin or syntax error depends on
//! raw source bytes, preserving exact `(line, col)` positions whenever debug
//! info or line tables are emitted so DWARF output remains byte-for-byte
//! identical to a clean build.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::{io, str};

use flick_core::project::{self, Project};
use flick_core::source::FileId;
use flick_core::syntax::kind::SyntaxKind;
use flick_core::syntax::lexer::lex;

use crate::backends::options::ResolvedOptions;

use super::{Signed, key_from};

/// Hashes `source` ignoring comments and horizontal whitespace.
///
/// When `preserve_lines` is `true` (debug info / line tables enabled), every
/// non-trivia token hashes its `(kind, text, line, col)` so trailing and
/// end-of-line comments stay cache-invariant while any edit that shifts a code
/// token's line or column misses cleanly. When `preserve_lines` is `false`,
/// hashes `(kind, text, col, line_changed)` so comments anywhere in the file
/// reuse executable artifacts while preserving layout-sensitive indentation.
pub(crate) fn trivia_free_digest(bytes: &[u8], preserve_lines: bool) -> Option<Vec<u8>> {
    let text = str::from_utf8(bytes).ok()?;
    let (tokens, errors) = lex(text, FileId::default());
    if !errors.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(bytes.len() / 2 + 32);
    out.extend_from_slice(if preserve_lines {
        b"trivia-v1-lines\0"
    } else {
        b"trivia-v1-nolines\0"
    });
    let mut line: u32 = 1;
    let mut col: u32 = 1;
    let mut last_emitted_line: u32 = 0;
    for tok in tokens {
        let start = tok.start as usize;
        let end = tok.end as usize;
        let slice = &bytes[start..end];
        let tok_line = line;
        let tok_col = col;
        for &b in slice {
            if b == b'\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
        }
        if matches!(
            tok.kind,
            SyntaxKind::Whitespace
                | SyntaxKind::Newline
                | SyntaxKind::LineComment
                | SyntaxKind::DocComment
                | SyntaxKind::BlockComment
        ) {
            continue;
        }
        out.extend_from_slice(&(tok.kind as u16).to_le_bytes());
        if preserve_lines {
            out.extend_from_slice(&tok_line.to_le_bytes());
            out.extend_from_slice(&tok_col.to_le_bytes());
        } else {
            out.push(u8::from(tok_line != last_emitted_line));
            out.extend_from_slice(&tok_col.to_le_bytes());
        }
        let tok_len = u32::try_from(slice.len()).ok()?;
        out.extend_from_slice(&tok_len.to_le_bytes());
        out.extend_from_slice(slice);
        last_emitted_line = tok_line;
    }
    Some(out)
}

/// Computes a trivia-invariant build key for `.fl` inputs, returning `None` if
/// plugins are configured or any `.fl` file has a lexical error.
pub(crate) fn key_trivia_free(
    project: &Project,
    roots: &[PathBuf],
    settings: &str,
    target_override: Option<&str>,
    backend_options: &ResolvedOptions,
    preserve_lines: bool,
    read: impl Fn(&Path) -> io::Result<Vec<u8>> + Sync,
) -> Option<Signed> {
    if !project.config.plugins.is_empty() {
        return None;
    }
    let tagged_settings = format!("trivia-v1(lines={preserve_lines})\n{settings}");
    let lex_failed = AtomicBool::new(false);
    let key = key_from(
        project,
        roots,
        &tagged_settings,
        target_override,
        backend_options,
        |path| {
            let bytes = read(path)?;
            if path.extension().and_then(|e| e.to_str()) == Some("fl") {
                if let Some(digest) = trivia_free_digest(&bytes, preserve_lines) {
                    Ok(digest)
                } else {
                    lex_failed.store(true, Ordering::Relaxed);
                    Ok(bytes)
                }
            } else {
                Ok(bytes)
            }
        },
    );
    let _ = project::CONFIG_FILE;
    (!lex_failed.into_inner()).then_some(key)
}
