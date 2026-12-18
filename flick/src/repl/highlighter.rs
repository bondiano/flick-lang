//! Syntax highlighter for the interactive Flick REPL.
//!
//! Layers `flick_core::ide::Ide::semantic_tokens` (for resolved types,
//! constructors, functions, methods, namespaces, fields, and contextual
//! keywords) on top of lexical token coloring from `flick-syntax`. When parsing
//! fails on incomplete or malformed input, falls back cleanly to lexical token
//! coloring. REPL `:` commands are colored distinctly.

use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use anstyle::{AnsiColor, Color as AnColor, Effects, Style as AnStyle};
use flick_core::ide::Ide;
use flick_core::project::{self, Host};
use flick_core::source::{FileId, SourceMap};
use flick_core::syntax::cst::Token;
use flick_core::syntax::kind::SyntaxKind as K;
use flick_core::syntax::lexer::{RawToken, lex};
use flick_core::syntax::{parse_expr_at, parse_repl_phrase};
use reedline::{Color, Highlighter, StyledText};

use super::validator::starts_declaration;

/// Maximum buffer size (in bytes) for full semantic analysis while typing.
const MAX_SEMANTIC_HIGHLIGHT_BYTES: usize = 8 * 1024;

/// Commands whose trailing argument is a Flick expression.
const EXPR_COMMANDS: &[&str] = &[
    ":t", ":type", ":handle", ":provide", ":bg", ":redef", ":watch",
];

/// Commands whose trailing argument is a Flick type expression.
const TYPE_COMMANDS: &[&str] = &[":k", ":kind"];

/// Shared snapshot of the editor's current buffer and cursor offset so
/// [`super::editor::FlickEditMode`] can compute auto-indentation on Enter.
pub type EditorSnapshot = Arc<Mutex<(String, usize)>>;

/// Semantic/lexical highlight category mapped to distinct terminal styles.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HighlightRole {
    Keyword,
    Constructor,
    Type,
    String,
    Comment,
    Number,
    Function,
    Operator,
    Command,
    Namespace,
    Property,
    Parameter,
    Plain,
}

impl HighlightRole {
    /// Returns the canonical [`anstyle::Style`] for this role.
    pub fn anstyle(self) -> AnStyle {
        match self {
            Self::Keyword => AnStyle::new()
                .fg_color(Some(AnsiColor::Magenta.into()))
                .bold(),
            Self::Constructor => AnStyle::new()
                .fg_color(Some(AnsiColor::Yellow.into()))
                .bold(),
            Self::Type => AnStyle::new().fg_color(Some(AnsiColor::Cyan.into())),
            Self::String => AnStyle::new().fg_color(Some(AnsiColor::Green.into())),
            Self::Comment => AnStyle::new()
                .fg_color(Some(AnsiColor::BrightBlack.into()))
                .italic(),
            Self::Number => AnStyle::new().fg_color(Some(AnsiColor::BrightYellow.into())),
            Self::Function => AnStyle::new().fg_color(Some(AnsiColor::Blue.into())),
            Self::Operator => AnStyle::new().fg_color(Some(AnsiColor::BrightMagenta.into())),
            Self::Command => AnStyle::new()
                .fg_color(Some(AnsiColor::BrightCyan.into()))
                .bold(),
            Self::Namespace => AnStyle::new()
                .fg_color(Some(AnsiColor::Cyan.into()))
                .dimmed(),
            Self::Property => AnStyle::new().fg_color(Some(AnsiColor::BrightBlue.into())),
            Self::Parameter => AnStyle::new()
                .fg_color(Some(AnsiColor::White.into()))
                .italic(),
            Self::Plain => AnStyle::new(),
        }
    }

    fn push_to_styled_text(self, out: &mut StyledText, text: &str) {
        if text.is_empty() {
            return;
        }
        let an = self.anstyle();
        let fg = match an.get_fg_color() {
            Some(AnColor::Ansi(AnsiColor::Magenta)) => Some(Color::Magenta),
            Some(AnColor::Ansi(AnsiColor::Yellow)) => Some(Color::Yellow),
            Some(AnColor::Ansi(AnsiColor::Cyan)) => Some(Color::Cyan),
            Some(AnColor::Ansi(AnsiColor::Green)) => Some(Color::Green),
            Some(AnColor::Ansi(AnsiColor::BrightBlack)) => Some(Color::DarkGray),
            Some(AnColor::Ansi(AnsiColor::BrightYellow)) => Some(Color::LightYellow),
            Some(AnColor::Ansi(AnsiColor::Blue)) => Some(Color::Blue),
            Some(AnColor::Ansi(AnsiColor::BrightMagenta)) => Some(Color::LightMagenta),
            Some(AnColor::Ansi(AnsiColor::BrightCyan)) => Some(Color::LightCyan),
            Some(AnColor::Ansi(AnsiColor::BrightBlue)) => Some(Color::LightBlue),
            Some(AnColor::Ansi(AnsiColor::White)) => Some(Color::White),
            _ => None,
        };
        let effects = an.get_effects();
        let style = match fg {
            Some(color) if effects.contains(Effects::BOLD) => color.bold(),
            Some(color) if effects.contains(Effects::ITALIC) => color.italic(),
            Some(color) if effects.contains(Effects::DIMMED) => color.dimmed(),
            Some(color) => color.normal(),
            #[expect(
                clippy::default_trait_access,
                reason = "reedline does not re-export nu_ansi_term::Style"
            )]
            None => Default::default(),
        };
        out.push((style, text.to_owned()));
    }
}

/// One contiguous styled byte range `(start, end, role)` inside a buffer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HighlightSpan {
    pub start: usize,
    pub end: usize,
    pub role: HighlightRole,
}

/// Reedline [`Highlighter`] for Flick REPL buffers.
pub struct FlickHighlighter {
    color: bool,
    snapshot: EditorSnapshot,
    cache: Mutex<Option<(String, Vec<HighlightSpan>)>>,
}

impl FlickHighlighter {
    /// Creates a highlighter with ANSI styling toggled by `color` and sharing `snapshot`.
    pub fn new(color: bool, snapshot: EditorSnapshot) -> Self {
        Self {
            color,
            snapshot,
            cache: Mutex::new(None),
        }
    }

    /// Computes non-overlapping, sorted highlight spans covering `0..line.len()`.
    pub fn highlight_spans(&self, line: &str) -> Vec<HighlightSpan> {
        if line.is_empty() {
            return Vec::new();
        }
        if let Ok(guard) = self.cache.lock()
            && let Some((cached_line, cached_spans)) = guard.as_ref()
            && cached_line == line
        {
            return cached_spans.clone();
        }
        let spans = compute_spans(line);
        if let Ok(mut guard) = self.cache.lock() {
            *guard = Some((line.to_owned(), spans.clone()));
        }
        spans
    }
}

impl Highlighter for FlickHighlighter {
    fn highlight(&self, line: &str, cursor: usize) -> StyledText {
        if let Ok(mut snap) = self.snapshot.lock() {
            snap.0.clear();
            snap.0.push_str(line);
            snap.1 = cursor;
        }
        let mut out = StyledText::new();
        if line.is_empty() {
            return out;
        }
        if !self.color {
            HighlightRole::Plain.push_to_styled_text(&mut out, line);
            return out;
        }
        for span in self.highlight_spans(line) {
            if let Some(slice) = line.get(span.start..span.end) {
                span.role.push_to_styled_text(&mut out, slice);
            }
        }
        out
    }
}

fn compute_spans(line: &str) -> Vec<HighlightSpan> {
    let lead = line.len() - line.trim_start().len();
    if line[lead..].starts_with(':') {
        return highlight_command_line(line, lead);
    }
    highlight_flick_phrase(line)
}

fn highlight_command_line(line: &str, lead: usize) -> Vec<HighlightSpan> {
    let mut spans = Vec::new();
    if lead > 0 {
        spans.push(HighlightSpan {
            start: 0,
            end: lead,
            role: HighlightRole::Plain,
        });
    }
    let after_lead = &line[lead..];
    let cmd_len = after_lead
        .find(char::is_whitespace)
        .unwrap_or(after_lead.len());
    let cmd_end = lead + cmd_len;
    let cmd = &line[lead..cmd_end];
    spans.push(HighlightSpan {
        start: lead,
        end: cmd_end,
        role: HighlightRole::Command,
    });
    if cmd_end >= line.len() {
        return spans;
    }
    let rest_raw = &line[cmd_end..];
    let gap = rest_raw.len() - rest_raw.trim_start().len();
    if gap > 0 {
        spans.push(HighlightSpan {
            start: cmd_end,
            end: cmd_end + gap,
            role: HighlightRole::Plain,
        });
    }
    let arg_start = cmd_end + gap;
    let arg = &line[arg_start..];
    if arg.is_empty() {
        return spans;
    }
    if cmd == ":compare" {
        let expr = super::compare::parse::expr_after_flags(arg);
        let flag_len = arg.len().saturating_sub(expr.len());
        if flag_len > 0 {
            spans.push(HighlightSpan {
                start: arg_start,
                end: arg_start + flag_len,
                role: HighlightRole::Plain,
            });
        }
        if !expr.is_empty() {
            let expr_start = arg_start + flag_len;
            for sub in highlight_flick_phrase(expr) {
                spans.push(HighlightSpan {
                    start: expr_start + sub.start,
                    end: expr_start + sub.end,
                    role: sub.role,
                });
            }
        }
    } else if EXPR_COMMANDS.contains(&cmd) {
        for sub in highlight_flick_phrase(arg) {
            spans.push(HighlightSpan {
                start: arg_start + sub.start,
                end: arg_start + sub.end,
                role: sub.role,
            });
        }
    } else if TYPE_COMMANDS.contains(&cmd) {
        for sub in highlight_flick_type(arg) {
            spans.push(HighlightSpan {
                start: arg_start + sub.start,
                end: arg_start + sub.end,
                role: sub.role,
            });
        }
    } else {
        spans.push(HighlightSpan {
            start: arg_start,
            end: line.len(),
            role: HighlightRole::Plain,
        });
    }
    spans
}

fn highlight_flick_type(input: &str) -> Vec<HighlightSpan> {
    let file = FileId::new(0);
    let (raw, _) = lex(input, file);
    let mut roles = lexical_roles(&raw, input.len());
    // Inside a `:k <type>` type expression, uppercase identifiers name types.
    for tok in &raw {
        if tok.kind == K::Con {
            let start = (tok.start as usize).min(input.len());
            let end = (tok.end as usize).min(input.len());
            if start < end {
                roles[start..end].fill(HighlightRole::Type);
            }
        }
    }
    if input.len() <= MAX_SEMANTIC_HIGHLIGHT_BYTES {
        let prefix = "module ReplHighlight exposing (..)\ntype __ReplKind = __ReplWrap (";
        let synth = format!("{prefix}{input})\n");
        let semantic = semantic_tokens_for(&synth);
        let prefix_len = prefix.len();
        let end_limit = prefix_len + input.len();
        let mapped = semantic.into_iter().filter_map(|(s, e, kind)| {
            let (s, e) = (s as usize, e as usize);
            if s >= prefix_len && e <= end_limit {
                Some((s - prefix_len, e - prefix_len, semantic_role(kind)))
            } else {
                None
            }
        });
        apply_semantic_overlay(&mut roles, mapped);
    }
    coalesce_roles(&roles, input.len())
}

fn highlight_flick_phrase(input: &str) -> Vec<HighlightSpan> {
    let file = FileId::new(0);
    let (raw, lex_diags) = lex(input, file);
    let mut roles = lexical_roles(&raw, input.len());

    if lex_diags.is_empty() && input.len() <= MAX_SEMANTIC_HIGHLIGHT_BYTES {
        let significant: Vec<RawToken> = raw
            .iter()
            .copied()
            .filter(|t| !t.kind.is_trivia())
            .collect();
        if !significant.is_empty() {
            let overlays = semantic_overlay_for_phrase(input, &raw, &significant, file);
            apply_semantic_overlay(&mut roles, overlays);
        }
    }

    coalesce_roles(&roles, input.len())
}

fn semantic_overlay_for_phrase(
    input: &str,
    raw: &[RawToken],
    significant: &[RawToken],
    file: FileId,
) -> Vec<(usize, usize, HighlightRole)> {
    if starts_declaration(input, significant) {
        let parsed = parse_repl_phrase(input, file);
        if !parsed.diagnostics.is_empty() {
            return Vec::new();
        }
        let normalized = normalize_let_bang(input);
        let prefix = "module ReplHighlight exposing (..)\n";
        let synth = format!("{prefix}{normalized}\n");
        let prefix_len = prefix.len();
        let end_limit = prefix_len + input.len();
        return semantic_tokens_for(&synth)
            .into_iter()
            .filter_map(|(s, e, kind)| {
                let (s, e) = (s as usize, e as usize);
                if s >= prefix_len && e <= end_limit {
                    Some((s - prefix_len, e - prefix_len, semantic_role(kind)))
                } else {
                    None
                }
            })
            .collect();
    }

    let cst_tokens: Vec<Token> = raw
        .iter()
        .map(|t| Token {
            kind: t.kind,
            start: t.start,
            end: t.end,
        })
        .collect();
    let Some(fragment) = parse_expr_at(input, file, &cst_tokens, &[]) else {
        return Vec::new();
    };
    if !fragment.diagnostics.is_empty() {
        return Vec::new();
    }

    let (synth, line_map) = wrap_expression(input);
    semantic_tokens_for(&synth)
        .into_iter()
        .filter_map(|(s, e, kind)| {
            let (s, e) = (s as usize, e as usize);
            let (orig_s, orig_e) = map_range_back(&line_map, s, e)?;
            Some((orig_s, orig_e, semantic_role(kind)))
        })
        .collect()
}

/// Replaces top-level `let!` with `let ` (identical byte length) so standard module
/// analysis can resolve types, constructors, and functions inside the RHS.
fn normalize_let_bang(input: &str) -> String {
    let lead = input.len() - input.trim_start().len();
    if input[lead..].starts_with("let!") {
        let mut out = String::with_capacity(input.len());
        out.push_str(&input[..lead]);
        out.push_str("let ");
        out.push_str(&input[lead + 4..]);
        out
    } else {
        input.to_owned()
    }
}

struct LineMapEntry {
    synth_start: usize,
    orig_start: usize,
    len: usize,
}

fn wrap_expression(input: &str) -> (String, Vec<LineMapEntry>) {
    let mut synth = String::from("module ReplHighlight exposing (..)\nlet __repl_hl =\n");
    let mut entries = Vec::new();
    let mut orig_offset = 0;
    for part in input.split_inclusive('\n') {
        let body = part.trim_end_matches(['\n', '\r']);
        synth.push_str("  ");
        let synth_start = synth.len();
        synth.push_str(body);
        synth.push('\n');
        entries.push(LineMapEntry {
            synth_start,
            orig_start: orig_offset,
            len: body.len(),
        });
        orig_offset += part.len();
    }
    (synth, entries)
}

fn map_range_back(entries: &[LineMapEntry], start: usize, end: usize) -> Option<(usize, usize)> {
    for entry in entries {
        let synth_end = entry.synth_start + entry.len;
        if start >= entry.synth_start && end <= synth_end {
            let rel_s = start - entry.synth_start;
            let rel_e = end - entry.synth_start;
            return Some((entry.orig_start + rel_s, entry.orig_start + rel_e));
        }
    }
    None
}

struct SingleFileHost<'a> {
    path: &'a Path,
    text: &'a str,
}

impl Host for SingleFileHost<'_> {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == self.path {
            Ok(self.text.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

fn semantic_tokens_for(module_source: &str) -> Vec<(u32, u32, u32)> {
    let path = PathBuf::from("/repl/ReplHighlight.fl");
    let host = SingleFileHost {
        path: path.as_path(),
        text: module_source,
    };
    let roots = [path.clone()];
    let mut sources = SourceMap::default();
    let analysis = project::analyze(&host, &mut sources, None, &roots);
    let Some(analyzed) = analysis.module("ReplHighlight") else {
        return Vec::new();
    };
    let ide = Ide {
        analysis: &analysis,
        sources: &sources,
    };
    ide.semantic_tokens(analyzed.file)
}

fn semantic_role(token_type_idx: u32) -> HighlightRole {
    // Indices match `flick_core::ide::TOKEN_TYPES`.
    match token_type_idx {
        0 => HighlightRole::Namespace,
        1 => HighlightRole::Type,
        2 => HighlightRole::Constructor,
        3 | 5 | 8 => HighlightRole::Function,
        6 => HighlightRole::Parameter,
        7 => HighlightRole::Keyword,
        9 => HighlightRole::Property,
        10 => HighlightRole::Operator,
        _ => HighlightRole::Plain,
    }
}

fn lexical_roles(raw: &[RawToken], len: usize) -> Vec<HighlightRole> {
    let mut roles = vec![HighlightRole::Plain; len];
    for tok in raw {
        let role = lexical_role(tok.kind);
        let start = (tok.start as usize).min(len);
        let end = (tok.end as usize).min(len);
        if start < end {
            roles[start..end].fill(role);
        }
    }
    roles
}

fn lexical_role(kind: K) -> HighlightRole {
    if kind.is_keyword() {
        return HighlightRole::Keyword;
    }
    match kind {
        K::LineComment | K::DocComment | K::BlockComment => HighlightRole::Comment,
        K::String | K::StringStart | K::StringMid | K::StringEnd => HighlightRole::String,
        K::Number | K::BigInt => HighlightRole::Number,
        K::Con => HighlightRole::Constructor,
        K::Label => HighlightRole::Property,
        K::Eq
        | K::Arrow
        | K::FatArrow
        | K::LArrow
        | K::Pipe
        | K::PipeGt
        | K::LtPipe
        | K::GtGt
        | K::LtLt
        | K::OrOr
        | K::AndAnd
        | K::EqEq
        | K::NotEq
        | K::Bang
        | K::Lt
        | K::Le
        | K::Gt
        | K::Ge
        | K::PlusPlus
        | K::Plus
        | K::Minus
        | K::Star
        | K::Slash
        | K::Percent
        | K::StarStar
        | K::Caret
        | K::Question
        | K::Colon
        | K::DotDot
        | K::DotDotLt
        | K::DotDotDot
        | K::Tilde => HighlightRole::Operator,
        _ => HighlightRole::Plain,
    }
}

fn apply_semantic_overlay(
    roles: &mut [HighlightRole],
    overlays: impl IntoIterator<Item = (usize, usize, HighlightRole)>,
) {
    let len = roles.len();
    for (start, end, role) in overlays {
        let start = start.min(len);
        let end = end.min(len);
        if start >= end {
            continue;
        }
        // Preserve lexical strings, comments, and numbers against recovery spans.
        let protected = roles[start..end].iter().any(|r| {
            matches!(
                r,
                HighlightRole::String | HighlightRole::Comment | HighlightRole::Number
            )
        });
        if !protected {
            roles[start..end].fill(role);
        }
    }
}

fn coalesce_roles(roles: &[HighlightRole], len: usize) -> Vec<HighlightSpan> {
    if len == 0 {
        return Vec::new();
    }
    let mut spans = Vec::new();
    let mut start = 0;
    let mut current = roles[0];
    for (idx, &role) in roles.iter().enumerate().skip(1) {
        if role != current {
            spans.push(HighlightSpan {
                start,
                end: idx,
                role: current,
            });
            start = idx;
            current = role;
        }
    }
    spans.push(HighlightSpan {
        start,
        end: len,
        role: current,
    });
    spans
}

#[cfg(test)]
mod tests;
