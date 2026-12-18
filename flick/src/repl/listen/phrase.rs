//! Flick syntax and layout phrase extractor for REPL editor clients (`#1024`).
//!
//! Splits a `.fl` buffer into top-level declarations and bare expressions using
//! `flick-syntax`'s lossless lexer together with Flick's column-0 layout rules.
//! Groups leading `///` doc comments, `@attributes`, and `name : Type` signatures
//! with their following `let`/`foreign` declarations, and skips `module ... exposing`
//! file headers.

use flick_core::source::FileId;
use flick_core::syntax::kind::SyntaxKind as K;
use flick_core::syntax::lexer::lex;
use serde_json::Value;

use crate::lsp::protocol;

/// One top-level declaration or bare expression extracted from a `.fl` buffer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedPhrase {
    /// Exact source slice covering the phrase.
    pub text: String,
    /// Inclusive starting byte offset in the source buffer.
    pub start: u32,
    /// Exclusive ending byte offset in the source buffer.
    pub end: u32,
    /// 0-based inclusive starting line number.
    pub start_line: usize,
    /// 0-based inclusive ending line number.
    pub end_line: usize,
}

impl ExtractedPhrase {
    /// Computes the 0-based LSP UTF-16 range for this phrase inside `source`.
    #[must_use]
    pub fn lsp_range(&self, source: &str) -> Value {
        protocol::range(source, self.start, self.end)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LineRole {
    Blank,
    PlainComment,
    DocComment,
    Attribute,
    Code,
}

#[derive(Debug, Clone, Copy, Default)]
struct LineFlags(u8);

impl LineFlags {
    const CONTINUED_TOKEN: u8 = 1 << 0;
    const PRIVATE_MODULE: u8 = 1 << 1;
    const SIGNATURE: u8 = 1 << 2;
    const TOP_EQ: u8 = 1 << 3;
    const TOP_EXPOSING: u8 = 1 << 4;
    const PROVIDE_BODY: u8 = 1 << 5;

    fn set(&mut self, bit: u8) {
        self.0 |= bit;
    }

    fn has(self, bit: u8) -> bool {
        (self.0 & bit) != 0
    }
}

#[derive(Debug, Clone)]
struct LineInfo {
    start_byte: usize,
    end_byte: usize,
    depth_at_start: usize,
    indent: Option<usize>,
    role: LineRole,
    first_code_kind: Option<K>,
    last_code_kind: Option<K>,
    flags: LineFlags,
}

impl LineInfo {
    fn is_module_head(&self) -> bool {
        self.role == LineRole::Code
            && (self.first_code_kind == Some(K::ModuleKw)
                || self.flags.has(LineFlags::PRIVATE_MODULE))
    }

    fn starts_continuation(&self) -> bool {
        self.flags.has(LineFlags::PROVIDE_BODY)
            || matches!(
                self.first_code_kind,
                Some(
                    K::Pipe
                        | K::ElseKw
                        | K::ThenKw
                        | K::CatchKw
                        | K::DerivingKw
                        | K::WhereKw
                        | K::InKw
                )
            )
    }

    fn ends_with_open_continuation(&self) -> bool {
        matches!(
            self.last_code_kind,
            Some(
                K::Eq
                    | K::Arrow
                    | K::FatArrow
                    | K::WithKw
                    | K::ThenKw
                    | K::ElseKw
                    | K::DoKw
                    | K::InKw
                    | K::PipeGt
                    | K::LtPipe
                    | K::PlusPlus
                    | K::Plus
                    | K::Minus
                    | K::Star
                    | K::Slash
                    | K::AndAnd
                    | K::OrOr
            )
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BlockPhase {
    Meta,
    Signature,
    Body,
}

struct BlockScan {
    end_line: usize,
    next_line: usize,
    has_code: bool,
    is_module_header: bool,
}

/// Extracts all evaluable top-level phrases (declarations and bare expressions)
/// from `source` in source order.
#[must_use]
pub fn extract_top_level_phrases(source: &str) -> Vec<ExtractedPhrase> {
    if source.is_empty() {
        return Vec::new();
    }
    let lines = analyze_lines(source);
    let mut phrases = Vec::new();
    let mut i = 0usize;

    while i < lines.len() {
        if matches!(lines[i].role, LineRole::Blank | LineRole::PlainComment) {
            i += 1;
            continue;
        }
        let scan = scan_block(&lines, i);
        let start_line = i;
        i = scan.next_line;

        if !scan.has_code || scan.is_module_header {
            continue;
        }
        let start_byte = lines[start_line].start_byte;
        let end_byte = lines[scan.end_line].end_byte;
        let text = source[start_byte..end_byte].to_owned();
        if text.trim().is_empty() {
            continue;
        }
        phrases.push(ExtractedPhrase {
            text,
            start: u32::try_from(start_byte).unwrap_or(u32::MAX),
            end: u32::try_from(end_byte).unwrap_or(u32::MAX),
            start_line,
            end_line: scan.end_line,
        });
    }

    phrases
}

fn scan_block(lines: &[LineInfo], start_line: usize) -> BlockScan {
    let first = &lines[start_line];
    let mut end_line = start_line;
    let mut last_non_blank = start_line;
    let mut phase = initial_phase(first);
    let mut has_code = first.role == LineRole::Code;
    let mut first_code_is_module = first.is_module_head();
    let mut has_exposing = first.flags.has(LineFlags::TOP_EXPOSING);
    let mut has_top_eq = first.flags.has(LineFlags::TOP_EQ);

    let mut j = start_line + 1;
    while j < lines.len() {
        let line = &lines[j];
        if line.depth_at_start > 0 || line.flags.has(LineFlags::CONTINUED_TOKEN) {
            record_line_code(line, &mut has_code, &mut first_code_is_module);
            has_exposing |= line.flags.has(LineFlags::TOP_EXPOSING);
            has_top_eq |= line.flags.has(LineFlags::TOP_EQ);
            end_line = j;
            if line.role != LineRole::Blank {
                last_non_blank = j;
            }
            j += 1;
            continue;
        }

        if line.role == LineRole::Blank {
            let next_non_blank = (j + 1..lines.len()).find(|&k| lines[k].role != LineRole::Blank);
            let continues_indented = next_non_blank.is_some_and(|k| {
                lines[k].indent.unwrap_or(0) > 0 || lines[k].starts_continuation()
            });
            if continues_indented {
                j += 1;
                continue;
            }
            break;
        }

        if line.indent.unwrap_or(0) > 0 || line.starts_continuation() {
            record_line_code(line, &mut has_code, &mut first_code_is_module);
            has_exposing |= line.flags.has(LineFlags::TOP_EXPOSING);
            has_top_eq |= line.flags.has(LineFlags::TOP_EQ);
            end_line = j;
            last_non_blank = j;
            j += 1;
            continue;
        }

        if line.role == LineRole::PlainComment {
            break;
        }

        let Some(next_phase) = advance_col0_phase(phase, line, &lines[last_non_blank]) else {
            break;
        };
        phase = next_phase;
        record_line_code(line, &mut has_code, &mut first_code_is_module);
        has_exposing |= line.flags.has(LineFlags::TOP_EXPOSING);
        has_top_eq |= line.flags.has(LineFlags::TOP_EQ);
        end_line = j;
        last_non_blank = j;
        j += 1;
    }

    BlockScan {
        end_line,
        next_line: j,
        has_code,
        is_module_header: first_code_is_module && has_exposing && !has_top_eq,
    }
}

fn record_line_code(line: &LineInfo, has_code: &mut bool, first_code_is_module: &mut bool) {
    if line.role == LineRole::Code && !*has_code {
        *has_code = true;
        *first_code_is_module = line.is_module_head();
    }
}

fn advance_col0_phase(
    phase: BlockPhase,
    line: &LineInfo,
    prev_non_blank: &LineInfo,
) -> Option<BlockPhase> {
    match phase {
        BlockPhase::Meta => {
            if line.role == LineRole::Code {
                Some(if line.flags.has(LineFlags::SIGNATURE) {
                    BlockPhase::Signature
                } else {
                    BlockPhase::Body
                })
            } else {
                Some(BlockPhase::Meta)
            }
        }
        BlockPhase::Signature => {
            if matches!(line.first_code_kind, Some(K::LetKw | K::ForeignKw)) {
                Some(BlockPhase::Body)
            } else if matches!(line.role, LineRole::DocComment | LineRole::Attribute) {
                Some(BlockPhase::Signature)
            } else {
                None
            }
        }
        BlockPhase::Body => {
            if line.role == LineRole::Code && prev_non_blank.ends_with_open_continuation() {
                Some(BlockPhase::Body)
            } else {
                None
            }
        }
    }
}

/// Finds the top-level phrase covering 0-based `line` in `source`, if any.
#[must_use]
pub fn phrase_at_line(source: &str, line: usize) -> Option<ExtractedPhrase> {
    extract_top_level_phrases(source)
        .into_iter()
        .find(|phrase| phrase.start_line <= line && line <= phrase.end_line)
}

fn initial_phase(line: &LineInfo) -> BlockPhase {
    match line.role {
        LineRole::DocComment | LineRole::Attribute => BlockPhase::Meta,
        LineRole::Code if line.flags.has(LineFlags::SIGNATURE) => BlockPhase::Signature,
        LineRole::Code | LineRole::Blank | LineRole::PlainComment => BlockPhase::Body,
    }
}

fn compute_line_bounds(source: &str) -> Vec<(usize, usize)> {
    let mut bounds = Vec::new();
    let bytes = source.as_bytes();
    let mut start = 0usize;
    for (idx, &b) in bytes.iter().enumerate() {
        if b == b'\n' {
            let end = if idx > start && bytes[idx - 1] == b'\r' {
                idx - 1
            } else {
                idx
            };
            bounds.push((start, end));
            start = idx + 1;
        }
    }
    if start < bytes.len() {
        let end = if bytes.last() == Some(&b'\r') {
            bytes.len() - 1
        } else {
            bytes.len()
        };
        bounds.push((start, end));
    }
    bounds
}

fn line_index_for_byte(bounds: &[(usize, usize)], byte: usize) -> usize {
    match bounds.binary_search_by(|&(start, _)| start.cmp(&byte)) {
        Ok(idx) => idx,
        Err(0) => 0,
        Err(idx) => idx - 1,
    }
}

#[allow(clippy::too_many_lines)]
fn analyze_lines(source: &str) -> Vec<LineInfo> {
    let bounds = compute_line_bounds(source);
    let mut infos: Vec<LineInfo> = bounds
        .iter()
        .map(|&(start_byte, end_byte)| LineInfo {
            start_byte,
            end_byte,
            depth_at_start: 0,
            indent: None,
            role: LineRole::Blank,
            first_code_kind: None,
            last_code_kind: None,
            flags: LineFlags::default(),
        })
        .collect();

    let (tokens, _) = lex(source, FileId::new(0));
    let mut depth: usize = 0;
    let mut pending_provide = false;
    let mut depth_recorded = vec![false; infos.len()];
    let mut sig_tokens: Vec<Vec<(K, &str)>> = vec![Vec::new(); infos.len()];
    let mut first_non_ws_kind: Vec<Option<K>> = vec![None; infos.len()];

    for tok in &tokens {
        let tok_start = (tok.start as usize).min(source.len());
        let tok_end = (tok.end as usize).min(source.len());
        if tok_start >= source.len() {
            break;
        }
        let start_line = line_index_for_byte(&bounds, tok_start);
        let end_line = if tok_end > tok_start {
            line_index_for_byte(&bounds, tok_end.saturating_sub(1))
        } else {
            start_line
        };

        if !depth_recorded[start_line] {
            infos[start_line].depth_at_start = depth;
            depth_recorded[start_line] = true;
        }

        if end_line > start_line && tok.kind != K::Newline {
            for l in (start_line + 1)..=end_line {
                infos[l].flags.set(LineFlags::CONTINUED_TOKEN);
                if !depth_recorded[l] {
                    infos[l].depth_at_start = depth;
                    depth_recorded[l] = true;
                }
            }
        }

        let token_text = &source[tok_start..tok_end];
        if !matches!(tok.kind, K::Whitespace | K::Newline) {
            if infos[start_line].indent.is_none() {
                let col = tok_start.saturating_sub(infos[start_line].start_byte);
                infos[start_line].indent = Some(col);
            }
            if first_non_ws_kind[start_line].is_none() {
                first_non_ws_kind[start_line] = Some(tok.kind);
            }
        }

        if !tok.kind.is_trivia() {
            if depth == 0 {
                // A vertical provider list can return to column zero for its body.
                if tok_start == infos[start_line].start_byte {
                    if pending_provide && tok.kind == K::LBrace {
                        infos[start_line].flags.set(LineFlags::PROVIDE_BODY);
                    }
                    pending_provide = false;
                }
                match tok.kind {
                    K::ProvideKw => pending_provide = true,
                    K::LBrace => pending_provide = false,
                    _ => {}
                }
                if tok.kind == K::Eq {
                    infos[start_line].flags.set(LineFlags::TOP_EQ);
                }
                if tok.kind == K::ExposingKw {
                    infos[start_line].flags.set(LineFlags::TOP_EXPOSING);
                }
            }
            sig_tokens[start_line].push((tok.kind, token_text));
        }

        match tok.kind {
            K::LParen | K::LBracket | K::LBrace | K::StringStart => {
                depth = depth.saturating_add(1);
            }
            K::RParen | K::RBracket | K::RBrace | K::StringEnd => {
                depth = depth.saturating_sub(1);
            }
            _ => {}
        }
    }

    let mut running_depth = 0usize;
    for (idx, info) in infos.iter_mut().enumerate() {
        if depth_recorded[idx] {
            running_depth = info.depth_at_start;
        } else {
            info.depth_at_start = running_depth;
        }
    }

    for (idx, info) in infos.iter_mut().enumerate() {
        let line_sig = &sig_tokens[idx];
        if let Some(&(first_k, first_text)) = line_sig.first() {
            info.first_code_kind = Some(first_k);
            info.last_code_kind = line_sig.last().map(|&(k, _)| k);
            if first_k == K::At {
                info.role = LineRole::Attribute;
            } else {
                info.role = LineRole::Code;
                if first_k == K::Ident
                    && first_text == "private"
                    && line_sig.get(1).is_some_and(|&(k, _)| k == K::ModuleKw)
                {
                    info.flags.set(LineFlags::PRIVATE_MODULE);
                }
                if first_k == K::Ident
                    && line_sig.get(1).is_some_and(|&(k, _)| k == K::Colon)
                    && !info.flags.has(LineFlags::TOP_EQ)
                {
                    info.flags.set(LineFlags::SIGNATURE);
                }
            }
        } else {
            info.role = match first_non_ws_kind[idx] {
                None => LineRole::Blank,
                Some(K::DocComment) => LineRole::DocComment,
                Some(_) => LineRole::PlainComment,
            };
        }
    }

    infos
}
