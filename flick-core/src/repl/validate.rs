//! Syntax-driven multi-line REPL input completeness classifier and continuation
//! indenter shared by `flick repl` and `flick-wasm`.
//!
//! Uses `flick-syntax`'s phrase and fragment parsers (`parse_repl_phrase` and
//! `parse_expr_at`) so incomplete phrases (open delimiters, trailing operators,
//! `let f x =`, `match x with`, indented blocks in progress, unclosed strings
//! or block comments) classify as [`PhraseCompleteness::Incomplete`] instead of
//! failing early.

use crate::diagnostics::{Diagnostic, codes};
use crate::source::FileId;
use crate::syntax::cst::Token;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::{RawToken, lex};
use crate::syntax::{parse_expr_at, parse_repl_phrase, std_head_catalog};

/// Commands whose trailing argument is a Flick phrase or expression that may
/// span multiple lines.
const EXPR_COMMANDS: &[&str] = &[
    ":t", ":type", ":k", ":kind", ":handle", ":provide", ":bg", ":redef", ":watch",
];

/// Whether a pending REPL buffer is ready to submit or expects continuation lines.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhraseCompleteness {
    Complete,
    Incomplete,
}

/// Classifies `input` as syntactically complete or awaiting more lines.
#[must_use]
pub fn classify_phrase(input: &str) -> PhraseCompleteness {
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return PhraseCompleteness::Complete;
    }
    if let Some(rest) = command_expr_argument(trimmed) {
        if rest.is_empty() {
            return PhraseCompleteness::Complete;
        }
        return classify_flick(rest);
    }
    if trimmed.starts_with(':') {
        return PhraseCompleteness::Complete;
    }
    classify_flick(input)
}

fn command_expr_argument(trimmed: &str) -> Option<&str> {
    if !trimmed.starts_with(':') {
        return None;
    }
    let (cmd, rest) = match trimmed.find(char::is_whitespace) {
        Some(idx) => (&trimmed[..idx], trimmed[idx..].trim_start()),
        None => (trimmed, ""),
    };
    EXPR_COMMANDS.contains(&cmd).then_some(rest)
}

fn classify_flick(input: &str) -> PhraseCompleteness {
    let file = FileId::new(0);
    let (raw_tokens, lex_diags) = lex(input, file);

    // Unterminated string literal or block comment (`FLICK-S004`).
    if lex_diags.iter().any(|d| d.code == codes::S004) {
        return PhraseCompleteness::Incomplete;
    }

    // Open parentheses, brackets, or braces.
    if has_unclosed_delimiters(&raw_tokens) {
        return PhraseCompleteness::Incomplete;
    }

    let significant: Vec<RawToken> = raw_tokens
        .iter()
        .copied()
        .filter(|t| !t.kind.is_trivia())
        .collect();
    let Some(last) = significant.last() else {
        return PhraseCompleteness::Complete;
    };

    // Indented block opener on the last non-trivia token (e.g. `let f x =`,
    // `match x with`, `fun x ->`, `if c then`, `else`, `type T =`).
    if ends_with_continuation_token(input, &significant) {
        return PhraseCompleteness::Incomplete;
    }

    // Run `flick-syntax` phrase or expression fragment parser and check whether
    // its first diagnostic is an unexpected end of input at/after the last token.
    let eof_offset = last.end;
    if starts_declaration_tokens(input, &significant) {
        let parsed = parse_repl_phrase(input, file);
        if has_unexpected_eof(&parsed.diagnostics, eof_offset) {
            return PhraseCompleteness::Incomplete;
        }
        // An indented block whose last line is still a local `let` binding
        // awaits a final expression on the next indented line.
        if ends_with_indented_let_stmt(input) {
            return PhraseCompleteness::Incomplete;
        }
        return PhraseCompleteness::Complete;
    }

    let cst_tokens: Vec<Token> = raw_tokens
        .iter()
        .map(|t| Token {
            kind: t.kind,
            start: t.start,
            end: t.end,
        })
        .collect();
    let Some(fragment) = parse_expr_at(input, file, &cst_tokens, &[]) else {
        return PhraseCompleteness::Complete;
    };
    if has_unexpected_eof(&fragment.diagnostics, eof_offset) {
        return PhraseCompleteness::Incomplete;
    }
    PhraseCompleteness::Complete
}

fn has_unclosed_delimiters(tokens: &[RawToken]) -> bool {
    let mut parens: i32 = 0;
    let mut brackets: i32 = 0;
    let mut braces: i32 = 0;
    for tok in tokens {
        match tok.kind {
            K::LParen => parens += 1,
            K::RParen => parens -= 1,
            K::LBracket => brackets += 1,
            K::RBracket => brackets -= 1,
            K::LBrace => braces += 1,
            K::RBrace => braces -= 1,
            _ => {}
        }
    }
    parens > 0 || brackets > 0 || braces > 0
}

fn ends_with_continuation_token(input: &str, significant: &[RawToken]) -> bool {
    let Some(last) = significant.last() else {
        return false;
    };
    matches!(
        last.kind,
        K::Eq
            | K::WithKw
            | K::Arrow
            | K::FatArrow
            | K::LArrow
            | K::ThenKw
            | K::ElseKw
            | K::DoKw
            | K::WhereKw
            | K::InKw
            | K::Pipe
            | K::PipeGt
            | K::LtPipe
            | K::GtGt
            | K::LtLt
            | K::OrOr
            | K::AndAnd
            | K::EqEq
            | K::NotEq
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
            | K::Colon
            | K::Comma
            | K::OrElse
    ) || (last.kind == K::Ident && &input[last.start as usize..last.end as usize] == "catch")
}

/// Whether `significant` tokens begin a Flick top-level declaration or REPL `let!`.
#[must_use]
pub fn starts_declaration_tokens(input: &str, significant: &[RawToken]) -> bool {
    starts_declaration_head(
        input,
        significant.first().copied(),
        significant.get(1).copied(),
    )
}

/// Whether the leading two non-trivia tokens begin a Flick top-level declaration or REPL `let!`.
#[must_use]
pub(super) fn starts_declaration_head(
    input: &str,
    first: Option<RawToken>,
    second_tok: Option<RawToken>,
) -> bool {
    let Some(first) = first else {
        return false;
    };
    match first.kind {
        K::ModuleKw
        | K::ImportKw
        | K::RecKw
        | K::KindKw
        | K::TypeKw
        | K::OpaqueKw
        | K::ServiceKw
        | K::ClassKw
        | K::InstanceKw
        | K::DerivingKw
        | K::ForeignKw
        | K::At
        | K::LetKw => true,
        K::Ident => {
            let second = second_tok.map(|t| t.kind);
            if second == Some(K::Colon) {
                return true;
            }
            let word = &input[first.start as usize..first.end as usize];
            if word == "private" && second == Some(K::ModuleKw) {
                return true;
            }
            if matches!(word, "linear" | "affine") && second == Some(K::TypeKw) {
                return true;
            }
            if matches!(word, "effect" | "proof" | "unboxed" | "untagged")
                && matches!(second, Some(K::Con | K::TypeKw | K::Ident))
            {
                return true;
            }
            if word == "component" && second == Some(K::Ident) {
                return true;
            }
            if let Some(rule) = std_head_catalog().get(word) {
                if rule.top && matches!(second, Some(K::String | K::Dot | K::LBrace)) {
                    return true;
                }
                if rule.named && second == Some(K::Ident) {
                    return true;
                }
                if let Some(tok) = second_tok {
                    let next_word = &input[tok.start as usize..tok.end as usize];
                    if rule.declarations.iter().any(|d| d == next_word) {
                        return true;
                    }
                }
            }
            false
        }
        _ => false,
    }
}

fn has_unexpected_eof(diagnostics: &[Diagnostic], last_token_end: u32) -> bool {
    let Some(first) = diagnostics.first() else {
        return false;
    };
    let at_eof = first.span.is_some_and(|span| span.start >= last_token_end);
    let eof_message = first.message.contains("end of file")
        || first.message.contains("unterminated")
        || (at_eof && first.message.contains("end of the line"));
    at_eof || eof_message
}

fn ends_with_indented_let_stmt(input: &str) -> bool {
    let Some(first_line) = input.lines().find(|l| !l.trim().is_empty()) else {
        return false;
    };
    let first_trimmed = first_line.trim_start();
    // Only a top-level `let`/`let!` block awaits a final result expression after a
    // local `let` statement; `instance`/`class` method definitions are complete as-is.
    if !(first_trimmed.starts_with("let ") || first_trimmed.starts_with("let! ")) {
        return false;
    }
    let Some(last_line) = input.lines().rev().find(|l| !l.trim().is_empty()) else {
        return false;
    };
    let leading = last_line.len() - last_line.trim_start().len();
    if leading == 0 {
        return false;
    }
    let trimmed = last_line.trim_start();
    (trimmed.starts_with("let ") || trimmed.starts_with("let! ")) && !trimmed.contains(" in ")
}

/// Computes the leading indentation for a newly inserted continuation line
/// when Enter is pressed at byte offset `cursor` inside `buffer`.
#[must_use]
pub fn continuation_indent(buffer: &str, cursor: usize) -> String {
    let clamped = cursor.min(buffer.len());
    let mut boundary = clamped;
    while boundary > 0 && !buffer.is_char_boundary(boundary) {
        boundary -= 1;
    }
    let before = &buffer[..boundary];
    let current_line = before.rsplit('\n').next().unwrap_or(before);
    let base_spaces = current_line.chars().take_while(|&c| c == ' ').count();
    let trimmed = current_line.trim_end();
    let extra = if opens_indented_block(trimmed) { 2 } else { 0 };
    " ".repeat(base_spaces + extra)
}

fn opens_indented_block(trimmed_line: &str) -> bool {
    const SUFFIXES: &[&str] = &[
        "=", "with", "->", "=>", "then", "else", "do", "where", "provide", "{", "(", "[",
    ];
    SUFFIXES.iter().any(|suffix| {
        trimmed_line.ends_with(suffix)
            && (suffix.len() == 1
                || suffix.starts_with(['-', '='])
                || trimmed_line.len() == suffix.len()
                || trimmed_line[..trimmed_line.len() - suffix.len()]
                    .chars()
                    .next_back()
                    .is_some_and(|c| !c.is_alphanumeric() && !matches!(c, '_' | '.')))
    })
}
