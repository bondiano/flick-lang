//! Syntax-driven multi-line REPL input validator and continuation indenter.
//!
//! Uses `flick-syntax`'s phrase and fragment parsers (`parse_repl_phrase` and
//! `parse_expr_at`) so incomplete phrases (open delimiters, trailing operators,
//! `let f x =`, `match x with`, indented blocks in progress, unclosed strings or
//! block comments) insert a continuation newline instead of failing early.

use flick_core::diagnostics::{Diagnostic, codes};
use flick_core::source::FileId;
use flick_core::syntax::cst::Token;
use flick_core::syntax::kind::SyntaxKind as K;
use flick_core::syntax::lexer::{RawToken, lex};
use flick_core::syntax::{parse_expr_at, parse_repl_phrase};
use reedline::{ValidationResult, Validator};

/// Commands whose trailing argument is a Flick phrase/expression that may span lines.
const EXPR_COMMANDS: &[&str] = &[":t", ":type", ":k", ":kind", ":handle", ":provide", ":bg"];

/// Reedline [`Validator`] backed by `flick-syntax` phrase and fragment parsers.
#[derive(Debug, Default, Clone, Copy)]
pub struct FlickValidator;

impl Validator for FlickValidator {
    fn validate(&self, line: &str) -> ValidationResult {
        validate_phrase(line)
    }
}

/// Decides whether `input` is syntactically complete or awaits more lines.
pub fn validate_phrase(input: &str) -> ValidationResult {
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return ValidationResult::Complete;
    }
    if let Some(rest) = command_expr_argument(trimmed) {
        if rest.is_empty() {
            return ValidationResult::Complete;
        }
        return validate_flick(rest);
    }
    if trimmed.starts_with(':') {
        return ValidationResult::Complete;
    }
    validate_flick(input)
}

fn command_expr_argument(trimmed: &str) -> Option<&str> {
    if !trimmed.starts_with(':') {
        return None;
    }
    let (cmd, rest) = match trimmed.find(char::is_whitespace) {
        Some(idx) => (&trimmed[..idx], trimmed[idx..].trim_start()),
        None => (trimmed, ""),
    };
    if cmd == ":compare" {
        return Some(super::compare::parse::expr_after_flags(rest));
    }
    EXPR_COMMANDS.contains(&cmd).then_some(rest)
}

fn validate_flick(input: &str) -> ValidationResult {
    let file = FileId::new(0);
    let (raw_tokens, lex_diags) = lex(input, file);

    // Unterminated string literal or block comment (`FLICK-S004`).
    if lex_diags.iter().any(|d| d.code == codes::S004) {
        return ValidationResult::Incomplete;
    }

    // Open parentheses, brackets, or braces.
    if has_unclosed_delimiters(&raw_tokens) {
        return ValidationResult::Incomplete;
    }

    let significant: Vec<RawToken> = raw_tokens
        .iter()
        .copied()
        .filter(|t| !t.kind.is_trivia())
        .collect();
    let Some(last) = significant.last() else {
        return ValidationResult::Complete;
    };

    // Indented block opener on the last non-trivia token (e.g. `let f x =`,
    // `match x with`, `fun x ->`, `if c then`, `else`, `type T =`).
    if ends_with_continuation_token(input, &significant) {
        return ValidationResult::Incomplete;
    }

    // Run `flick-syntax` phrase or expression fragment parser and check whether
    // its first diagnostic is an unexpected end of input at/after the last token.
    let eof_offset = last.end;
    if starts_declaration(input, &significant) {
        let parsed = parse_repl_phrase(input, file);
        if has_unexpected_eof(&parsed.diagnostics, eof_offset) {
            return ValidationResult::Incomplete;
        }
        // An indented block whose last line is still a local `let` binding
        // awaits a final expression on the next indented line.
        if ends_with_indented_let_stmt(input) {
            return ValidationResult::Incomplete;
        }
        return ValidationResult::Complete;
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
        return ValidationResult::Complete;
    };
    if has_unexpected_eof(&fragment.diagnostics, eof_offset) {
        return ValidationResult::Incomplete;
    }
    ValidationResult::Complete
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
pub(crate) fn starts_declaration(input: &str, significant: &[RawToken]) -> bool {
    let Some(first) = significant.first() else {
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
            let second = significant.get(1).map(|t| t.kind);
            if second == Some(K::Colon) {
                return true;
            }
            let word = &input[first.start as usize..first.end as usize];
            matches!(word, "effect" | "proof" | "unboxed" | "untagged")
                && matches!(second, Some(K::Con | K::TypeKw | K::Ident))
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
/// when Enter is pressed at `cursor` inside `buffer`.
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
        "=", "with", "->", "=>", "then", "else", "do", "where", "{", "(", "[",
    ];
    SUFFIXES.iter().any(|suffix| {
        trimmed_line.ends_with(suffix)
            && (suffix.len() == 1
                || suffix.starts_with(['-', '='])
                || trimmed_line.len() == suffix.len()
                || trimmed_line[..trimmed_line.len() - suffix.len()]
                    .chars()
                    .next_back()
                    .is_some_and(|c| !c.is_alphanumeric() && c != '_'))
    })
}

#[cfg(test)]
mod tests {
    use reedline::ValidationResult;

    use super::{continuation_indent, validate_phrase};

    fn is_incomplete(s: &str) -> bool {
        matches!(validate_phrase(s), ValidationResult::Incomplete)
    }

    fn is_complete(s: &str) -> bool {
        matches!(validate_phrase(s), ValidationResult::Complete)
    }

    #[test]
    fn incomplete_declarations_and_completed_bodies() {
        assert!(is_incomplete("let f x ="));
        assert!(is_complete("let f x =\n  x + 1"));
        assert!(is_complete("let x = 42"));
        assert!(is_incomplete("let f x =\n  let y = x + 1"));
        assert!(is_complete("let f x =\n  let y = x + 1\n  y * 2"));
        assert!(is_incomplete("type Color ="));
        assert!(is_complete("type Color = Red | Blue"));
        assert!(is_incomplete("effect Ask ="));
        assert!(is_complete(
            "instance Show Secret =\n  let show _ = \"<redacted>\""
        ));
    }

    #[test]
    fn incomplete_brackets_strings_comments_and_trailing_ops() {
        assert!(is_incomplete("(1 + 2"));
        assert!(is_incomplete("[1, 2"));
        assert!(is_incomplete("{ a = 1"));
        assert!(is_complete("(1 + 2)"));
        assert!(is_complete("[1, 2]"));
        assert!(is_complete("{ a = 1 }"));

        assert!(is_incomplete("1 +"));
        assert!(is_incomplete("x |>"));
        assert!(is_incomplete("match x with"));
        assert!(is_incomplete("match x with\n  | 1 ->"));
        assert!(is_complete("match x with\n  | 1 -> \"one\""));
        assert!(is_incomplete("fun x ->"));
        assert!(is_incomplete("if true then"));
        assert!(is_incomplete("if true then 1 else"));
        assert!(is_complete("if true then 1 else 2"));

        assert!(is_incomplete("\"unclosed string"));
        assert!(is_incomplete("/* unclosed block comment"));
        assert!(is_complete("\"closed string\""));
        assert!(is_complete("/* closed */ 1"));
    }

    #[test]
    fn syntax_errors_not_at_eof_submit_immediately() {
        assert!(is_complete("1 + )"));
        assert!(is_complete("let = 1"));
    }

    #[test]
    fn repl_commands_validate_embedded_expressions() {
        assert!(is_complete(":quit"));
        assert!(is_complete(":paste"));
        assert!(is_complete(":set editmode vi"));
        assert!(is_complete(":t 1 + 1"));
        assert!(is_incomplete(":t 1 +"));
        assert!(is_incomplete(":bg task {"));
        assert!(is_complete(":bg task { 1 }"));
    }

    #[test]
    fn continuation_indent_increases_after_block_openers() {
        assert_eq!(continuation_indent("let f x =", 9), "  ");
        assert_eq!(continuation_indent("  match x with", 14), "    ");
        assert_eq!(continuation_indent("  let y = 1", 11), "  ");
        assert_eq!(continuation_indent("task {", 6), "  ");
        assert_eq!(continuation_indent("1 + 2", 5), "");
    }
}
