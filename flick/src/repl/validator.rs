//! Syntax-driven multi-line REPL input validator and continuation indenter
//! delegating to [`flick_core::repl::validate`].

use flick_core::repl::validate::{
    PhraseCompleteness, classify_phrase, continuation_indent as core_continuation_indent,
    starts_declaration_tokens,
};
use flick_core::syntax::lexer::RawToken;
use reedline::{ValidationResult, Validator};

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
    if let Some(rest) = compare_expr_argument(trimmed) {
        if rest.is_empty() {
            return ValidationResult::Complete;
        }
        return match classify_phrase(rest) {
            PhraseCompleteness::Complete => ValidationResult::Complete,
            PhraseCompleteness::Incomplete => ValidationResult::Incomplete,
        };
    }
    match classify_phrase(input) {
        PhraseCompleteness::Complete => ValidationResult::Complete,
        PhraseCompleteness::Incomplete => ValidationResult::Incomplete,
    }
}

fn compare_expr_argument(trimmed: &str) -> Option<&str> {
    let (cmd, rest) = match trimmed.find(char::is_whitespace) {
        Some(idx) => (&trimmed[..idx], trimmed[idx..].trim_start()),
        None => (trimmed, ""),
    };
    if cmd == ":compare" {
        return Some(super::compare::parse::expr_after_flags(rest));
    }
    super::measure::expr_after_measure_flags(cmd, rest)
}

/// Whether `significant` tokens begin a Flick top-level declaration or REPL `let!`.
pub(crate) fn starts_declaration(input: &str, significant: &[RawToken]) -> bool {
    starts_declaration_tokens(input, significant)
}

/// Computes the leading indentation for a newly inserted continuation line
/// when Enter is pressed at `cursor` inside `buffer`.
pub fn continuation_indent(buffer: &str, cursor: usize) -> String {
    core_continuation_indent(buffer, cursor)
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
