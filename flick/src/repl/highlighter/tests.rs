use std::collections::HashSet;
use std::sync::{Arc, Mutex};

use reedline::Highlighter as _;

use super::{FlickHighlighter, HighlightRole};

fn make_highlighter() -> FlickHighlighter {
    FlickHighlighter::new(true, Arc::new(Mutex::new((String::new(), 0))))
}

fn role_of(hl: &FlickHighlighter, input: &str, needle: &str) -> HighlightRole {
    let pos = input
        .find(needle)
        .unwrap_or_else(|| panic!("needle `{needle}` missing from `{input}`"));
    let spans = hl.highlight_spans(input);
    spans
        .into_iter()
        .find(|s| s.start <= pos && pos < s.end)
        .map_or(HighlightRole::Plain, |s| s.role)
}

#[test]
fn distinct_styles_for_every_primary_token_category() {
    let roles = [
        HighlightRole::Keyword,
        HighlightRole::Constructor,
        HighlightRole::Type,
        HighlightRole::String,
        HighlightRole::Comment,
        HighlightRole::Number,
        HighlightRole::Function,
        HighlightRole::Operator,
        HighlightRole::Command,
    ];
    let anstyles: HashSet<_> = roles.iter().map(|r| r.anstyle()).collect();
    assert_eq!(
        anstyles.len(),
        roles.len(),
        "every primary highlight role must have a distinct anstyle::Style"
    );
}

#[test]
fn semantic_highlighting_distinguishes_type_constructor_function_keyword_and_literals() {
    let hl = make_highlighter();
    let line = "let f (x : Int) = Some (x + 1) // note";
    assert_eq!(role_of(&hl, line, "let"), HighlightRole::Keyword);
    assert_eq!(role_of(&hl, line, "f"), HighlightRole::Function);
    assert_eq!(role_of(&hl, line, "Int"), HighlightRole::Type);
    assert_eq!(role_of(&hl, line, "Some"), HighlightRole::Constructor);
    assert_eq!(role_of(&hl, line, "+"), HighlightRole::Operator);
    assert_eq!(role_of(&hl, line, "1"), HighlightRole::Number);
    assert_eq!(role_of(&hl, line, "// note"), HighlightRole::Comment);

    let str_line = "let s = \"hello\"";
    assert_eq!(role_of(&hl, str_line, "\"hello\""), HighlightRole::String);

    let styled = hl.highlight(line, 0);
    assert!(
        styled.render_simple().contains('\x1b'),
        "colored highlight must emit ANSI escapes"
    );
    assert_eq!(styled.raw_string(), line);
}

#[test]
fn lexical_fallback_colors_unparseable_input() {
    let hl = make_highlighter();
    let broken = "if true then \"hi\" + 42 // still typing (";
    assert_eq!(role_of(&hl, broken, "if"), HighlightRole::Keyword);
    assert_eq!(role_of(&hl, broken, "then"), HighlightRole::Keyword);
    assert_eq!(role_of(&hl, broken, "\"hi\""), HighlightRole::String);
    assert_eq!(role_of(&hl, broken, "+"), HighlightRole::Operator);
    assert_eq!(role_of(&hl, broken, "42"), HighlightRole::Number);
    assert_eq!(role_of(&hl, broken, "// still"), HighlightRole::Comment);
}

#[test]
fn repl_commands_colored_distinctly_from_flick_expressions() {
    let hl = make_highlighter();
    let cmd_line = ":t Some 1";
    assert_eq!(role_of(&hl, cmd_line, ":t"), HighlightRole::Command);
    assert_eq!(role_of(&hl, cmd_line, "Some"), HighlightRole::Constructor);
    assert_eq!(role_of(&hl, cmd_line, "1"), HighlightRole::Number);

    let kind_line = ":k Option";
    assert_eq!(role_of(&hl, kind_line, ":k"), HighlightRole::Command);
    assert_eq!(role_of(&hl, kind_line, "Option"), HighlightRole::Type);

    let set_line = ":set editmode vi";
    assert_eq!(role_of(&hl, set_line, ":set"), HighlightRole::Command);
}

#[test]
fn no_color_mode_emits_zero_ansi_escapes() {
    let hl = FlickHighlighter::new(false, Arc::new(Mutex::new((String::new(), 0))));
    let styled = hl.highlight("let x = 1 + 2", 0);
    assert!(!styled.render_simple().contains('\x1b'));
    assert_eq!(styled.raw_string(), "let x = 1 + 2");
}

#[test]
fn bracket_highlight_moves_without_changing_the_buffer() {
    let hl = make_highlighter();
    let text = "(1 + [2])";
    let at_open = hl.highlight(text, 0);
    let at_inner = hl.highlight(text, 5);
    assert_eq!(at_open.raw_string(), text);
    assert_eq!(at_inner.raw_string(), text);
    assert_ne!(at_open.render_simple(), at_inner.render_simple());
    assert_eq!(
        at_open.render_simple(),
        hl.highlight(text, text.len()).render_simple()
    );
}

#[test]
fn recalled_multiline_error_underlines_only_the_original_bytes() {
    let source = "  let f x =\n    \"Ж\" ++ 1\n";
    let at = source.trim().find('1').expect("failing literal");
    let hl = make_highlighter();
    hl.failure
        .lock()
        .expect("failure slot")
        .replace(super::FailedInput::new(source, at..at + 1));
    let painted = hl.highlight(source, 0);
    assert_eq!(painted.raw_string(), source);
    assert!(
        painted
            .buffer
            .iter()
            .any(|(s, text)| s.is_underline && text == "1")
    );
    let fixed = source.replace('1', "\"!\"");
    assert!(
        hl.highlight(&fixed, 0)
            .buffer
            .iter()
            .all(|(s, _)| !s.is_underline)
    );
}
