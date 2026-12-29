use super::{bracket_pair, reindent};

#[test]
fn bracket_pairs_ignore_literals_and_comments_and_require_proper_nesting() {
    let source = "([\"ж)\", /* ] */ { x = '[' }])";
    assert_eq!(bracket_pair(source, 0), Some((0, source.len() - 1)));
    assert_eq!(
        bracket_pair(source, source.len()),
        Some((0, source.len() - 1))
    );
    assert_eq!(bracket_pair(source, 1), Some((1, source.len() - 2)));
    assert_eq!(
        bracket_pair(source, source.find(')').expect("delimiter")),
        None
    );
    assert_eq!(
        bracket_pair(source, source.find(']').expect("delimiter")),
        None
    );
    assert_eq!(bracket_pair("([)]", 0), None);
    assert_eq!(bracket_pair("( [1]", 2), Some((2, 4)));
    assert_eq!(bracket_pair("([", 0), None);
    assert_eq!(bracket_pair("a\n// ( )", 5), None);
    assert_eq!(bracket_pair("ж()", 1), None);
}

#[test]
fn alt_q_keeps_literal_lines_comments_and_line_endings() {
    let src = "task {\r\n/*\r\n }\r\n */\r\nlet x = \"\"\"\r\n | abc\r\n   \"\"\"\r\nx\r\n}";
    let expected =
        "task {\r\n/*\r\n }\r\n */\r\n  let x = \"\"\"\r\n | abc\r\n   \"\"\"\r\n  x\r\n}";
    assert_eq!(
        reindent(src, src.len()),
        (expected.to_owned(), expected.len())
    );
    assert_eq!(reindent(expected, 0), (expected.to_owned(), 0));
}

#[test]
fn backslash_clause_arms_indent_like_fun() {
    let src = "let f = \\\n| A -> 1\n| B -> 2";
    assert_eq!(reindent(src, 0).0, "let f = \\\n  | A -> 1\n  | B -> 2");
}

#[test]
fn nested_braces_and_arms_in_unfinished_input() {
    let src = "let f = fun\n| A ->\n task { // comment\nx\n}\n| B ->\n[\n1,\n2";
    assert_eq!(
        reindent(src, 0).0,
        "let f = fun\n  | A ->\n    task { // comment\n      x\n    }\n  | B ->\n    [\n      1,\n      2"
    );
}

#[test]
fn reindent_preserves_layout_exits_and_nested_match_branches() {
    for source in [
        "let f x =\n  let y =\n    x + 1\n  y + 1\nlet g = f 2",
        "match x with\n| A ->\n  match y with\n  | C -> 1\n  | D -> 2\n| B -> 3",
        "task {\n  if ok then\n    1\n  else\n    2\n  done\n}",
    ] {
        assert_eq!(
            reindent(source, source.len()),
            (source.to_owned(), source.len())
        );
    }
}
