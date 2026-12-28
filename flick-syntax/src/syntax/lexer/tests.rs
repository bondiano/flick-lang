use super::*;
use crate::source::SourceMap;
use SyntaxKind as K;

fn kinds(text: &str) -> (Vec<(SyntaxKind, &str)>, Vec<String>) {
    let mut map = SourceMap::default();
    let file = map.add("t.fl", text);
    let (tokens, errors) = lex(text, file);
    let covered: String = tokens
        .iter()
        .map(|t| &text[t.start as usize..t.end as usize])
        .collect();
    assert_eq!(covered, text, "tokens cover the source");
    let tokens = tokens
        .into_iter()
        .filter(|t| t.kind != K::Whitespace)
        .map(|t| (t.kind, &text[t.start as usize..t.end as usize]))
        .collect();
    let errors = errors
        .iter()
        .map(|d| {
            let s = d.span.expect("span");
            format!("{} {}", d.code, &text[s.range()])
        })
        .collect();
    (tokens, errors)
}

#[test]
fn backslash_lambdas_are_distinct_from_string_escapes() {
    let (tokens, errors) = kinds(r#""\\x \{(\x -> x) 1}""#);
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(
        tokens,
        [
            (K::StringStart, r#""\\x \{"#),
            (K::LParen, "("),
            (K::Backslash, "\\"),
            (K::Ident, "x"),
            (K::Arrow, "->"),
            (K::Ident, "x"),
            (K::RParen, ")"),
            (K::Number, "1"),
            (K::StringEnd, r#"}""#),
        ]
    );
}

#[test]
fn numbers_follow_js_grammar_without_dot_forms() {
    for ok in [
        "0",
        "42",
        "1_000",
        "1.5",
        "1e-3",
        "2E+10",
        "0x1F",
        "0o17",
        "0b1010",
        "0xFF_FF",
        "10n",
        "0n",
        "0x1Fn",
        "0.5",
        "0i8",
        "127i8",
        "32767i16",
        "42i32",
        "9223372036854775807i64",
        "255u8",
        "65535u16",
        "4294967295u32",
        "18446744073709551615u64",
        "0xFFu8",
        "0b1010_0101i8",
        "0o77_77u16",
        "0x1f32",
        "1f32",
        "1.5f32",
        "1e-3f32",
        "1_000.25f32",
    ] {
        let (tokens, errors) = kinds(ok);
        assert!(errors.is_empty(), "{ok}: {errors:?}");
        assert_eq!(tokens.len(), 1, "{ok}");
    }
    assert_eq!(kinds("10n").0[0].0, K::BigInt);
    assert_eq!(kinds("0xFFu8").0[0].0, K::Number);
    assert_eq!(kinds("1.5f32").0[0].0, K::Number);
    for (bad, at) in [
        ("010", "010"),
        ("010n", "010n"),
        ("1__0", "_"),
        ("1_", "_"),
        ("1._5", "1."),
        ("1.5n", "1.5n"),
        ("1.5i32", "1.5i32"),
        ("1e3u8", "1e3u8"),
        ("0b10f32", "0b10f32"),
        ("0o10f32", "0o10f32"),
        ("1e", "1e"),
        ("0x", "0x"),
        ("5.", "5."),
        (".5", ".5"),
        ("12abc", "abc"),
        ("12i7", "i7"),
        ("12f64", "f64"),
        ("12u8x", "u8x"),
        ("0_1", "0_1"),
    ] {
        let (tokens, errors) = kinds(bad);
        assert_eq!(errors, [format!("FLICK-S006 {at}")], "{bad}");
        assert_eq!(tokens.len(), 1, "{bad} stays one token");
    }
    assert_eq!(kinds("xs.len").0.len(), 3);
    assert_eq!(kinds("(..)").0[1].0, K::DotDot);
    assert_eq!(kinds("[...r]").0[1].0, K::DotDotDot);
    // a range: the number ends before `..`, and `1.5` stays one number
    let range = |src| kinds(src).0.iter().map(|t| t.0).collect::<Vec<_>>();
    assert_eq!(range("1..5"), [K::Number, K::DotDot, K::Number]);
    assert_eq!(range("0..<n"), [K::Number, K::DotDotLt, K::Ident]);
    assert_eq!(range("1.5..2.5"), [K::Number, K::DotDot, K::Number]);
    assert!(kinds("1..").1.is_empty());
}

#[test]
fn strings_escapes_raw_and_multiline() {
    let (tokens, errors) = kinds(r##""a\n\t\r\\\"\0\u{1F600}" r"x\q" r#"a"b"# "##);
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(tokens.iter().filter(|t| t.0 == K::String).count(), 3);
    let (_, errors) = kinds("\"\"\"\n  a \\u{41} \"quoted\"\n  \"\"\"");
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(
        kinds(r#""\q" "\u{D800}" "\u{}" "\u{+41}" "\u{1234567}" "\01""#).1,
        [
            "FLICK-S005 \\q",
            "FLICK-S005 \\u{D800}",
            "FLICK-S005 \\u{}",
            "FLICK-S005 \\u{",
            "FLICK-S005 \\u{1234567}",
            "FLICK-S005 \\0"
        ]
    );
    assert_eq!(
        kinds(
            r#"'\u{D800}' '\u{110000}' '\q' '\u{}' '\{' '\'' '"' '\"' '\0' '\n' '\u{1F642}' '🙂'"#
        )
        .1,
        [
            "FLICK-S005 \\u{D800}",
            "FLICK-S005 \\u{110000}",
            "FLICK-S005 \\q",
            "FLICK-S005 \\u{}",
            "FLICK-S005 \\{"
        ]
    );
    assert_eq!(kinds("\"abc\nx").1, ["FLICK-S004 \""]);
    assert_eq!(kinds("r#\"abc\"").1, ["FLICK-S004 r#\""]);
    assert_eq!(kinds("\"\"\"x\"\"\"").1, ["FLICK-S005 \"\"\""]);
}

#[test]
fn holes_of_strings() {
    let (tokens, errors) = kinds(r#""a\{x}b\{ {c = "\{d}"}.c }e" "\{}""#);
    assert!(errors.is_empty(), "{errors:?}");
    let texts: Vec<_> = tokens.iter().map(|t| (t.0, t.1)).collect();
    assert_eq!(
        texts,
        [
            (K::StringStart, r#""a\{"#),
            (K::Ident, "x"),
            (K::StringMid, r"}b\{"),
            (K::LBrace, "{"),
            (K::Ident, "c"),
            (K::Eq, "="),
            (K::StringStart, r#""\{"#),
            (K::Ident, "d"),
            (K::StringEnd, r#"}""#),
            (K::RBrace, "}"),
            (K::Dot, "."),
            (K::Ident, "c"),
            (K::StringEnd, r#"}e""#),
            (K::StringStart, r#""\{"#),
            (K::StringEnd, r#"}""#),
        ]
    );
    // a hole ends with its line; raw strings have none, multi-line ones report it
    let (tokens, errors) = kinds("\"a\\{x\ny}");
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(tokens.last().map(|t| t.0), Some(K::RBrace));
    assert_eq!(kinds(r#"r"\{x}""#).0.len(), 1);
    assert_eq!(kinds("\"\"\"\n\\{x}\n\"\"\"").1, ["FLICK-S005 \\{"]);
    assert_eq!(kinds(r#""a\{x}b"#).1, ["FLICK-S004 }"]);
    // a comment or a multi-line string that crosses the line ends the hole too
    for src in ["\"a\\{x /* c\n */ }b\"", "\"a\\{x \"\"\"\nb\n\"\"\" }c\""] {
        let (tokens, _) = kinds(src);
        assert!(
            tokens.iter().all(|t| t.0 != K::StringEnd),
            "{src:?}: {tokens:?}"
        );
    }
}

#[test]
fn comments_keywords_and_operators() {
    let (tokens, errors) = kinds("/* a /* b */ c */ /// doc\n// c\nlet x |> y ->{} ** -1");
    assert!(errors.is_empty());
    let shown: Vec<_> = tokens.iter().map(|t| t.0).collect();
    assert_eq!(
        shown,
        [
            K::BlockComment,
            K::DocComment,
            K::Newline,
            K::LineComment,
            K::Newline,
            K::LetKw,
            K::Ident,
            K::PipeGt,
            K::Ident,
            K::Arrow,
            K::LBrace,
            K::RBrace,
            K::StarStar,
            K::Minus,
            K::Number
        ]
    );
    assert_eq!(kinds("/* open").1, ["FLICK-S004 /*"]);
}

#[test]
fn left_pipe_and_composition_operators() {
    let shown = |src: &str| -> Vec<K> { kinds(src).0.iter().map(|t| t.0).collect() };
    assert_eq!(
        shown("f <| g >> h << k"),
        [
            K::Ident,
            K::LtPipe,
            K::Ident,
            K::GtGt,
            K::Ident,
            K::LtLt,
            K::Ident
        ]
    );
    // the longest operator a prefix spells, then the rest
    assert_eq!(shown(">>="), [K::GtGt, K::Eq]);
    assert_eq!(shown("->>"), [K::Arrow, K::Gt]);
    assert_eq!(shown("<<-"), [K::LtLt, K::Minus]);
    assert_eq!(shown("|>>"), [K::PipeGt, K::Gt]);
    assert_eq!(shown("< |"), [K::Lt, K::Pipe]);
    assert_eq!(
        shown(
            "... ..< .. -> => == |> <| >> << || && != ! <= <- >= ++ ** ( ) [ ] { } , ; : . = | < > + - * / % ^ $ ? @ ~"
        ),
        [
            K::DotDotDot,
            K::DotDotLt,
            K::DotDot,
            K::Arrow,
            K::FatArrow,
            K::EqEq,
            K::PipeGt,
            K::LtPipe,
            K::GtGt,
            K::LtLt,
            K::OrOr,
            K::AndAnd,
            K::NotEq,
            K::Bang,
            K::Le,
            K::LArrow,
            K::Ge,
            K::PlusPlus,
            K::StarStar,
            K::LParen,
            K::RParen,
            K::LBracket,
            K::RBracket,
            K::LBrace,
            K::RBrace,
            K::Comma,
            K::Semi,
            K::Colon,
            K::Dot,
            K::Eq,
            K::Pipe,
            K::Lt,
            K::Gt,
            K::Plus,
            K::Minus,
            K::Star,
            K::Slash,
            K::Percent,
            K::Caret,
            K::Dollar,
            K::Question,
            K::At,
            K::Tilde,
        ]
    );
    assert_eq!(kinds("a & b").1, ["FLICK-S003 &"]);
}

#[test]
fn stray_characters_and_tabs() {
    assert_eq!(kinds("a #€ b").1, ["FLICK-S003 #€"]);
    assert_eq!(kinds("\tx").1, ["FLICK-S009 \t"]);
    assert_eq!(kinds("Foo _ _x").0[1].0, K::Underscore);
}

#[test]
fn keywords_name_members_after_a_qualifier_and_in_declarations() {
    fn ident(text: &str, i: usize) -> (K, &str) {
        kinds(text).0[i]
    }
    assert_eq!(ident("HashSet.with w", 2), (K::Ident, "with"));
    assert_eq!(ident("with : Float", 0), (K::Ident, "with"));
    assert_eq!(ident("foreign pure with from", 2), (K::Ident, "with"));
    assert_eq!(ident("let error message =", 1), (K::Ident, "error"));
    assert_eq!(ident("let rec x", 1), (K::RecKw, "rec"));
    assert_eq!(ident("let assert x", 1), (K::AssertKw, "assert"));
    assert_eq!(ident("Console.assert ok", 2), (K::Ident, "assert"));
    assert_eq!(ident("foreign effect assert from", 2), (K::Ident, "assert"));
    assert_eq!(ident("try x with", 2), (K::WithKw, "with"));
    assert_eq!(ident("x . with", 2), (K::WithKw, "with"));
}

#[test]
fn keyword_context_requires_whole_words_and_adjacent_qualifiers() {
    for name in ["with_suffix", "let2", "_echo", "foreign_pure", "assertion"] {
        assert_eq!(kinds(name), (vec![(K::Ident, name)], vec![]));
    }
    for (src, word, expected) in [
        ("with :: Float", "with", K::WithKw),
        (" with : Float", "with", K::WithKw),
        ("HashSet.with", "with", K::Ident),
        ("HashSet. with", "with", K::WithKw),
        ("let rec with = 1", "with", K::Ident),
        ("let lazy mut with = 1", "with", K::Ident),
        ("let lazy mut catch = 1", "catch", K::CatchKw),
        ("x let with = 1", "with", K::WithKw),
        ("foreign module inline \"x\"", "module", K::ModuleKw),
        ("foreign module from \"x\" \"y\"", "module", K::Ident),
        ("foreign async with from", "with", K::Ident),
        ("foreign asynchronous with from", "with", K::WithKw),
        ("let assert x = value", "assert", K::AssertKw),
        ("{ echo = 1 }", "echo", K::Ident),
        ("{ todo : Float }", "todo", K::Ident),
        ("echo == value", "echo", K::EchoKw),
        ("todo => value", "todo", K::TodoKw),
        ("todo :: value", "todo", K::TodoKw),
        ("a orelse b", "orelse", K::OrElse),
        ("let orelse = 1", "orelse", K::OrElse),
        ("orelse : Int", "orelse", K::OrElse),
        ("foreign pure orelse from", "orelse", K::OrElse),
        ("{ orelse = 1 }", "orelse", K::OrElse),
        ("orelse_val", "orelse_val", K::Ident),
    ] {
        let (tokens, errors) = kinds(src);
        assert!(errors.is_empty(), "{src}: {errors:?}");
        let token = tokens
            .iter()
            .find(|(_, text)| *text == word)
            .expect("word token");
        assert_eq!(*token, (expected, word), "{src}");
    }
}

#[test]
fn catch_keyword_and_member_context() {
    for (src, word, expected) in [
        ("load id catch | E -> 0", "catch", K::CatchKw),
        ("let catch = 1", "catch", K::CatchKw),
        ("let mut catch = 1", "catch", K::CatchKw),
        ("fun catch -> 1", "catch", K::CatchKw),
        ("{ catch }", "catch", K::CatchKw),
        ("{ catch = f }", "catch", K::CatchKw),
        ("{ catch : Int }", "catch", K::CatchKw),
        ("{ ...r; catch = f }", "catch", K::CatchKw),
        ("r.catch", "catch", K::Ident),
        ("Layer.catch", "catch", K::Ident),
        ("catch : Int -> Int", "catch", K::Ident),
        (
            "foreign pure catch from \"./x.js\" \"catch\"",
            "catch",
            K::Ident,
        ),
        ("catch_all", "catch_all", K::Ident),
        ("my_catch", "my_catch", K::Ident),
    ] {
        let (tokens, errors) = kinds(src);
        assert!(errors.is_empty(), "{src}: {errors:?}");
        let token = tokens
            .iter()
            .find(|(_, text)| *text == word)
            .expect("word token");
        assert_eq!(*token, (expected, word), "{src}");
    }
}

#[test]
fn the_debugging_keywords_label_the_steps_of_an_accessor() {
    for (src, word, expected) in [
        (".echo", "echo", K::Ident),
        ("List.map .echo logs", "echo", K::Ident),
        ("(.todo)", "todo", K::Ident),
        ("[.todo, .echo]", "todo", K::Ident),
        ("(make ()).echo", "echo", K::Ident),
        ("logs |> List.map .todo", "todo", K::Ident),
        ("0..echo x", "echo", K::EchoKw),
        ("0..<todo x", "todo", K::TodoKw),
        ("...echo", "echo", K::EchoKw),
        ("echo x", "echo", K::EchoKw),
        ("f todo", "todo", K::TodoKw),
        // the other keywords are never labels in source
        (".with", "with", K::WithKw),
        (".type", "type", K::TypeKw),
    ] {
        let (tokens, errors) = kinds(src);
        assert!(errors.is_empty(), "{src}: {errors:?}");
        let token = tokens
            .iter()
            .find(|(_, text)| *text == word)
            .expect("word token");
        assert_eq!(*token, (expected, word), "{src}");
    }
}

#[test]
fn fln_literals_keywords_match_syntax_kind() {
    use fln_literals::{Keyword, RESERVED_KEYWORDS};

    use crate::syntax::kind::KEYWORDS;

    let mut syntax_words: Vec<&str> = KEYWORDS.to_vec();
    syntax_words.sort_unstable();
    assert_eq!(syntax_words.as_slice(), RESERVED_KEYWORDS);
    assert_eq!(Keyword::ALL.len(), RESERVED_KEYWORDS.len());

    for &kw in Keyword::ALL {
        let syntax = keyword(kw.as_str()).expect("reserved keyword recognized by flick-syntax");
        assert_eq!(
            kw.is_parser_record_label(),
            syntax.is_record_label(),
            "record label parity for `{}`",
            kw.as_str()
        );
        assert_eq!(
            kw.is_debug_label(),
            matches!(syntax, K::EchoKw | K::TodoKw),
            "debug label parity for `{}`",
            kw.as_str()
        );
    }
}

#[test]
fn numbered_placeholders_are_never_names() {
    for text in ["_1", "_2", "_10", "_255"] {
        assert_eq!(kinds(text), (vec![(K::Placeholder, text)], vec![]));
    }
    let long = format!("_{}", "9".repeat(10_000));
    for text in ["_0", "_00", "_01", "_002", "_256", long.as_str()] {
        let (tokens, errors) = kinds(text);
        assert_eq!(tokens, [(K::Placeholder, text)]);
        assert_eq!(errors, [format!("FLICK-S020 {text}")]);
    }
    for text in [
        "_value",
        "_internal",
        "_1_value",
        "_2_result",
        "value_1",
        "_x1",
    ] {
        assert_eq!(kinds(text), (vec![(K::Ident, text)], vec![]));
    }
    assert_eq!(kinds("_").0, [(K::Underscore, "_")]);
    assert_eq!(kinds(r#""_1""#).0, [(K::String, r#""_1""#)]);
}

#[test]
fn placeholder_spans_survive_unicode_and_crlf() {
    let (tokens, errors) = kinds("\"ё🙂\"\r\nlet _01 = _1\r\n");
    assert!(tokens.contains(&(K::Placeholder, "_01")));
    assert!(tokens.contains(&(K::Placeholder, "_1")));
    assert_eq!(errors, ["FLICK-S020 _01"]);
}

#[test]
fn boolean_literals_stay_keywords_in_let_patterns() {
    for (src, word, expected) in [
        ("let true = ok else 0", "true", K::TrueKw),
        ("let false = ok else 0", "false", K::FalseKw),
        ("let mut true = ok", "true", K::TrueKw),
        ("let lazy false = ok", "false", K::FalseKw),
        ("let rec true = ok", "true", K::TrueKw),
        ("foreign blocked with \"reason\"", "with", K::Ident),
    ] {
        let (tokens, errors) = kinds(src);
        assert!(errors.is_empty(), "{src}: {errors:?}");
        let token = tokens
            .iter()
            .find(|(_, text)| *text == word)
            .expect("word token");
        assert_eq!(*token, (expected, word), "{src}");
    }
}

#[test]
fn debugging_keywords_stay_keywords_in_annotations_and_gadt_fields() {
    for (src, word, expected) in [
        ("(todo : Int)", "todo", K::TodoKw),
        ("(echo : Int -> Int)", "echo", K::EchoKw),
        ("(\n  todo : Int\n)", "todo", K::TodoKw),
        ("{ x = (todo : Int) }", "todo", K::TodoKw),
        ("type Expr a = | Wip todo : Expr Int", "todo", K::TodoKw),
        ("type Expr a = | Wip Int todo : Expr Int", "todo", K::TodoKw),
        ("{ todo : Float }", "todo", K::Ident),
        ("{ a : Int; todo : Float }", "todo", K::Ident),
        ("{ mut todo : Float }", "todo", K::Ident),
        ("{ atomic todo : Float }", "todo", K::Ident),
        ("{ @skip todo : Float }", "todo", K::Ident),
        ("{\n  todo : Float\n}", "todo", K::Ident),
        ("class C a =\n  todo : a -> a", "todo", K::Ident),
    ] {
        let (tokens, errors) = kinds(src);
        assert!(errors.is_empty(), "{src}: {errors:?}");
        let token = tokens
            .iter()
            .find(|(_, text)| *text == word)
            .expect("word token");
        assert_eq!(*token, (expected, word), "{src}");
    }
}

#[test]
fn unclosed_unicode_char_escape_does_not_cross_lines_or_quotes() {
    for src in ["'\\u{61\n}'", "'\\\r'"] {
        let (tokens, _) = kinds(src);
        assert!(
            tokens.iter().all(|(kind, _)| *kind != K::Char),
            "{src:?}: {tokens:?}"
        );
    }
    let (tokens, _) = kinds(r"'\u{61' + '}'");
    assert_eq!(tokens.last(), Some(&(K::Char, "'}'")));
    assert_eq!(
        tokens.iter().filter(|(kind, _)| *kind == K::Char).count(),
        1,
        "{tokens:?}"
    );
}
