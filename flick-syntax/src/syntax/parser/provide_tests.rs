use super::tests::{errors, parse_str, sexp};

#[test]
fn provide_lists_nest_in_source_order_and_keep_the_shared_body() {
    let expected = "(LetDecl let (VarPat x) = (Block (ProvideExpr provide (NameExpr a) , \
                    (ProvideExpr (NameExpr File . node) , (ProvideExpr (AppExpr (NameExpr S) \
                    (NameExpr impl)) { (Block (Literal 1)) })))))";
    for src in [
        "let x = provide a, File.node, S impl { 1 }",
        "let x = provide\n  a,\n  File.node,\n  S impl\n{ 1 }",
    ] {
        assert_eq!(sexp(src), expected);
        assert_eq!(parse_str(src).tree.text(src), src);
    }
    for src in [
        "let x = provide a, {}",
        "let x = provide make (a, b), S ({ get = f }), { 1 }",
        "let x = (provide a, b { 1 }, 2)",
        "let x =\n  provide\n    a, // outer\n    b,\n  { 1 }\n  next ()",
    ] {
        assert_eq!(errors(src), Vec::<String>::new(), "{src}");
    }
}

#[test]
fn provide_needs_an_expression_and_recovers_at_the_next_declaration() {
    for (head, at) in [("", "{"), (", a", ","), ("a,, b", ",")] {
        let src = format!("let x = provide {head} {{ 1 }}\nlet y = 2");
        assert_eq!(errors(&src), [format!("FLICK-S007 {at}")]);
        let parsed = parse_str(&src);
        assert_eq!(parsed.tree.text(&src), src);
        let next = parsed.tree.nodes().last().expect("following declaration");
        assert_eq!(next.text(&src), "let y = 2");
    }
    let deep = format!("let x = provide {}a {{ 1 }}", "a, ".repeat(1_000));
    let parsed = parse_str(&deep);
    assert!(parsed.diagnostics[0].message.contains("less deeply nested"));
    assert_eq!(parsed.tree.text(&deep), deep);
}
