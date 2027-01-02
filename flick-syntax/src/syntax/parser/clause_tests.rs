//! Pattern clauses of a value-level `fun` and recovery shared with `match`.
use super::tests::{errors, parse_str, sexp, sexp_of};
use crate::diagnostics::codes;
use crate::syntax::cst::Node;

#[test]
fn clause_rows_distinguish_parameters_from_tuple_and_constructor_patterns() {
    for (row, pat) in [
        (
            "Some x, y",
            "(TuplePat (ConPat Some (VarPat x)) , (VarPat y))",
        ),
        (
            "(Some x, y)",
            "(TuplePat ( (ConPat Some (VarPat x)) , (VarPat y) ))",
        ),
        (
            "Some (x, y)",
            "(ConPat Some (TuplePat ( (VarPat x) , (VarPat y) )))",
        ),
    ] {
        let src = format!("let f = map (fun | {row} -> x) xs");
        assert!(sexp(&src).contains(&format!("(ClauseFunExpr fun (MatchArm | {pat} ->")));
    }
}

#[test]
fn nested_clauses_keep_guards_alternatives_and_body_layout() {
    let src = "let f = fun\n  | A | B, x when ok x ->\n    match x with\n    | Left -> 0\n    | Right -> 1\n  | _, _ -> 2\n";
    let tree = sexp(src);
    assert!(tree.contains("(TuplePat (OrPat (ConPat A) | (ConPat B)) , (VarPat x)) (Guard when"));
    assert!(tree.contains("(Block (Literal 1)))))) (MatchArm | (TuplePat"));
    assert_eq!(parse_str(src).tree.text(src), src);
}

#[test]
fn clause_binders_and_section_placeholders_have_separate_scopes() {
    assert_eq!(errors("let f = fun | Some x, x -> x"), ["FLICK-S012 x"]);
    assert_eq!(
        errors("let f = fun | Some x | None, y -> y"),
        ["FLICK-S012 None"]
    );
    assert_eq!(errors("let f = (fun | x -> x + _1)"), ["FLICK-S022 _1"]);
    assert_eq!(errors("let f = (fun | x when _1 -> x)"), ["FLICK-S022 _1"]);
    assert!(errors("let f = (fun | x -> (_1 + x))").is_empty());
}

#[test]
fn malformed_clauses_point_to_the_row_and_recover() {
    for (row, at) in [
        ("_, -> bad", "->"),
        ("_, _ when true 2", ""),
        ("_ -> bad", "_"),
    ] {
        let src = format!("let f = fun\n  | _, _ -> ok\n  | {row}\nlet g = 1\n");
        let p = parse_str(&src);
        assert_eq!(errors(&src), [format!("FLICK-S007 {at}")], "{src}");
        assert!(sexp_of(&p.tree, &src).contains("(LetDecl let (VarPat g) = (Block (Literal 1)))"));
        assert_eq!(p.tree.text(&src), src);
    }
}

#[test]
fn curried_clause_heads_remain_inside_a_while_condition() {
    let source = "let f xs = while check xs <| fun | A, B -> true | _, _ -> false do ()";
    let tree = sexp(source);
    assert!(tree.contains("(WhileExpr while (BinExpr"), "{tree}");
    let pair = sexp("let f = (while check <| fun | _, _ -> true, do { pure () })");
    assert!(pair.contains("(NameExpr while)"), "{pair}");
    assert!(!pair.contains("WhileExpr"), "{pair}");
}

#[test]
fn column_spans_and_implicit_parameter_anchors_do_not_overlap() {
    use crate::syntax::kind::SyntaxKind as K;
    use crate::syntax::patterns::{clause_arity, clause_columns, clause_parameters};

    let src = "let f = fun | (a, b), Wrap (c, d), e -> a";
    let parsed = parse_str(src);
    let fun = parsed
        .tree
        .nodes()
        .flat_map(Node::nodes)
        .flat_map(Node::nodes)
        .find(|f| f.kind == K::ClauseFunExpr)
        .expect("clause function");
    let row = fun.nodes().next().expect("clause row");
    let columns: Vec<_> = clause_columns(row)
        .map(|p| {
            let (start, end) = p.range();
            &src[start as usize..end as usize]
        })
        .collect();
    assert_eq!(columns, ["(a, b)", "Wrap (c, d)", "e"]);
    assert_eq!(clause_arity(fun), columns.len());
    let anchors: Vec<_> = clause_parameters(fun).map(|t| t.start as usize).collect();
    assert_eq!(
        anchors,
        [
            src.find('|').expect("bar"),
            src.find("), W").expect("outer comma") + 1,
            src.find("), e").expect("outer comma") + 1
        ]
    );
}

#[test]
fn next_clause_survives_an_incomplete_row() {
    for incomplete in ["x,", "x when ready", "x ->"] {
        let src = format!("let f = fun\n  | {incomplete}\n  | Other -> 2\nlet g = 1");
        let p = parse_str(&src);
        assert!(p.diagnostics.iter().any(|d| d.code == codes::S007));
        let tree = sexp_of(&p.tree, &src);
        assert!(
            tree.contains("(MatchArm | (ConPat Other) -> (Block (Literal 2)))"),
            "{tree}"
        );
        assert_eq!(p.tree.text(&src), src);
    }
}

#[test]
fn missing_arm_body_leaves_the_next_arm_intact() {
    for gap in [" ", "\n    // still writing\n\n  "] {
        let src = format!("let f x =\n  match x with\n  | 0 | 1 ->{gap}| _ -> x\n");
        let parsed = parse_str(&src);
        assert_eq!(parsed.tree.text(&src), src);
        let tree = sexp_of(&parsed.tree, &src);
        assert_eq!(tree.matches("(MatchArm ").count(), 2, "{tree}");
        assert!(tree.contains("-> (Block (NameExpr x))"), "{tree}");
        let [diagnostic] = &parsed.diagnostics[..] else {
            panic!("{:?}", parsed.diagnostics)
        };
        assert_eq!(diagnostic.code, codes::S007);
        let at = src.find("->").expect("arrow") + 2;
        assert_eq!(diagnostic.span.expect("span").range(), at..at);
        let fix = &diagnostic.fixes[0];
        assert!(!fix.safe);
        let mut fixed = src.clone();
        let edit = &fix.edits[0];
        fixed.replace_range(edit.span.range(), &edit.replacement);
        assert_eq!(fixed, src.replacen("->", "-> todo", 1));
        assert!(errors(&fixed).is_empty());
    }
}
