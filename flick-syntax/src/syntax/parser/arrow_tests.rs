//! Arrows and the braces after them, and `lazy`.

use super::tests::{errors, parse_str, sexp};

#[test]
fn a_named_effect_set_touches_its_arrow_and_leaves_the_result_intact() {
    let src = "special_car : Env -> List Value ->EvalEffects Value";
    assert_eq!(
        sexp(src),
        "(Signature special_car : (ArrowType (NameType Env) -> (ArrowType (AppType (NameType List) (NameType Value)) -> (EffectAnnot (Row (RowSpread (NameType EvalEffects)))) (NameType Value))))"
    );
    assert_eq!(parse_str(src).tree.text(src), src);
    assert_eq!(
        sexp("f : A ->Sets.Held List B -> C"),
        "(Signature f : (ArrowType (NameType A) -> (EffectAnnot (Row (RowSpread (NameType Sets . Held)))) (ArrowType (AppType (NameType List) (NameType B)) -> (NameType C))))"
    );
    assert_eq!(
        sexp("f : A -> List B"),
        "(Signature f : (ArrowType (NameType A) -> (AppType (NameType List) (NameType B))))"
    );
    assert_eq!(sexp("f : A->B->C"), sexp("f : A -> B -> C"));
    assert_eq!(sexp("f : A->Mod.B\ng : C"), sexp("f : A -> Mod.B\ng : C"));
    assert_eq!(sexp("type F : k->List k"), sexp("type F : k -> List k"));
    assert_eq!(
        sexp("type module S = Api with type F = A->B and type X = C"),
        sexp("type module S = Api with type F = A -> B and type X = C")
    );
}

#[test]
fn a_broken_result_after_a_set_leaves_the_next_signature_alone() {
    let src = "f : A ->Sets.Held ~\ng : B -> C";
    let parsed = parse_str(src);
    assert_eq!(parsed.diagnostics.len(), 1);
    assert_eq!(parsed.tree.text(src), src);
    assert!(super::tests::sexp_of(&parsed.tree, src).ends_with(&sexp("g : B -> C")));
}

/// `->{ x : B }` reads as the arrow to a record it was meant as, reported
/// with the space that makes it one: a row never starts `name :`.
#[test]
fn a_record_touching_its_arrow_is_reported_with_a_space() {
    let src = "f : A ->{ x : B }\n";
    assert_eq!(errors(src), ["FLICK-S007 {"]);
    let parsed = parse_str(src);
    let fix = &parsed.diagnostics[0].fixes[0];
    assert!(fix.safe);
    let [edit] = &fix.edits[..] else {
        panic!("one edit: {fix:?}")
    };
    let mut fixed = src.to_owned();
    fixed.replace_range(edit.span.range(), &edit.replacement);
    assert_eq!(fixed, "f : A -> { x : B }\n");
    assert_eq!(
        sexp(&fixed),
        "(Signature f : (ArrowType (NameType A) -> (RecordType { (RecordTypeField x : \
         (NameType B)) })))"
    );
    assert!(errors("f : A ->{r; e} B\n").is_empty());
}

/// `lazy { … }` is a block, as `task { … }`; `lazy e` binds as `await e`.
#[test]
fn lazy_takes_a_block_or_an_operand() {
    assert_eq!(
        sexp("let l = lazy { load id }"),
        "(LetDecl let (VarPat l) = (Block (LazyExpr lazy { (Block (AppExpr (NameExpr load) (NameExpr id))) })))"
    );
    assert_eq!(
        sexp("let l = lazy load id"),
        "(LetDecl let (VarPat l) = (Block (LazyExpr lazy (AppExpr (NameExpr load) (NameExpr id)))))"
    );
    assert_eq!(
        sexp("let v = f lazy { x }"),
        "(LetDecl let (VarPat v) = (Block (AppExpr (NameExpr f) (LazyExpr lazy { (Block (NameExpr x)) }))))"
    );
}

/// `~T` marks the parameter of an arrow: it wraps the parameter's type.
#[test]
fn a_suspended_parameter_wraps_its_type() {
    assert_eq!(
        sexp("f : ~(Eff r e a)^c ->{r} a"),
        "(Signature f : (ArrowType (SuspendedType ~ (CaptureType (ParenType ( (AppType (NameType Eff) (NameType r) (NameType e) (NameType a)) )) ^ (NameType c))) -> (EffectAnnot { (Row (NameType r)) }) (NameType a)))"
    );
}

#[test]
fn local_state_syntax_preserves_region_names_and_old_arrows() {
    let source = "increment : Local heap Counter ->{mut heap} Unit\n\
                  let f = mut outer { mut inner { mut { 1 } } }";
    assert_eq!(
        sexp(source),
        "(Signature increment : (ArrowType (AppType (NameType Local) (NameType heap) (NameType Counter)) -> (EffectAnnot { (Row (LocalRow mut (NameType heap))) }) (NameType Unit)))\n\
         (LetDecl let (VarPat f) = (Block (MutExpr mut outer { (Block (MutExpr mut inner { (Block (MutExpr mut { (Block (Literal 1)) })) })) })))"
    );
    let parsed = parse_str(source);
    assert_eq!(parsed.tree.text(source), source);
    let regions: Vec<_> = parsed
        .tree
        .tokens()
        .into_iter()
        .filter(|t| t.text(source) == "heap")
        .map(|t| (t.start, t.end))
        .collect();
    assert_eq!(regions, [(18, 22), (38, 42)]);
    assert!(
        sexp("f : A -> B ->{} C ->{local s} D")
            .contains("(Row (AppType (NameType local) (NameType s)))")
    );
    assert!(sexp("let f = use_it mut s { 42 }").contains("(AppExpr (NameExpr use_it) (MutExpr"));
}

#[test]
fn local_state_is_an_element_of_a_row_of_services() {
    for (source, row) in [
        (
            "f : A ->{mut s; E} B",
            "(EffectAnnot { (Row (LocalRow mut (NameType s))) ; (Row (NameType E)) })",
        ),
        (
            "f : A ->{Console, mut s | r; E} B",
            "(EffectAnnot { (Row (NameType Console) , (LocalRow mut (NameType s)) (RowTail | (NameType r))) ; (Row (NameType E)) })",
        ),
        (
            "f : Eff {mut s, Async} {E} B",
            "(RowType { (LocalRow mut (NameType s)) , (NameType Async) })",
        ),
    ] {
        let ast = sexp(source);
        assert!(ast.contains(row), "{source}: {ast}");
    }
    // a row of errors holds no local state, and a record field keeps its mode
    assert_eq!(parse_str("f : A ->{; mut s} B").diagnostics.len(), 1);
    assert!(sexp("f : { mut value : Int } -> Int").contains("RecordType"));
}

#[test]
fn malformed_local_state_syntax_preserves_the_next_declaration() {
    for (bad, token) in [
        ("f : A ->{mut} B", "}"),
        ("f : A ->{mut Upper} B", "Upper"),
        ("f : A ->{mut s t} B", "t"),
        ("let f = mut Upper { 1 }", "Upper"),
    ] {
        let source = format!("{bad}\nlet next = 7");
        let p = parse_str(&source);
        assert_eq!(p.diagnostics.len(), 1, "{source}: {:?}", p.diagnostics);
        assert_eq!(
            &source[p.diagnostics[0]
                .span
                .expect("unexpected token span")
                .range()],
            token
        );
        let ast = super::tests::sexp_of(&p.tree, &source);
        assert!(
            ast.ends_with("(LetDecl let (VarPat next) = (Block (Literal 7)))"),
            "{ast}"
        );
    }
}

#[test]
fn an_unclosed_local_state_annotation_leaves_the_following_signature_intact() {
    for incomplete in ["mut", "mut s"] {
        for prefix in ["", "let outer () =\n  "] {
            let indent = if prefix.is_empty() { "" } else { "  " };
            let source =
                format!("{prefix}f : A ->{{{incomplete}\n{indent}next : Int\n{indent}let next = 7");
            let p = parse_str(&source);
            assert_eq!(p.diagnostics.len(), 1, "{source}: {:?}", p.diagnostics);
            let ast = super::tests::sexp_of(&p.tree, &source);
            assert!(ast.contains("(Signature next : (NameType Int))"), "{ast}");
        }
    }
}
