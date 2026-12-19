//! Regression tests for contextual keywords, lookahead boundaries, and
//! non-ASCII char layout widths.

use super::tests::{errors, sexp};

#[test]
fn contextual_while_stops_at_enclosing_constructs_and_allows_braced_conditions() {
    for text in [
        "let f while = for x <- while do ()\n",
        "let f while = for x <- while a do ()\n",
        "let f while = while <| do { Some 1 }\n",
        "let f while = while x == do { Some 1 }\n",
        "let f while = while x <| do { Some 1 }\n",
        "let f while = for x <- while yield do { Some x }\n",
        "let f while where require while = do { Some 1 }\n",
        "let f while = unpack while as K in do { Some K.x }\n",
        "let f while xs = while <| for x <- xs do ()\n",
    ] {
        let tree = sexp(text);
        assert!(!tree.contains("WhileExpr"), "{text}: {tree}");
    }
    assert!(sexp("let f check = while check { x = 1 } do { break }\n").contains("RecordExpr"));
    assert!(sexp("let f r = while r == { x = 1 } do { break }\n").contains("RecordExpr"));
    assert!(
        sexp("let f () = while result { true } == Ok true do { break }\n").contains("ResultExpr")
    );
}

#[test]
fn contextual_and_do_loop_variant_of_and_erased_stay_scoped() {
    // `and` stops application only for a genuine `do` parallel binding group
    for src in [
        "let f g and xs = if g and then for y <- xs yield y else for y <- xs yield y\n",
        "let f g and xs = g and |> fun _ -> for y <- xs yield y\n",
        "let f g and xs = do { x <- g and |> fun _ -> for y <- xs yield y; pure x }\n",
    ] {
        let tree = sexp(src);
        assert!(
            tree.contains("(AppExpr (NameExpr g) (NameExpr and))"),
            "{src}: {tree}"
        );
    }

    // `do` does not confuse an inline `for x <- xs` arrow with a `BindStmt`
    for (src, start) in [
        (
            "let f xs = do {\n  for x <- xs do ()\n  pure ()\n}\n",
            "(DoExpr do { (Block (ForExpr",
        ),
        (
            "let f xs = do {\n  Some <| for x <- xs yield x\n}\n",
            "(DoExpr do { (Block (BinExpr (NameExpr Some) <| (ForExpr",
        ),
        (
            "let f c xs = do {\n  if c then Some <| for x <- xs yield x else None\n}\n",
            "(DoExpr do { (Block (IfExpr if (NameExpr c) then (Block (BinExpr (NameExpr Some) <| (ForExpr",
        ),
    ] {
        let tree = sexp(src);
        assert!(tree.contains(start), "{src}: {tree}");
    }

    // `provide loop { ... }` treats `loop` as the provider expression, not `LoopExpr`
    for src in [
        "let f loop = provide loop { 1 }\n",
        "let f a loop = provide a, loop { 1 }\n",
    ] {
        let tree = sexp(src);
        assert!(!tree.contains("LoopExpr"), "{src}: {tree}");
        assert!(tree.contains("(NameExpr loop)"), "{src}: {tree}");
    }

    // Type parameter `of` stays valid as the first constructor field, while
    // undeclared `Circle of Float` still reports the OCaml migration error.
    for src in [
        "type Box of = Box of\n",
        "type Pair of a = Pair of a\n",
        "type Ex = forall of. Ex of Int\n",
        "kind K of = C of\n",
        "type error E of = E of\n",
    ] {
        assert_eq!(errors(src), Vec::<String>::new(), "{src}");
        assert!(sexp(src).contains("(NameType of)"), "{src}: {}", sexp(src));
    }
    assert_eq!(errors("type T = Some of a\n"), ["FLICK-S010 of"]);

    // Non-ASCII char literals advance layout column by characters, not UTF-8 bytes.
    let char_layout =
        "type let F x = match x with\n  | '🦌' -> { a : Int\n             b : Int }\n";
    assert_eq!(errors(char_layout), Vec::<String>::new());

    // `erased` starts an `ErasedType` only when `->` follows at the same delimiter depth.
    assert!(sexp("f : erased (NonEmptyEvidence s) -> Int\n").contains("ErasedType"));
    assert!(sexp("f : erased (NonEmptyEvidence s) ->{Console} Int\n").contains("ErasedType"));
    for src in [
        "f : Int -> erased Int\n",
        "f : Option (erased (NonEmptyEvidence Present))\n",
        "f : (erased Int, Bool) -> Int\n",
        "f : erased (A -> B)\n",
        "type module S = Base with type T = erased Int and type U = A -> B\n",
    ] {
        let tree = sexp(src);
        assert!(!tree.contains("ErasedType"), "{src}: {tree}");
        assert!(tree.contains("(AppType (NameType erased)"), "{src}: {tree}");
    }
}
