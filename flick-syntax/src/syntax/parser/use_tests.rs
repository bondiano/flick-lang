use super::tests::{errors, parse_str, sexp};
use crate::syntax::cst::Node;

/// The `UseStmt` of the first declaration, as `sexp` shows it.
fn use_stmt(src: &str) -> String {
    let tree = sexp(src);
    let start = tree
        .find("(UseStmt")
        .unwrap_or_else(|| panic!("no use in {tree}"));
    tree[start..].to_owned()
}

#[test]
fn use_takes_the_rest_of_its_block() {
    let src = "let f r =\n  use c <- ScopedRef.use r\n  let n = 1\n  ping c n\n";
    assert_eq!(errors(src), Vec::<String>::new());
    assert_eq!(
        use_stmt(src),
        "(UseStmt use (VarPat c) <- (AppExpr (NameExpr ScopedRef . use) (NameExpr r)) \
         (Block (LetDecl let (VarPat n) = (Block (Literal 1))) \
         (AppExpr (NameExpr ping) (NameExpr c) (NameExpr n))))))",
        "the use, then the block and the `let` around it"
    );
}

#[test]
fn use_binds_zero_or_more_atom_patterns() {
    let none = "let f g =\n  use <- g\n  1\n";
    assert_eq!(errors(none), Vec::<String>::new());
    assert!(
        use_stmt(none).starts_with("(UseStmt use <- (NameExpr g) (Block (Literal 1)))"),
        "{}",
        sexp(none)
    );
    let two = "let f g =\n  use a b <- g\n  a + b\n";
    assert_eq!(errors(two), Vec::<String>::new());
    assert!(
        use_stmt(two).starts_with("(UseStmt use (VarPat a) (VarPat b) <- (NameExpr g) (Block"),
        "{}",
        sexp(two)
    );
    let tuple = "let f g =\n  use (a, b) <- g\n  a + b\n";
    assert_eq!(errors(tuple), Vec::<String>::new());
    assert!(
        use_stmt(tuple).starts_with(
            "(UseStmt use (TuplePat ( (VarPat a) , (VarPat b) )) <- (NameExpr g) (Block"
        ),
        "{}",
        sexp(tuple)
    );
}

#[test]
fn a_use_in_the_rest_nests_and_braces_separate_with_semicolons() {
    let nested = "let f g h =\n  use a <- g\n  use b <- h a\n  a + b\n";
    assert_eq!(errors(nested), Vec::<String>::new());
    assert!(
        use_stmt(nested).starts_with(
            "(UseStmt use (VarPat a) <- (NameExpr g) (Block (UseStmt use (VarPat b) <- \
             (AppExpr (NameExpr h) (NameExpr a)) (Block (BinExpr"
        ),
        "{}",
        sexp(nested)
    );
    let braces = "let f g = task { use x <- g; x + 1 }\n";
    assert_eq!(errors(braces), Vec::<String>::new());
    assert!(
        use_stmt(braces).starts_with("(UseStmt use (VarPat x) <- (NameExpr g) (Block ; (BinExpr"),
        "{}",
        sexp(braces)
    );
    // the statements before it stay the block's own
    let after = "let f g =\n  let y = 1\n  use x <- g\n  x + y\n";
    assert!(
        sexp(after).contains("(Block (LetDecl let (VarPat y) = (Block (Literal 1))) (UseStmt"),
        "{}",
        sexp(after)
    );
}

#[test]
fn use_stays_an_ordinary_name_without_an_arrow() {
    for src in [
        "let f x =\n  let use = 1\n  use\n",
        "let f x =\n  use x\n  x\n",
        "let f r = Resource.use r (fun c -> c)\n",
        "let f use = use + 1\n",
        "let f m =\n  do {\n    x <- m\n    use x\n  }\n",
        "let f use xs =\n  use <| for x <- xs yield x\n",
        "let f use xs =\n  use == for x <- xs yield x\n",
        "let f use xs =\n  use |> fun _ -> for x <- xs yield x\n",
    ] {
        assert_eq!(errors(src), Vec::<String>::new(), "{src}");
        assert!(!sexp(src).contains("UseStmt"), "{}", sexp(src));
    }
    assert!(
        sexp("let f x =\n  use x\n  x\n").contains("(AppExpr (NameExpr use) (NameExpr x))"),
        "{}",
        sexp("let f x =\n  use x\n  x\n")
    );
}

#[test]
fn the_patterns_of_a_use_bind_each_name_once() {
    assert_eq!(
        errors("let f g =\n  use x (x, y) <- g\n  y\n"),
        ["FLICK-S012 x"]
    );
}

#[test]
fn use_needs_statements_after_it() {
    assert_eq!(
        errors("let f r =\n  use c <- g r\n"),
        ["FLICK-S030 use c <- g r"]
    );
    assert_eq!(
        errors("let f r = task { use c <- g r }\n"),
        ["FLICK-S030 use c <- g r"]
    );
    // a body on the line of its `=` is one statement
    assert_eq!(
        errors("let f r = use c <- g r\nlet h = 1\n"),
        ["FLICK-S030 use c <- g r"]
    );
}

#[test]
fn use_is_rejected_where_arrows_bind_monadically() {
    assert_eq!(
        errors("let f m =\n  do {\n    use x <- m\n    pure x\n  }\n"),
        ["FLICK-S031 use x <- m"]
    );
    assert_eq!(
        errors("let f m =\n  do {\n    use <- m\n    pure 1\n  }\n"),
        ["FLICK-S031 use <- m"]
    );
    assert_eq!(
        errors("let f xs =\n  for {\n    use x <- xs\n  } yield x\n"),
        ["FLICK-S031 use x <- xs"]
    );
    // the statements after it are the `do` block's own
    let src = "let f m =\n  do {\n    use x <- m\n    pure 1\n  }\n";
    let parsed = parse_str(src);
    let tree = super::tests::sexp_of(&parsed.tree, src);
    assert!(!tree.contains("UseStmt"), "{tree}");
    assert!(
        tree.contains("(AppExpr (NameExpr pure) (Literal 1))"),
        "{tree}"
    );
}

#[test]
fn a_malformed_use_leaves_the_next_declaration_parseable() {
    let commas = "let f g =\n  use a, b <- g\n  a\n\nlet h = 1\n";
    assert_eq!(errors(commas), ["FLICK-S007 ,"]);
    let parsed = parse_str(commas);
    let tree = super::tests::sexp_of(&parsed.tree, commas);
    assert!(
        tree.contains("\n(LetDecl let (VarPat h) = (Block (Literal 1)))"),
        "{tree}"
    );
    let missing = "let f g =\n  use a <-\n  a\n\nlet h = 1\n";
    assert_eq!(errors(missing).len(), 1, "{:?}", errors(missing));
    let parsed = parse_str(missing);
    let tree = super::tests::sexp_of(&parsed.tree, missing);
    assert!(
        tree.contains("\n(LetDecl let (VarPat h) = (Block (Literal 1)))"),
        "{tree}"
    );
}

#[test]
fn the_tree_of_a_use_is_lossless() {
    let src = "let f g =\n  use a b <- g // binds\n  // the rest\n  a + b\n";
    let parsed = parse_str(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    assert_eq!(parsed.tree.text(src), src);
}

#[test]
fn uses_past_the_depth_limit_nest_no_deeper() {
    fn depth(node: &Node) -> u32 {
        1 + node.nodes().map(depth).max().unwrap_or(0)
    }
    let src = format!(
        "let f g =\n{}  1\nlet h = 2\n",
        "  use x <- g\n".repeat(1000)
    );
    let parsed = parse_str(&src);
    assert!(depth(&parsed.tree) <= 2 * super::MAX_DEPTH + 16);
    assert_eq!(parsed.tree.text(&src), src);
    let found = errors(&src);
    assert_eq!(found, ["FLICK-S007 use"], "{found:?}");
    assert!(
        super::tests::sexp_of(&parsed.tree, &src)
            .contains("\n(LetDecl let (VarPat h) = (Block (Literal 2)))"),
        "the next declaration parses"
    );
}
