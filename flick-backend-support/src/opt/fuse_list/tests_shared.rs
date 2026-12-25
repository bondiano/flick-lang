//! Which passes run the two folds of a shared list in one loop (#2478).

use super::tests::{
    app, bool_ty, global, has_global, has_loop, int_lit, int_ty, lam1, lang_table, list_int_ty,
    local, span,
};
use super::{FuseMode, fuse_with};
use crate::Known;
use crate::ir::{Expr, ExprKind, Lit, Pat, Stmt};

/// `let ys = List.map (fun x -> x) source; (List.length ys, List.count_by (fun x -> true) ys)`.
fn length_and_count(source: Expr) -> Expr {
    let call = |f, arg, ty| app(f, arg, Some(ty));
    let ys = || local("ys", Some(list_int_ty()));
    let same = lam1("x", local("x", Some(int_ty())));
    let always = Expr::with_ty(ExprKind::Lit(Lit::Bool(true)), span(), Some(bool_ty()));
    let map = app(global("List", "map"), same, None);
    let count_by = app(global("List.Search", "count_by"), lam1("x", always), None);
    let folds = ExprKind::Tuple(vec![
        call(global("List.Core", "length"), ys(), int_ty()),
        call(count_by, ys(), int_ty()),
    ]);
    let mapped = Stmt::let_bind(Pat::Bind("ys".to_owned()), call(map, source, list_int_ty()));
    let result = Box::new(Expr::new(folds, span()));
    Expr::new(ExprKind::Block(vec![mapped], result), span())
}

fn one_loop(source: Expr, mode: FuseMode) -> bool {
    let table = lang_table();
    let mut program = length_and_count(source);
    let changed = fuse_with(&mut program, &mut 0, &Known::of(&table), mode);
    let built = has_global(&program, "List", "map");
    assert_eq!(changed, !built, "{program:?}");
    assert_eq!(changed, has_loop(&program), "{program:?}");
    changed
}

#[test]
fn a_release_pass_shares_the_loop_and_the_debug_lowering_builds_the_list() {
    let xs = || local("xs", Some(list_int_ty()));
    assert!(one_loop(xs(), FuseMode::All));
    assert!(one_loop(xs(), FuseMode::DeferKnownLists));
    assert!(!one_loop(xs(), FuseMode::MultiStepRange));
}

#[test]
fn a_list_known_at_compile_time_waits_for_its_evaluation() {
    let known = || {
        let items = vec![int_lit(50), int_lit(51), int_lit(-2)];
        Expr::with_ty(ExprKind::List(items), span(), Some(list_int_ty()))
    };
    assert!(!one_loop(known(), FuseMode::DeferKnownLists));
    assert!(one_loop(known(), FuseMode::All));
}
