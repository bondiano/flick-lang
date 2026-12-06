//! Unit tests for the model's recursion admission check on higher-order
//! bodies, covering predecessors, `Symbol.Uncons` vs forged rests, local
//! aliases (`Size::Itself`), callbacks, lambdas, and growing accumulators.

use std::rc::Rc;

use flick_core::types::{
    self as fc,
    lang::{self, Lang},
};

use super::admits;
use crate::syntax::Path;
use crate::translate::types::index::INDEX;
use crate::type_let::{Body, Expr, Lam, Pat};
use crate::types::Type;

fn own(name: &str) -> Path {
    Path::new("App.TypeRec", name)
}

fn lang_path(item: Lang) -> Path {
    let item = lang::item(item);
    Path::new(&item.module, &item.name)
}

fn var(i: u32) -> Expr {
    Expr::Var(i)
}

fn call(path: Path, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter()
        .fold(Expr::Let(path), |f, a| Expr::App(Box::new(f), Box::new(a)))
}

fn zero() -> Expr {
    Expr::Ty(Type::con(INDEX, "Nil"), Vec::new())
}

fn some_rest(name: &str, subject: Expr) -> Body {
    Body {
        params: vec![Pat::Var],
        expr: Expr::Match(
            Box::new(subject),
            vec![
                (Pat::Con(lang_path(Lang::RowNone), Vec::new()), zero()),
                (
                    Pat::Con(
                        lang_path(Lang::RowSome),
                        vec![Pat::Tuple(vec![Pat::Var, Pat::Var])],
                    ),
                    call(own(name), [var(0)]),
                ),
            ],
        ),
    }
}

fn count_down(name: &str, args: Vec<Expr>) -> Body {
    Body {
        params: vec![Pat::Var],
        expr: Expr::Match(
            Box::new(var(0)),
            vec![
                (Pat::Zero, zero()),
                (Pat::Succ(Box::new(Pat::Var)), call(own(name), args)),
            ],
        ),
    }
}

#[test]
fn a_call_on_the_predecessor_is_admitted() {
    assert!(admits(&count_down("Count", vec![var(0)]), &own("Count")));
}

#[test]
fn a_call_on_the_same_parameter_is_refused() {
    let looping = Body {
        params: vec![Pat::Var],
        expr: call(own("Loop"), [var(0)]),
    };
    assert!(!admits(&looping, &own("Loop")));
    assert!(!admits(&count_down("Count", vec![var(1)]), &own("Count")));
}

#[test]
fn local_alias_of_self_is_tracked_for_descent_and_escape() {
    // `let again = Again in again n` — refused because `n` does not shrink.
    let same_arg = Body {
        params: vec![Pat::Var],
        expr: Expr::Local(
            Pat::Var,
            Box::new(Expr::Let(own("Again"))),
            Box::new(Expr::App(Box::new(var(0)), Box::new(var(1)))),
        ),
    };
    assert!(!admits(&same_arg, &own("Again")));

    // `let step = Count in match n with | 0 -> [] | Succ m -> step m` — admitted!
    let shrinking = Body {
        params: vec![Pat::Var],
        expr: Expr::Local(
            Pat::Var,
            Box::new(Expr::Let(own("Count"))),
            Box::new(Expr::Match(
                Box::new(var(1)),
                vec![
                    (Pat::Zero, zero()),
                    (
                        Pat::Succ(Box::new(Pat::Var)),
                        Expr::App(Box::new(var(1)), Box::new(var(0))),
                    ),
                ],
            )),
        ),
    };
    assert!(admits(&shrinking, &own("Count")));

    // `let step = Count in step` — escapes unsaturated!
    let escaping = Body {
        params: vec![Pat::Var],
        expr: Expr::Local(
            Pat::Var,
            Box::new(Expr::Let(own("Count"))),
            Box::new(var(0)),
        ),
    };
    assert!(!admits(&escaping, &own("Count")));
}

#[test]
fn the_rest_of_symbol_uncons_is_smaller_and_a_forged_rest_is_not() {
    let uncons = Expr::App(
        Box::new(Expr::Builtin(fc::Builtin::Row(Lang::SymbolUncons))),
        Box::new(var(0)),
    );
    assert!(admits(&some_rest("Chars", uncons), &own("Chars")));
    let forged = call(own("Forge"), [var(0)]);
    assert!(!admits(&some_rest("Forged", forged), &own("Forged")));
    // Even a user `type let` named `Symbol.Uncons` is not the builtin lang item.
    let user_uncons = call(Path::new("Symbol", "Uncons"), [var(0)]);
    assert!(!admits(&some_rest("Chars", user_uncons), &own("Chars")));
}

#[test]
fn the_function_passed_on_inside_itself_is_refused() {
    let hidden = Body {
        params: vec![Pat::Var],
        expr: call(own("Apply"), [Expr::Let(own("Hidden")), var(0)]),
    };
    assert!(!admits(&hidden, &own("Hidden")));
}

#[test]
fn or_patterns_and_lambdas_preserve_de_bruijn_indices() {
    let body = Body {
        params: vec![Pat::Var],
        expr: Expr::Match(
            Box::new(var(0)),
            vec![
                (
                    Pat::Or(vec![Pat::Zero, Pat::Lit(Type::con(INDEX, "1"))]),
                    zero(),
                ),
                (
                    Pat::Succ(Box::new(Pat::Var)),
                    // `fun _ -> Count m`: inside `Lam`, `_` is var(0) and `m` is var(1)
                    Expr::App(
                        Box::new(Expr::Lam(Rc::new(Lam {
                            pat: Pat::Var,
                            body: call(own("Count"), [var(1)]),
                        }))),
                        Box::new(zero()),
                    ),
                ),
            ],
        ),
    };
    assert!(admits(&body, &own("Count")));
}

#[test]
fn a_fold_may_grow_its_accumulator() {
    let fold = Body {
        params: vec![Pat::Var, Pat::Var, Pat::Var],
        expr: Expr::Match(
            Box::new(var(0)),
            vec![
                (Pat::Con(Path::new(INDEX, "Nil"), Vec::new()), var(1)),
                (
                    Pat::Con(Path::new(INDEX, "Cons"), vec![Pat::Var, Pat::Var]),
                    call(
                        own("FoldLeft"),
                        [
                            var(4),
                            Expr::App(
                                Box::new(Expr::App(Box::new(var(4)), Box::new(var(3)))),
                                Box::new(var(1)),
                            ),
                            var(0),
                        ],
                    ),
                ),
            ],
        ),
    };
    assert!(admits(&fold, &own("FoldLeft")));
}
