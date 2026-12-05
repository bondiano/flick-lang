//! The model's recursion check on bodies written in its own terms, one for
//! each case flick-core admits or refuses in `tests/check/*/types/type_rec.fl`.

use flick_core::types::lang::{self, Lang};

use super::admits;
use crate::syntax::Path;
use crate::translate::types::index::INDEX;
use crate::type_let::{Body, Expr, Pat};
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

fn zero() -> Expr {
    Expr::Ty(Type::con(INDEX, "Nil"), Vec::new())
}

/// `match <subject> with | None -> [] | Some (c, rest) -> F rest`, with
/// `rest` the innermost name of the second arm.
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
                    Expr::Call(own(name), vec![var(0)]),
                ),
            ],
        ),
    }
}

/// `match n with | 0 -> 0 | Succ m -> F <args>`, `m` innermost.
fn count_down(name: &str, args: Vec<Expr>) -> Body {
    Body {
        params: vec![Pat::Var],
        expr: Expr::Match(
            Box::new(var(0)),
            vec![
                (Pat::Zero, zero()),
                (Pat::Succ(Box::new(Pat::Var)), Expr::Call(own(name), args)),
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
        expr: Expr::Call(own("Loop"), vec![var(0)]),
    };
    assert!(!admits(&looping, &own("Loop")));
    // `m` is index 0 there, the parameter `n` index 1
    assert!(!admits(&count_down("Count", vec![var(1)]), &own("Count")));
}

#[test]
fn the_rest_of_symbol_uncons_is_smaller_and_a_forged_rest_is_not() {
    let uncons = Expr::Call(lang_path(Lang::SymbolUncons), vec![var(0)]);
    assert!(admits(&some_rest("Chars", uncons), &own("Chars")));
    let forged = Expr::Call(own("Forge"), vec![var(0)]);
    assert!(!admits(&some_rest("Forged", forged), &own("Forged")));
}

#[test]
fn the_function_passed_on_inside_itself_is_refused() {
    let hidden = Body {
        params: vec![Pat::Var],
        expr: Expr::Call(
            own("Apply"),
            vec![Expr::Call(own("Hidden"), Vec::new()), var(0)],
        ),
    };
    assert!(!admits(&hidden, &own("Hidden")));
}

#[test]
fn a_fold_may_grow_its_accumulator() {
    // FoldLeft step acc xs: `match xs with [] -> acc | [x, ...rest] -> …`
    let fold = Body {
        params: vec![Pat::Var, Pat::Var, Pat::Var],
        expr: Expr::Match(
            Box::new(var(0)),
            vec![
                (Pat::Con(Path::new(INDEX, "Nil"), Vec::new()), var(1)),
                (
                    Pat::Con(Path::new(INDEX, "Cons"), vec![Pat::Var, Pat::Var]),
                    // step, acc, xs, x, rest: rest 0, x 1, xs 2, acc 3, step 4
                    Expr::Call(
                        own("FoldLeft"),
                        vec![
                            var(4),
                            Expr::Apply(Box::new(var(4)), vec![var(3), var(1)]),
                            var(0),
                        ],
                    ),
                ),
            ],
        ),
    };
    assert!(admits(&fold, &own("FoldLeft")));
}
