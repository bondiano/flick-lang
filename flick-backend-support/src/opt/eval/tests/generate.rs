//! `Generate`, `Each` and `Yield` in the machine: what it collects, and where
//! it stops instead.

use flick_ir::{Arith, BinOp, Expr, ExprKind, Lit, Num, Pat};

use super::{app, bin, ex, int, lam, local};
use crate::Known;
use crate::opt::eval::{
    DefTable, DictEnv, Env, EvalBudget, EvalConfig, EvalOutcome, NoPrimitives, StopReason, Value,
    evaluate,
};

fn each(pat: Pat, source: Expr, body: Expr) -> Expr {
    ex(ExprKind::Each {
        stop: None,
        pat,
        binder_types: Vec::new(),
        source: Box::new(source),
        body: Box::new(body),
    })
}

fn generate(body: Expr, strict: bool) -> Expr {
    ex(ExprKind::Generate {
        body: Box::new(body),
        strict,
        sync: false,
        limit: None,
    })
}

fn yield_of(value: Expr) -> Expr {
    ex(ExprKind::Yield(Box::new(value)))
}

fn list(items: &[i32]) -> Expr {
    ex(ExprKind::List(items.iter().map(|&n| int(n)).collect()))
}

/// The `Int`s of the list `expr` evaluates to, or why the machine stopped.
fn run(expr: &Expr) -> Result<Vec<i32>, StopReason> {
    let table = Vec::new();
    let known = Known::of(&table);
    let defs = DefTable::default();
    let mut budget = EvalBudget::new(&EvalConfig::default(), 20_000);
    match evaluate(
        expr,
        &defs,
        Env::default(),
        DictEnv::default(),
        &known,
        &NoPrimitives,
        &mut budget,
    ) {
        EvalOutcome::Known(Value::List(items)) => Ok(items
            .iter()
            .map(|v| match v {
                Value::Int(n) => *n,
                other => panic!("not an Int: {other:?}"),
            })
            .collect()),
        EvalOutcome::Known(other) => panic!("not a list: {other:?}"),
        EvalOutcome::Stopped(reason) => Err(reason),
    }
}

#[test]
fn a_strict_generate_collects_what_its_clauses_yield_in_order() {
    let pairs = generate(
        each(
            Pat::Bind("x".into()),
            list(&[1, 2]),
            each(
                Pat::Bind("y".into()),
                list(&[10, 20]),
                yield_of(bin(
                    BinOp::Arith(Arith::Add, Num::Int),
                    local("x"),
                    local("y"),
                )),
            ),
        ),
        true,
    );
    assert_eq!(run(&pairs), Ok(vec![11, 21, 12, 22]));
    let literal = generate(
        each(Pat::Lit(Lit::Int(2)), list(&[1, 2, 3, 2]), yield_of(int(7))),
        true,
    );
    assert_eq!(run(&literal), Ok(vec![7, 7]));
}

#[test]
fn a_yield_outside_its_generate_or_a_lazy_generate_stops() {
    let bare = yield_of(int(1));
    assert_eq!(run(&bare), Err(StopReason::UnknownOp));
    // the `Generate` around the call is not the one of the function's body
    let escaping = generate(app(lam(&["v"], yield_of(local("v"))), int(1)), true);
    assert_eq!(run(&escaping), Err(StopReason::UnknownOp));
    let lazy = generate(
        each(Pat::Bind("x".into()), list(&[1]), yield_of(local("x"))),
        false,
    );
    assert_eq!(run(&lazy), Err(StopReason::UnsafeContext));
}
