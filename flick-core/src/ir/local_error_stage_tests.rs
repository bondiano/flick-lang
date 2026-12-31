//! A function of a `mut` block runs at once while its body leaves no error,
//! and through the runtime when it may leave one.

use flick_ir::{Expr, ExprKind, Stage, Stmt};

use super::lower_text;
use super::typed_ir_more_tests::find_body;

/// The stages of the local functions in `expr`, in order.
fn stages(expr: &Expr, out: &mut Vec<Stage>) {
    if let ExprKind::Block(stmts, _) = &expr.kind {
        for stmt in stmts {
            if let Stmt::Fun { value, .. } = stmt
                && let ExprKind::Lambda { params, .. } = &value.kind
            {
                out.extend(params.last().map(|p| p.stage));
            }
        }
    }
    expr.each_child(&mut |child| stages(child, out));
}

/// The stage of `add`, whose last expression is `last`.
fn stage_of(last: &str) -> Vec<Stage> {
    let source = format!(
        r"module App exposing (..)

type error Full = Full Int

type error Empty = Empty

type alias Counter = {{ mut value : Int }}

take : Int ->{{; Full, Empty}} Int
let take n = if n > 3 then Fail.fail (Full n) else Fail.fail Empty

total : Int ->{{; Full, Empty}} Int
let total n = mut {{
  let c : Local s Counter = {{ value = 0 }}
  let add m =
    c.value = c.value + m
    {last}
  add n + add n
}}
"
    );
    let module = lower_text("App", &source).expect("lowers");
    let mut found = Vec::new();
    stages(find_body(&module, "total"), &mut found);
    found
}

#[test]
fn a_local_function_that_handles_its_errors_by_name_runs_at_once() {
    for last in [
        "m",
        "try take m with | _ -> 0",
        "try take m with | Full k -> k | Empty -> 0",
        "take m catch | Full k -> k | Empty -> 0",
        "scope { m }",
    ] {
        assert_eq!(stage_of(last), [Stage::Sync], "{last}");
    }
}

#[test]
fn a_local_function_that_leaves_an_error_runs_on_the_runtime() {
    for last in [
        "take m",
        "try take m with | Full k -> k",
        "try take m with | Full k when k > 5 -> k | Empty -> 0",
        "take m catch | Empty -> 0",
        "scope { take m }",
    ] {
        assert_eq!(stage_of(last), [Stage::Runtime], "{last}");
    }
}
