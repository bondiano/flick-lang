//! Unit tests for explicit-frame higher-order `List` combinator evaluation (#808).

use flick_ir::{Arith, BinOp, Expr, ExprKind, LangItem, Lit, Namespace, Num};

use super::super::{DictValue, ListCombinator, PrimitiveEval, PrimitiveOutcome};
use super::{
    DefTable, DictEnv, Env, EvalBudget, EvalConfig, EvalOutcome, Known, StopReason, Value, app,
    ctor, evaluate, ex, global, int, lam, local,
};

struct CombPrims;

impl PrimitiveEval for CombPrims {
    fn arity(&self, module: &str, name: &str, _lang: &Known<'_>) -> Option<usize> {
        match (module, name) {
            ("List", "map")
            | ("List.Core", "map_indexed" | "filter" | "filter_map" | "flat_map" | "any" | "all") => {
                Some(2)
            }
            ("List.Core", "fold_left" | "fold_right") => Some(3),
            _ => None,
        }
    }

    fn eval<'a>(
        &self,
        _module: &str,
        _name: &str,
        _dicts: &[DictValue<'a>],
        _args: &[Value<'a>],
        _lang: &Known<'_>,
        _budget: &mut EvalBudget,
    ) -> PrimitiveOutcome<'a> {
        PrimitiveOutcome::Stop(StopReason::UnknownOp)
    }

    fn list_combinator(
        &self,
        module: &str,
        name: &str,
        _lang: &Known<'_>,
    ) -> Option<ListCombinator> {
        match (module, name) {
            ("List", "map") => Some(ListCombinator::Map),
            ("List.Core", "map_indexed") => Some(ListCombinator::MapIndexed),
            ("List.Core", "filter") => Some(ListCombinator::Filter),
            ("List.Core", "filter_map") => Some(ListCombinator::FilterMap),
            ("List.Core", "flat_map") => Some(ListCombinator::FlatMap),
            ("List.Core", "fold_left") => Some(ListCombinator::FoldLeft),
            ("List.Core", "fold_right") => Some(ListCombinator::FoldRight),
            ("List.Core", "any") => Some(ListCombinator::Any),
            ("List.Core", "all") => Some(ListCombinator::All),
            _ => None,
        }
    }
}

fn lang_table() -> Vec<LangItem> {
    vec![
        LangItem {
            lang: "some".to_owned(),
            module: "Prelude".to_owned(),
            namespace: Namespace::Value,
            name: "Some".to_owned(),
            package: None,
        },
        LangItem {
            lang: "none".to_owned(),
            module: "Prelude".to_owned(),
            namespace: Namespace::Value,
            name: "None".to_owned(),
            package: None,
        },
    ]
}

fn list_ints(vals: &[i32]) -> Expr {
    ex(ExprKind::List(vals.iter().copied().map(int).collect()))
}

fn bin_add(a: Expr, b: Expr) -> Expr {
    ex(ExprKind::Binary(
        BinOp::Arith(Arith::Add, Num::Int),
        Box::new(a),
        Box::new(b),
    ))
}

fn bin_sub(a: Expr, b: Expr) -> Expr {
    ex(ExprKind::Binary(
        BinOp::Arith(Arith::Sub, Num::Int),
        Box::new(a),
        Box::new(b),
    ))
}

fn run_eval<'a>(
    expr: &'a Expr,
    defs: &'a DefTable,
    known: &'a Known<'a>,
    config: &EvalConfig,
) -> EvalOutcome<'a> {
    let mut budget = EvalBudget::new(config, config.max_module_steps);
    evaluate(
        expr,
        defs,
        Env::default(),
        DictEnv::default(),
        known,
        &CombPrims,
        &mut budget,
    )
}

fn unwrap_int_list(outcome: EvalOutcome<'_>) -> Vec<i32> {
    match outcome {
        EvalOutcome::Known(Value::List(items)) => items
            .iter()
            .map(|v| match v {
                Value::Int(n) => *n,
                other => panic!("expected Int, got {other:?}"),
            })
            .collect(),
        other => panic!("expected Known(List), got {other:?}"),
    }
}

#[test]
fn map_indexed_filter_map_flat_map_and_fold_order() {
    let cfg = EvalConfig::default();
    let table = lang_table();
    let known = Known::of(&table);
    let defs = DefTable::default();

    // map_indexed (\i x -> i * 10 + x) [1, 2, 3] == [1, 12, 23]
    let map_idx = app(
        app(
            global("List.Core", "map_indexed"),
            lam(
                &["i", "x"],
                bin_add(
                    ex(ExprKind::Binary(
                        BinOp::Arith(Arith::Mul, Num::Int),
                        Box::new(local("i")),
                        Box::new(int(10)),
                    )),
                    local("x"),
                ),
            ),
        ),
        list_ints(&[1, 2, 3]),
    );
    assert_eq!(
        unwrap_int_list(run_eval(&map_idx, &defs, &known, &cfg)),
        vec![1, 12, 23]
    );

    // filter_map (\x -> if x > 1 then Some (x + 10) else None) [1, 2, 3] == [12, 13]
    let some_c = ctor("Prelude", "Option", "Some", 1);
    let none_c = ctor("Prelude", "Option", "None", 0);
    let f_map = app(
        app(
            global("List.Core", "filter_map"),
            lam(
                &["x"],
                ex(ExprKind::If(
                    Box::new(ex(ExprKind::Binary(
                        BinOp::Gt,
                        Box::new(local("x")),
                        Box::new(int(1)),
                    ))),
                    Box::new(app(ex(ExprKind::Con(some_c)), bin_add(local("x"), int(10)))),
                    Box::new(ex(ExprKind::Con(none_c))),
                )),
            ),
        ),
        list_ints(&[1, 2, 3]),
    );
    assert_eq!(
        unwrap_int_list(run_eval(&f_map, &defs, &known, &cfg)),
        vec![12, 13]
    );

    // flat_map (\x -> [x, x + 10]) [1, 2] == [1, 11, 2, 12]
    let flat = app(
        app(
            global("List.Core", "flat_map"),
            lam(
                &["x"],
                ex(ExprKind::List(vec![
                    local("x"),
                    bin_add(local("x"), int(10)),
                ])),
            ),
        ),
        list_ints(&[1, 2]),
    );
    assert_eq!(
        unwrap_int_list(run_eval(&flat, &defs, &known, &cfg)),
        vec![1, 11, 2, 12]
    );

    // fold_left (-) 10 [1, 2, 3] == ((10 - 1) - 2) - 3 == 4
    let fl = app(
        app(
            app(
                global("List.Core", "fold_left"),
                lam(&["acc", "x"], bin_sub(local("acc"), local("x"))),
            ),
            int(10),
        ),
        list_ints(&[1, 2, 3]),
    );
    assert!(matches!(
        run_eval(&fl, &defs, &known, &cfg),
        EvalOutcome::Known(Value::Int(4))
    ));

    // fold_right (-) 10 [1, 2, 3] == 1 - (2 - (3 - 10)) == -8
    let fr = app(
        app(
            app(
                global("List.Core", "fold_right"),
                lam(&["x", "acc"], bin_sub(local("x"), local("acc"))),
            ),
            int(10),
        ),
        list_ints(&[1, 2, 3]),
    );
    assert!(matches!(
        run_eval(&fr, &defs, &known, &cfg),
        EvalOutcome::Known(Value::Int(-8))
    ));
}

#[test]
fn flat_map_and_map_enforce_constructed_bytes_budget() {
    let table = lang_table();
    let known = Known::of(&table);
    let defs = DefTable::default();
    let tiny_cfg = EvalConfig {
        max_constructed_bytes: 32,
        ..EvalConfig::default()
    };
    let big = app(
        app(global("List", "map"), lam(&["x"], local("x"))),
        list_ints(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
    );
    assert!(matches!(
        run_eval(&big, &defs, &known, &tiny_cfg),
        EvalOutcome::Stopped(StopReason::ConstructedBytes)
    ));

    let cfg = EvalConfig::default();
    let empty_any = app(
        app(
            global("List.Core", "any"),
            lam(&["x"], ex(ExprKind::Lit(Lit::Bool(true)))),
        ),
        list_ints(&[]),
    );
    let empty_all = app(
        app(
            global("List.Core", "all"),
            lam(&["x"], ex(ExprKind::Lit(Lit::Bool(false)))),
        ),
        list_ints(&[]),
    );
    assert!(matches!(
        run_eval(&empty_any, &defs, &known, &cfg),
        EvalOutcome::Known(Value::Bool(false))
    ));
    assert!(matches!(
        run_eval(&empty_all, &defs, &known, &cfg),
        EvalOutcome::Known(Value::Bool(true))
    ));
}
