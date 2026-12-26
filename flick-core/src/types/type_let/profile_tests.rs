//! Which calls a reduction's budget is charged to.

use std::sync::atomic::AtomicBool;

use super::cost_tests::{check_module, check_module_reporting};
use crate::diagnostics::codes;
use crate::iface::Interface;
use crate::resolve;
use crate::source::SourceMap;
use crate::syntax;
use crate::types::builtins;
use crate::types::kind_query::{
    TypeQueryOptions, TypeQueryReport, TypeQueryStatus, evaluate_type_query,
};
use crate::types::type_let::eval::{
    BudgetKind, CallCost, CostPlace, CostReport, EvalBudget, EvalStats, MAX_CALLS,
};

const FIXTURE: &str = r#"module App.CostFixtures exposing (..)

import Row exposing (Truth(..))

type Tag (n : Nat) = Tag

type Pick : Truth -> Nat -> Nat -> Nat
type let Pick b x y = if b then x else y

type Down : Nat -> Nat
type let rec Down n =
  match n with
  | 0 -> 0
  | Succ m -> Down m

type Sum : Nat -> Nat
type let rec Sum n =
  match n with
  | 0 -> 0
  | Succ m -> n + Sum m

type Same : Nat -> Symbol -> List Symbol
type let rec Same n s =
  match n with
  | 0 -> []
  | Succ m -> Cons s (Same m s)

type Join : Nat -> Symbol -> Symbol
type let rec Join n s =
  match n with
  | 0 -> ""
  | Succ m -> Symbol.Append s (Join m s)

type Twice : (Nat -> Nat) -> Nat -> Nat
type let Twice f n = f (f n)

type Mixed : Nat -> (Nat, List Nat, Nat)
type let Mixed n =
  let step = fun x -> Down x + 1
  let total = if Down n == 0 then (Pick Yes) n 7 else Sum 9
  (total |> Twice step, [Sum total, Down (Sum 3)], 5 |> Pick No 1)

type Pair : Nat -> (Symbol, Symbol)
type let Pair n =
  match n with
  | 0 -> ("", "")
  | Succ m -> (Join m "xy", Join m "xy")
"#;

fn query(
    expr: &str,
    budget: EvalBudget,
    calls: usize,
    cancelled: Option<&AtomicBool>,
) -> TypeQueryReport {
    let (iface, file, syntax) = check_module(FIXTURE);
    evaluate_type_query(
        expr,
        file,
        "App.CostFixtures",
        &syntax,
        &|name: &str| builtins().iter().find(|i| i.module == name).cloned(),
        builtins(),
        &TypeQueryOptions {
            own_declarations: Some(&iface),
            local_vars: &[],
            budget,
            cancelled,
            calls,
        },
    )
    .expect("a well-kinded query")
}

fn steps(steps: u32) -> EvalBudget {
    EvalBudget {
        steps,
        ..EvalBudget::COMPILE
    }
}

fn costs(report: &TypeQueryReport) -> &CostReport {
    report.costs.as_ref().expect("the query asked for costs")
}

/// The function a cost is in and the call it is of, as written.
fn written(cost: &CallCost) -> (&str, &str) {
    match &cost.place {
        CostPlace::Expression => ("", ""),
        CostPlace::Call { name, at } => (name, &FIXTURE[at[0] as usize..at[1] as usize]),
        CostPlace::Body { name, .. } => (name, ""),
    }
}

fn cost_of<'r>(report: &'r CostReport, function: &str, call: &str) -> &'r EvalStats {
    let found = report.calls.iter().find(|c| written(c) == (function, call));
    &found
        .unwrap_or_else(|| panic!("no `{call}` in `{function}`: {report:#?}"))
        .stats
}

/// Everything but the depth, which is no sum.
fn charged(stats: &EvalStats) -> [u64; 7] {
    [
        stats.steps.into(),
        stats.nodes_materialized.into(),
        stats.symbol_bytes_allocated as u64,
        stats.memo_hits.into(),
        stats.memo_misses.into(),
        stats.memo_nodes.into(),
        stats.memo_symbol_bytes as u64,
    ]
}

fn assert_reconciles(report: &TypeQueryReport) {
    let costs = costs(report);
    let mut sum = charged(&costs.other);
    for cost in &costs.calls {
        for (sum, part) in sum.iter_mut().zip(charged(&cost.stats)) {
            *sum += part;
        }
    }
    assert_eq!(sum, charged(&report.stats), "{report:#?}");
}

#[test]
fn an_unused_argument_costs_nothing() {
    let report = query("Pick Yes 0 (Down 1000)", EvalBudget::COMPILE, 32, None);
    assert_eq!(report.stats.steps, 2);
    assert!(
        costs(&report)
            .calls
            .iter()
            .all(|c| c.place == CostPlace::Expression),
        "{report:#?}"
    );
    assert_reconciles(&report);
}

#[test]
fn a_tail_call_is_charged_where_it_is_written() {
    let full = query("Pick No 0 (Down 1000)", EvalBudget::COMPILE, 32, None);
    assert_eq!(full.stats.steps, 1_003);
    assert_eq!(full.stats.max_depth_seen, 3);
    let recursive = cost_of(costs(&full), "Down", "Down m");
    assert_eq!((recursive.steps, recursive.max_depth_seen), (1_000, 1));
    assert_reconciles(&full);

    let short = query("Pick No 0 (Down 1000)", steps(100), 32, None);
    assert!(
        matches!(
            short.status,
            TypeQueryStatus::Exhausted {
                kind: BudgetKind::Steps,
                limit: 100,
                ..
            }
        ),
        "{short:?}"
    );
    assert_eq!(written(&costs(&short).calls[0]), ("Down", "Down m"));
    assert_eq!(costs(&short).calls[0].stats.steps, 97);
    assert_reconciles(&short);

    let few_nodes = EvalBudget {
        max_nodes: 100,
        ..EvalBudget::COMPILE
    };
    let nodes = query("Pick No 0 (Down 1000)", few_nodes, 32, None);
    assert!(
        matches!(
            nodes.status,
            TypeQueryStatus::Exhausted {
                kind: BudgetKind::Nodes,
                limit: 100,
                ..
            }
        ),
        "{nodes:?}"
    );
    assert_eq!(written(&costs(&nodes).calls[0]), ("Down", "Down m"));
    assert_reconciles(&nodes);
}

#[test]
fn nested_calls_are_ranked_by_how_many_wait() {
    let shallow = EvalBudget {
        depth: 60,
        ..EvalBudget::COMPILE
    };
    for (expr, function, call) in [
        ("Sum 100", "Sum", "Sum m"),
        // `Same m s` ends in this call, which is the one that waits
        ("Same 100 \"x\"", "Same", "Cons s (Same m s)"),
    ] {
        let report = query(expr, shallow, 1, None);
        assert!(
            matches!(
                report.status,
                TypeQueryStatus::Exhausted {
                    kind: BudgetKind::Depth,
                    limit: 60,
                    ..
                }
            ),
            "{report:?}"
        );
        let deepest = cost_of(costs(&report), function, call).max_depth_seen;
        assert!(deepest > 10, "{expr}: {report:?}");
        assert_reconciles(&report);
    }
}

#[test]
fn every_call_of_a_body_keeps_its_own_place() {
    let report = query("Mixed 4", EvalBudget::COMPILE, MAX_CALLS, None);
    let costs = costs(&report);
    let mut found: Vec<(&str, &str)> = costs.calls.iter().map(written).collect();
    found.sort_unstable();
    assert_eq!(
        found,
        [
            ("", ""),
            ("Down", "Down m"),
            ("Mixed", "(Pick Yes) n 7"),
            ("Mixed", "5 |> Pick No 1"),
            ("Mixed", "Down (Sum 3)"),
            ("Mixed", "Down n"),
            ("Mixed", "Down x"),
            ("Mixed", "Sum 3"),
            ("Mixed", "Sum total"),
            ("Mixed", "total |> Twice step"),
            ("Sum", "Sum m"),
            ("Twice", "f (f n)"),
            ("Twice", "f n"),
        ]
    );
    assert_reconciles(&report);
}

#[test]
fn a_reused_result_is_charged_to_the_call_that_reads_it() {
    let report = query("Pair 4", EvalBudget::COMPILE, MAX_CALLS, None);
    assert_eq!(report.stats.memo_hits, 1);
    let reading: Vec<&CallCost> = costs(&report)
        .calls
        .iter()
        .filter(|c| c.stats.memo_hits > 0)
        .collect();
    let [reading] = reading[..] else {
        panic!("one call reads the result: {report:#?}");
    };
    assert_eq!(written(reading), ("Pair", "Join m \"xy\""));
    let CostPlace::Call { at, .. } = &reading.place else {
        panic!("a call of this module: {reading:?}");
    };
    assert_eq!(
        at[0] as usize,
        FIXTURE.rfind("Join m \"xy\"").expect("written")
    );
    assert_eq!(reading.stats.memo_symbol_bytes, "xyxyxy".len());
    assert_eq!(
        reading.stats.memo_symbol_bytes,
        reading.stats.symbol_bytes_allocated
    );
    assert_reconciles(&report);
}

#[test]
fn each_limit_is_told_by_name_and_size() {
    let full = EvalBudget::COMPILE;
    for (expr, budget, kind, limit) in [
        ("Down 1000", steps(90), BudgetKind::Steps, 90),
        (
            "Sum 100",
            EvalBudget { depth: 60, ..full },
            BudgetKind::Depth,
            60,
        ),
        (
            "Down 1000",
            EvalBudget {
                max_nodes: 80,
                ..full
            },
            BudgetKind::Nodes,
            80,
        ),
        (
            "Join 9 \"xy\"",
            EvalBudget {
                max_symbol_bytes: 10,
                ..full
            },
            BudgetKind::SymbolBytes,
            10,
        ),
        (
            "Sum 100",
            EvalBudget {
                max_int_bits: 8,
                ..full
            },
            BudgetKind::IntBits,
            8,
        ),
    ] {
        let report = query(expr, budget, 1, None);
        let TypeQueryStatus::Exhausted {
            kind: stopped,
            limit: at,
            reason,
        } = &report.status
        else {
            panic!("{expr}: {report:?}");
        };
        assert_eq!((*stopped, *at), (kind, limit), "{expr}");
        assert!(reason.contains(&limit.to_string()), "{reason}");
        assert_reconciles(&report);
    }
}

#[test]
fn what_is_not_named_is_added_up() {
    let all = query("Mixed 4", EvalBudget::COMPILE, MAX_CALLS, None);
    let two = query("Mixed 4", EvalBudget::COMPILE, 2, None);
    assert_eq!(costs(&two).calls, costs(&all).calls[..2]);
    assert!(costs(&two).other.steps > 0);
    assert_reconciles(&two);
}

#[test]
fn the_places_do_not_grow_with_the_run() {
    let places = |expr: &str| {
        let report = query(expr, EvalBudget::COMPILE, usize::MAX, None);
        assert!(costs(&report).calls.len() <= MAX_CALLS);
        costs(&report).calls.len()
    };
    assert_eq!(places("Down 100"), places("Down 90000"));
}

#[test]
fn recording_costs_changes_no_answer() {
    for expr in [
        "Pick No 0 (Down 30)",
        "Mixed 4",
        "Pair 3",
        "Same 5 \"x\"",
        "Sum 6 == 21",
    ] {
        let full = query(expr, EvalBudget::COMPILE, 0, None);
        assert_eq!(full.costs, None);
        for limit in 0..=full.stats.steps {
            let plain = query(expr, steps(limit), 0, None);
            let recorded = query(expr, steps(limit), 3, None);
            assert_eq!(
                (&plain.status, plain.stats),
                (&recorded.status, recorded.stats),
                "{expr} in {limit} steps"
            );
            assert_reconciles(&recorded);
        }
    }
    let cancelled = AtomicBool::new(true);
    let report = query("Down 1000", EvalBudget::COMPILE, 3, Some(&cancelled));
    assert_eq!(report.status, TypeQueryStatus::Cancelled);
}

#[test]
fn calls_in_another_module_are_charged_to_its_function() {
    let (iface, _, _) = check_module(FIXTURE);
    let text = "module App.Other exposing (..)\n\nimport App.CostFixtures exposing (..)\n";
    let mut sources = SourceMap::default();
    let file = sources.add("other.fl", text);
    let parsed = syntax::parse(text, file);
    let syntax = resolve::module_syntax(&parsed.tree, text, file);
    let lookup = |name: &str| -> Option<Interface> {
        (name == iface.module)
            .then(|| iface.clone())
            .or_else(|| builtins().iter().find(|i| i.module == name).cloned())
    };
    let report = evaluate_type_query(
        "Down 1000",
        file,
        "App.Other",
        &syntax,
        &lookup,
        builtins(),
        &TypeQueryOptions {
            budget: EvalBudget::COMPILE,
            calls: 1,
            ..TypeQueryOptions::default()
        },
    )
    .expect("a well-kinded query");
    let start =
        u32::try_from(FIXTURE.find("type let rec Down").expect("declared")).expect("short") + 13;
    assert_eq!(
        costs(&report).calls[0].place,
        CostPlace::Body {
            module: "App.CostFixtures".to_owned(),
            name: "Down".to_owned(),
            at: Some([start, start + 4]),
        }
    );
    assert_reconciles(&report);
}

#[test]
fn a_budget_error_points_at_the_call_that_spent_it() {
    let source =
        format!("{FIXTURE}\nkeep : Tag (Pick No 0 (Down 1000000)) -> Tag 0\nlet keep t = t\n");
    let diagnostics = check_module_reporting(&source);
    let [diag] = &diagnostics[..] else {
        panic!("one error: {diagnostics:#?}");
    };
    assert_eq!(diag.code, codes::T100);
    assert!(
        diag.message
            .ends_with("takes more than 100000 steps: compute less"),
        "{}",
        diag.message
    );
    let noted = diag
        .related
        .iter()
        .find(|r| r.message == "this call takes 99997 of the 100000 steps")
        .unwrap_or_else(|| panic!("no note about the call: {diag:#?}"));
    let at = noted.span.start as usize..noted.span.end as usize;
    assert_eq!(&source[at], "Down m");
}
