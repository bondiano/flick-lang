//! Deterministic telemetry and IR-shape tests for release specialization and
//! inlining decisions (#809, #869).

use std::cell::RefCell;

use flick_ir::{Arith, BinOp, Expr, ExprKind, Item, Lit, Module, Num, Pat, Stmt};

use super::{app, bin, empty_module, ex, ex_at, global, int, lam, local, sp, val_item};
use crate::Known;
use crate::dict_norm::NoInstanceLookup;
use crate::opt::eval::{
    BodyKey, EvalConfig, EvalDecisionOutcome, InlineDecisionOutcome, InlinePolicy, NoPrimitives,
    StopReason,
};
use crate::opt::{
    CostScope, InlineBudget, InlineCost, NoInlineCost, OptimizeContext, OptimizeTelemetryReport,
    Phase, Spans, optimize_with_telemetry,
};

fn run_telemetry(
    module: Module,
    exported: &[&str],
    config: &EvalConfig,
    inline_cost: &dyn InlineCost,
) -> (Module, OptimizeTelemetryReport) {
    run_told(module, exported, config, inline_cost, &|_| {})
}

fn run_told(
    mut module: Module,
    exported: &[&str],
    config: &EvalConfig,
    inline_cost: &dyn InlineCost,
    spans: Spans<'_>,
) -> (Module, OptimizeTelemetryReport) {
    let known = Known::of(&[]);
    let ctx = OptimizeContext {
        exported: &|name| exported.contains(&name),
        generics: &|_: &str, _: &str| None,
        definitions: &|_: &str, _: &str| None,
        arity: &|_, _| None,
        lang: &known,
        builtin: &|_| false,
        eval_config: config,
        primitives: &NoPrimitives,
        inline_cost,
        instances: &NoInstanceLookup,
        spans,
    };
    let report = optimize_with_telemetry(&mut module, &ctx);
    (module, report)
}

fn add_int(a: Expr, b: Expr) -> Expr {
    bin(BinOp::Arith(Arith::Add, Num::Int), a, b)
}

fn sub_int(a: Expr, b: Expr) -> Expr {
    bin(BinOp::Arith(Arith::Sub, Num::Int), a, b)
}

fn le_int(a: Expr, b: Expr) -> Expr {
    bin(BinOp::Le, a, b)
}

fn sum_down_item() -> Item {
    // let rec sum_down n = if n <= 0 then 0 else n + sum_down (n - 1)
    let cond = le_int(local("n"), int(0));
    let rec_call = app(global("App", "sum_down"), sub_int(local("n"), int(1)));
    let body = lam(
        &["n"],
        ex(ExprKind::If(
            Box::new(cond),
            Box::new(int(0)),
            Box::new(add_int(local("n"), rec_call)),
        )),
    );
    val_item("sum_down", body)
}

#[test]
fn telemetry_distinguishes_one_shot_repeated_calls_and_bounded_failed_trials() {
    // One-shot helper (called once), repeated recursive helper (called 6 times
    // for n=5 plus repeated calls across call sites), and a deep call that hits
    // FrameDepth and then RetryCap across rounds.
    let one_shot_body = lam(
        &["x"],
        add_int(
            add_int(add_int(local("x"), int(1)), add_int(local("x"), int(2))),
            add_int(add_int(local("x"), int(3)), add_int(local("x"), int(4))),
        ),
    );
    let m = empty_module(
        "App",
        vec![
            val_item("one_shot", one_shot_body),
            sum_down_item(),
            val_item(
                "res_one_shot",
                ex_at(app(global("App", "one_shot"), int(10)).into_kind(), 10, 25),
            ),
            val_item(
                "res_repeated_a",
                ex_at(app(global("App", "sum_down"), int(5)).into_kind(), 30, 44),
            ),
            val_item(
                "res_repeated_b",
                ex_at(app(global("App", "sum_down"), int(4)).into_kind(), 50, 64),
            ),
            val_item(
                "res_too_deep",
                ex_at(app(global("App", "sum_down"), int(200)).into_kind(), 70, 88),
            ),
        ],
    );
    let exported = [
        "one_shot",
        "sum_down",
        "res_one_shot",
        "res_repeated_a",
        "res_repeated_b",
        "res_too_deep",
    ];
    let config = EvalConfig::default();
    let (m1, r1) = run_telemetry(m.clone(), &exported, &config, &NoInlineCost);
    let (m2, r2) = run_telemetry(m, &exported, &config, &NoInlineCost);

    // Deterministic across repeated runs (excluding wall-clock timings).
    assert_eq!(m1, m2);
    assert_eq!(r1.report, r2.report);
    assert_eq!(r1.telemetry, r2.telemetry);
    assert_eq!(r1.telemetry.eval.to_json(), r2.telemetry.eval.to_json());

    let eval_t = &r1.telemetry.eval;
    assert!(eval_t.trials_accepted >= 2, "{eval_t:#?}");
    assert!(eval_t.trials_declined >= 1, "{eval_t:#?}");
    assert_eq!(
        eval_t.trials_attempted,
        eval_t.trials_accepted + eval_t.trials_declined
    );
    assert!(eval_t.total_steps > 0);
    assert!(eval_t.peak_frame_depth >= 6, "{eval_t:#?}");
    assert!(eval_t.max_residual_nodes >= 1, "{eval_t:#?}");

    // Deep call hits FrameDepth (exact reason, not lumped into generic budget).
    assert!(
        eval_t.reason_count(StopReason::FrameDepth) >= 1,
        "expected FrameDepth in {:?}",
        eval_t.by_reason
    );

    // Per-body invocation counts distinguish repeated recursive calls from one-shot calls.
    let sum_key = BodyKey::Global {
        module: "App".to_owned(),
        name: "sum_down".to_owned(),
    };
    let sum_stats = eval_t
        .body_invocations
        .get(&sum_key)
        .expect("sum_down body stats");
    // sum_down(5) = 6 calls, sum_down(4) = 5 calls, plus deep trial frames.
    assert!(sum_stats.calls >= 11, "sum_down calls: {sum_stats:?}");
    assert!(sum_stats.steps > sum_stats.calls, "{sum_stats:?}");

    // Source span attribution survives on accepted and declined decisions.
    assert!(
        eval_t.decisions.iter().any(|d| {
            d.span == sp(30, 44)
                && d.outcome == EvalDecisionOutcome::Accepted
                && d.callee.as_deref() == Some("App.sum_down")
                && d.residual_nodes == Some(1)
        }),
        "missing span-attributed accepted decision: {:#?}",
        eval_t.decisions
    );
    assert!(
        eval_t.decisions.iter().any(|d| {
            d.span == sp(70, 88)
                && d.outcome == EvalDecisionOutcome::Declined(StopReason::FrameDepth)
                && d.callee.as_deref() == Some("App.sum_down")
        }),
        "missing span-attributed declined decision: {:#?}",
        eval_t.decisions
    );

    // Static IR shape shrinks calls and branches after closed folding.
    assert!(
        r1.telemetry.shape_after.pure_calls < r1.telemetry.shape_before.pure_calls,
        "before={:?} after={:?}",
        r1.telemetry.shape_before,
        r1.telemetry.shape_after
    );
}

#[test]
fn telemetry_records_constructed_bytes_and_step_budget_and_zero_module_budget() {
    // let rec grow n s = if n <= 0 then s else grow (n - 1) (s ++ s)
    let grow_body = lam(
        &["n", "s"],
        ex(ExprKind::If(
            Box::new(le_int(local("n"), int(0))),
            Box::new(local("s")),
            Box::new(app(
                app(global("App", "grow"), sub_int(local("n"), int(1))),
                ex(ExprKind::Binary(
                    BinOp::Concat,
                    Box::new(local("s")),
                    Box::new(local("s")),
                )),
            )),
        )),
    );
    let m = empty_module(
        "App",
        vec![
            val_item("grow", grow_body),
            val_item(
                "huge",
                ex_at(
                    app(
                        app(global("App", "grow"), int(14)),
                        ex(ExprKind::Lit(Lit::String("x".to_owned()))),
                    )
                    .into_kind(),
                    100,
                    120,
                ),
            ),
            val_item(
                "small",
                ex_at(
                    app(
                        app(global("App", "grow"), int(2)),
                        ex(ExprKind::Lit(Lit::String("a".to_owned()))),
                    )
                    .into_kind(),
                    130,
                    150,
                ),
            ),
        ],
    );
    let (_, report) = run_telemetry(
        m.clone(),
        &["grow", "huge", "small"],
        &EvalConfig::default(),
        &NoInlineCost,
    );
    assert!(
        report
            .telemetry
            .eval
            .reason_count(StopReason::ConstructedBytes)
            >= 1,
        "{:?}",
        report.telemetry.eval.by_reason
    );
    assert!(report.telemetry.eval.peak_constructed_bytes > 0);
    assert!(report.telemetry.eval.trials_accepted >= 1);

    let (_, tight_steps) = run_telemetry(
        m,
        &["grow", "huge", "small"],
        &EvalConfig {
            max_trial_steps: 5,
            ..EvalConfig::default()
        },
        &NoInlineCost,
    );
    assert!(
        tight_steps
            .telemetry
            .eval
            .reason_count(StopReason::StepBudget)
            >= 1,
        "{:?}",
        tight_steps.telemetry.eval.by_reason
    );
}

struct AlwaysSaveCost {
    max_call_growth: u32,
    savings: u32,
}
impl InlineCost for AlwaysSaveCost {
    fn is_enabled(&self) -> bool {
        true
    }
    fn budget(&self) -> InlineBudget {
        InlineBudget {
            max_callee_nodes: 64,
            max_call_growth: self.max_call_growth,
            max_module_growth: 256,
        }
    }
    fn boundary_savings(&self, _call: &Expr, _inlined: &Expr, _scope: &CostScope<'_>) -> u32 {
        self.savings
    }
}

#[test]
fn inline_telemetry_records_accepted_and_declined_cost_trials() {
    // Medium non-small (> 8 nodes) exported helper called twice with dynamic arg.
    let helper_body = lam(
        &["x"],
        add_int(
            add_int(add_int(local("x"), int(1)), add_int(local("x"), int(2))),
            add_int(add_int(local("x"), int(3)), add_int(local("x"), int(4))),
        ),
    );
    let caller = lam(
        &["y"],
        add_int(
            ex_at(
                app(global("App", "helper"), local("y")).into_kind(),
                200,
                210,
            ),
            ex_at(
                app(global("App", "helper"), local("y")).into_kind(),
                220,
                230,
            ),
        ),
    );
    let m = empty_module(
        "App",
        vec![val_item("helper", helper_body), val_item("caller", caller)],
    );

    let (_, declined_budget) = run_telemetry(
        m.clone(),
        &["helper", "caller"],
        &EvalConfig::default(),
        &AlwaysSaveCost {
            max_call_growth: 1,
            savings: 5,
        },
    );
    assert!(
        declined_budget.telemetry.inline.decisions.iter().any(|d| {
            d.callee == "App.helper"
                && d.policy == InlinePolicy::CostTrial
                && d.outcome == InlineDecisionOutcome::DeclinedSizeBudget
        }),
        "{:#?}",
        declined_budget.telemetry.inline.decisions
    );

    let (_, declined_cost) = run_telemetry(
        m.clone(),
        &["helper", "caller"],
        &EvalConfig::default(),
        &AlwaysSaveCost {
            max_call_growth: 64,
            savings: 0,
        },
    );
    assert!(
        declined_cost.telemetry.inline.decisions.iter().any(|d| {
            d.callee == "App.helper"
                && d.policy == InlinePolicy::CostTrial
                && d.outcome == InlineDecisionOutcome::DeclinedCost
        }),
        "{:#?}",
        declined_cost.telemetry.inline.decisions
    );

    let (_, accepted) = run_telemetry(
        m,
        &["helper", "caller"],
        &EvalConfig::default(),
        &AlwaysSaveCost {
            max_call_growth: 64,
            savings: 5,
        },
    );
    assert!(
        accepted.telemetry.inline.decisions.iter().any(|d| {
            d.callee == "App.helper"
                && d.policy == InlinePolicy::CostTrial
                && d.outcome == InlineDecisionOutcome::Accepted
                && d.boundary_cost_saved == 5
        }),
        "{:#?}",
        accepted.telemetry.inline.decisions
    );
    let json = accepted.to_json();
    assert!(json["inline_stats"]["calls_inlined"].as_u64().unwrap_or(0) >= 1);
    assert!(json["shape_before"]["nodes"].as_u64().unwrap_or(0) > 0);
}

#[test]
fn who_listens_to_the_phases_changes_no_decision() {
    let fixture = || {
        let call = |name: &str, n| app(global("App", name), int(n));
        empty_module(
            "App",
            vec![
                sum_down_item(),
                val_item("add_ten", lam(&["x"], add_int(local("x"), int(10)))),
                val_item("evaluated", call("sum_down", 5)),
                val_item("too_deep", call("sum_down", 200)),
                val_item(
                    "inlined",
                    lam(&["y"], app(global("App", "add_ten"), local("y"))),
                ),
            ],
        )
    };
    let exported = ["evaluated", "too_deep", "inlined"];
    let config = EvalConfig::default();
    let run = |spans: Spans<'_>| run_told(fixture(), &exported, &config, &NoInlineCost, spans);

    let events = RefCell::new(Vec::new());
    let (heard, heard_report) = run(&|phase| events.borrow_mut().push(phase));
    let (unheard, report) = run(&|_| {});
    assert_eq!(heard, unheard);
    assert_eq!(heard_report.report, report.report);
    assert_eq!(heard_report.telemetry, report.telemetry);

    let mut open: Vec<Phase> = Vec::new();
    let mut began = Vec::new();
    for event in events.into_inner() {
        match event {
            Some(phase) => {
                open.push(phase);
                began.push(phase);
            }
            None => assert!(open.pop().is_some(), "a phase ended that did not begin"),
        }
    }
    assert!(open.is_empty(), "{open:?} did not end");
    for phase in [
        Phase::Prepare,
        Phase::Inline,
        Phase::Evaluate,
        Phase::Finalize,
    ] {
        let name = Phase::NAMES[phase as usize];
        assert!(began.contains(&phase), "{name} did not begin");
    }

    let counters = report.report.counters();
    let count = |name| counters.iter().find(|(n, _)| *n == name).expect(name).1;
    assert_eq!(count("evaluated"), report.report.eval.success);
    assert!(count("evaluated") > 0 && count("evaluation stopped: budget") > 0);
}

/// The pass also evaluates what a local name holds, which it records nowhere.
#[test]
fn steps_of_local_values_are_charged_to_the_module() {
    let body = ex(ExprKind::Block(
        vec![Stmt::Let {
            pat: Pat::Bind("x".into()),
            value: app(global("App", "sum_down"), int(5)),
            binder_types: Vec::new(),
        }],
        Box::new(add_int(local("x"), add_int(local("y"), local("x")))),
    ));
    let module = empty_module(
        "App",
        vec![sum_down_item(), val_item("twice", lam(&["y"], body))],
    );
    let run = |max_module_steps| {
        let config = EvalConfig {
            max_module_steps,
            ..EvalConfig::default()
        };
        let report = run_telemetry(module.clone(), &["twice"], &config, &NoInlineCost).1;
        (report.report.eval, report.telemetry.eval.total_steps)
    };
    let (enough, recorded) = run(EvalConfig::default().max_module_steps);
    assert!(recorded > 0 && enough.steps > recorded);

    let steps = u32::try_from(enough.steps).expect("a small module");
    assert_eq!(run(steps).0, enough);
    let stopped = run(steps - 1).0;
    assert_eq!(stopped.budget, enough.budget + 1, "the end is counted");
}
