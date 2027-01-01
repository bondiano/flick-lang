//! Call-site decisions for per-function optimization goals.

use super::*;
use flick_ir::OptimizeMode;

fn with_mode(mut item: Item, mode: Option<OptimizeMode>) -> Item {
    let ItemKind::Value { optimize, .. } = &mut item.kind else {
        unreachable!("expected a function");
    };
    *optimize = mode;
    item
}

fn mode_callers() -> Module {
    let sp = at(1, 2);
    let x = || local("x", sp);
    let twice = || add(x(), x(), sp);
    let mut items = vec![
        value("medium", None, vec![param("x")], medium_chain("x")),
        value("small", None, vec![param("x")], add(twice(), twice(), sp)),
        value("tiny", None, vec![param("x")], twice()),
        value(
            "force",
            Some(InlineHint::Always),
            vec![param("x")],
            medium_chain("x"),
        ),
    ];
    for (name, mode, start) in [
        ("usual", None, 10),
        ("fast", Some(OptimizeMode::Speed), 20),
        ("compact", Some(OptimizeMode::Size), 30),
        ("debug", Some(OptimizeMode::None), 40),
    ] {
        let call = |f| app(global("App", f, sp), x(), at(start, start + 1));
        let body = add(
            add(call("medium"), call("small"), sp),
            add(call("tiny"), call("force"), sp),
            sp,
        );
        items.push(with_mode(value(name, None, vec![param("x")], body), mode));
    }
    module("App", items)
}

#[test]
fn optimization_preference_is_local_to_the_caller() {
    let mut m = mode_callers();
    let lang = Known::of(&[]);
    let eval = EvalConfig::default();
    let ctx = OptimizeContext::minimal(
        &|_| true,
        &|_: &str, _: &str| None,
        &|_, _| None,
        &lang,
        &|_| false,
        &eval,
    );
    let report = optimize_with_telemetry(&mut m, &ctx);
    let calls = |caller, callee| has_call_to(&m, caller, "App", callee);

    assert!(calls("usual", "medium"));
    assert!(!calls("usual", "small"));
    assert!(!calls("fast", "medium"));
    assert!(calls("compact", "medium"));
    assert!(calls("compact", "small"));
    assert!(!calls("compact", "tiny"));
    assert!(!calls("compact", "force"));
    assert!(calls("debug", "tiny"));
    assert!(calls("debug", "force"));
    assert!(report.telemetry.inline.decisions.iter().any(|d| {
        d.callee == "App.medium"
            && d.policy == InlinePolicy::OptimizeSpeed
            && d.outcome == InlineDecisionOutcome::Accepted
    }));
    assert!(report.telemetry.inline.decisions.iter().any(|d| {
        d.callee == "App.small"
            && d.policy == InlinePolicy::OptimizeSize
            && d.outcome == InlineDecisionOutcome::DeclinedSizeBudget
    }));
}

#[test]
fn speed_keeps_work_and_growth_limits_and_size_rejects_target_growth() {
    let lang = Known::of(&[]);
    let eval = EvalConfig::default();
    for (growth, trials) in [(0, 512), (32, 0), (32, 512)] {
        let mut m = mode_callers();
        let cost = SmallBudgetCost {
            enabled: true,
            budget: InlineBudget {
                max_call_growth: growth,
                ..InlineBudget::default()
            },
            work: InlineWorkBudget {
                max_trials: trials,
                ..InlineWorkBudget::default()
            },
        };
        let mut ctx = OptimizeContext::minimal(
            &|_| true,
            &|_: &str, _: &str| None,
            &|_, _| None,
            &lang,
            &|_| false,
            &eval,
        );
        ctx.inline_cost = &cost;
        let rep = optimize_with_telemetry(&mut m, &ctx);
        assert_eq!(
            has_call_to(&m, "fast", "App", "medium"),
            growth == 0 || trials == 0
        );
        assert!(has_call_to(&m, "compact", "App", "small"));
        assert!(rep.report.inline.trials_run <= trials);
    }
}

#[test]
fn optimize_none_blocks_local_and_imported_candidates_even_without_inline_never() {
    let (mut m, mut external) = build_never_module(at(1, 2));
    for item in &mut m.items {
        if let ItemKind::Value {
            inline,
            optimize,
            name,
            ..
        } = &mut item.kind
        {
            *inline = None;
            *optimize = Some(if name == "caller" {
                OptimizeMode::Speed
            } else {
                OptimizeMode::None
            });
        }
    }
    external.inline = None;
    external.optimize = Some(OptimizeMode::None);
    let generics = |m: &str, n: &str| (m == "Lib" && n == "ext_proj").then(|| external.clone());
    let lang = Known::of(&[]);
    let eval = EvalConfig::default();
    let ctx = OptimizeContext::minimal(
        &|n| n == "caller",
        &generics,
        &|_, _| None,
        &lang,
        &|_| false,
        &eval,
    );
    optimize_with_telemetry(&mut m, &ctx);
    for f in ["local_small", "private_once", "local_proj"] {
        assert!(has_call_to(&m, "caller", "App", f));
    }
    assert!(has_call_to(&m, "caller", "Lib", "ext_proj"));
}
