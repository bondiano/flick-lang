//! Unit tests for `@inline`, `@inline always` and `@inline never` call-site
//! decisions, eligibility barriers, recursion bounds, small-budget stability,
//! and telemetry reporting (#2092).

use std::collections::BTreeMap;

use flick_ir::{
    Adapter, Arith, BackendAdapter, BinOp, Binding, Exports, Expr, ExprKind, FileId, Foreign,
    ForeignMode, Initialization, InlineHint, IrType, Item, ItemKind, Lit, Module, Num, Param, Pat,
    Projection, Span, Stage, StorageExpr, StorageOp, TypeRef,
};

use super::{CostScope, InlineBudget, InlineCost, InlineWorkBudget, OptimizeContext};
use crate::Known;
use crate::dict_norm::NoInstanceLookup;
use crate::opt::eval::{EvalConfig, InlineDecisionOutcome, InlinePolicy, NoPrimitives};
use crate::opt::{Generic, optimize_with_telemetry};

mod optimize;

fn at(start: u32, end: u32) -> Span {
    Span::new(FileId::new(0), start, end)
}

fn int_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Int".into(),
        args: vec![],
    })
}

fn typed(kind: ExprKind, span: Span) -> Expr {
    Expr::with_ty(kind, span, Some(int_ty()))
}

fn local(name: &str, span: Span) -> Expr {
    typed(ExprKind::Local(name.into()), span)
}

fn global(module: &str, name: &str, span: Span) -> Expr {
    Expr::new(
        ExprKind::Global {
            module: module.into(),
            name: name.into(),
            type_args: vec![],
        },
        span,
    )
}

fn app(func: Expr, arg: Expr, span: Span) -> Expr {
    typed(
        ExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first: false,
        },
        span,
    )
}

fn add(lhs: Expr, rhs: Expr, span: Span) -> Expr {
    typed(
        ExprKind::Binary(
            BinOp::Arith(Arith::Add, Num::Int),
            Box::new(lhs),
            Box::new(rhs),
        ),
        span,
    )
}

fn param(name: &str) -> Param {
    Param {
        pat: Pat::Bind(name.into()),
        stage: Stage::Pure,
        ty: Some(int_ty()),
        binder_types: vec![(name.into(), int_ty())],
    }
}

/// 11-node body (> `SMALL = 8`, <= default `max_callee_nodes = 32`).
fn medium_chain(name: &str) -> Expr {
    let sp = at(1, 2);
    let p = || local(name, sp);
    let s1 = add(p(), p(), sp);
    let s2 = add(s1, p(), sp);
    let s3 = add(s2, p(), sp);
    let s4 = add(s3, p(), sp);
    add(s4, p(), sp)
}

fn value(name: &str, inline: Option<InlineHint>, params: Vec<Param>, body: Expr) -> Item {
    Item {
        kind: ItemKind::Value {
            name: name.into(),
            type_params: vec![],
            dicts: vec![],
            dict_constraints: vec![],
            ty: None,
            inline,
            optimize: None,
            body: Expr::new(
                ExprKind::Lambda {
                    params,
                    body: Box::new(body),
                },
                at(0, 1),
            ),
        },
        span: at(0, 1),
    }
}

fn module(name: &str, items: Vec<Item>) -> Module {
    Module {
        builtin: false,
        name: name.into(),
        items,
        types: vec![],
        preambles: vec![],
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
    }
}

fn has_call_to(module: &Module, item_name: &str, target_mod: &str, target_name: &str) -> bool {
    let body = module
        .items
        .iter()
        .find_map(|i| match &i.kind {
            ItemKind::Value { name, body, .. } if name == item_name => Some(body),
            _ => None,
        })
        .expect("item");
    body.any_node(&mut |e| {
        matches!(&e.kind, ExprKind::Global { module, name, .. } if module == target_mod && name == target_name)
    })
}

struct SmallBudgetCost {
    enabled: bool,
    budget: InlineBudget,
    work: InlineWorkBudget,
}

impl InlineCost for SmallBudgetCost {
    fn is_enabled(&self) -> bool {
        self.enabled
    }

    fn budget(&self) -> InlineBudget {
        self.budget
    }

    fn work_budget(&self) -> InlineWorkBudget {
        self.work
    }

    fn boundary_savings(&self, _call: &Expr, _inlined: &Expr, _scope: &CostScope<'_>) -> u32 {
        if self.enabled { 4 } else { 0 }
    }
}

fn build_never_module(sp: Span) -> (Module, Generic) {
    let m = module(
        "App",
        vec![
            value(
                "local_small",
                Some(InlineHint::Never),
                vec![param("x")],
                add(local("x", sp), typed(ExprKind::Lit(Lit::Int(1)), sp), sp),
            ),
            value(
                "private_once",
                Some(InlineHint::Never),
                vec![param("x")],
                medium_chain("x"),
            ),
            value(
                "local_proj",
                Some(InlineHint::Never),
                vec![param("r")],
                local("r", sp).read_field("score".into(), sp),
            ),
            value(
                "caller",
                None,
                vec![param("x"), param("r")],
                add(
                    add(
                        app(global("App", "local_small", sp), local("x", sp), at(20, 25)),
                        app(
                            global("App", "private_once", sp),
                            local("x", sp),
                            at(26, 30),
                        ),
                        at(20, 30),
                    ),
                    add(
                        app(global("App", "local_proj", sp), local("r", sp), at(31, 35)),
                        app(global("Lib", "ext_proj", sp), local("r", sp), at(36, 40)),
                        at(31, 40),
                    ),
                    at(20, 40),
                ),
            ),
        ],
    );
    let ext_body = Expr::new(
        ExprKind::Lambda {
            params: vec![param("r")],
            body: Box::new(local("r", sp).read_field("score".into(), sp)),
        },
        sp,
    );
    let ext_proj = Projection::of(&[], &ext_body).expect("projection");
    let ext_generic = Generic {
        type_params: vec![],
        dicts: vec![],
        dict_constraints: vec![],
        body: ext_body,
        projection: Some(ext_proj),
        cases: Vec::new(),
        inline: Some(InlineHint::Never),
        optimize: None,
        no_alloc: None,
    };
    (m, ext_generic)
}

#[test]
fn inline_never_blocks_small_single_use_projection_and_cost_paths() {
    let sp = at(10, 20);
    let lang = Known::of(&[]);
    let (mut m, ext_generic) = build_never_module(sp);
    let cost = SmallBudgetCost {
        enabled: true,
        budget: InlineBudget::default(),
        work: InlineWorkBudget::default(),
    };
    let exported = |n: &str| n == "caller" || n == "local_small" || n == "local_proj";
    let generics = |owner: &str, name: &str| {
        (owner == "Lib" && name == "ext_proj").then(|| ext_generic.clone())
    };
    let arity = |owner: &str, name: &str| (owner == "Lib" && name == "ext_proj").then_some(1);
    let builtin = |_: &str| false;
    let eval_cfg = EvalConfig::default();
    let ctx = OptimizeContext {
        exported: &exported,
        generics: &generics,
        definitions: &generics,
        arity: &arity,
        lang: &lang,
        builtin: &builtin,
        eval_config: &eval_cfg,
        primitives: &NoPrimitives,
        inline_cost: &cost,
        instances: &NoInstanceLookup,
        spans: &|_| {},
    };
    let rep = optimize_with_telemetry(&mut m, &ctx);

    assert!(has_call_to(&m, "caller", "App", "local_small"));
    assert!(has_call_to(&m, "caller", "App", "private_once"));
    assert!(has_call_to(&m, "caller", "App", "local_proj"));
    assert!(has_call_to(&m, "caller", "Lib", "ext_proj"));
    assert_eq!(rep.report.inline.total_calls_inlined(), 0);
    for callee in [
        "App.local_small",
        "App.private_once",
        "App.local_proj",
        "Lib.ext_proj",
    ] {
        assert!(
            rep.telemetry.inline.decisions.iter().any(|d| {
                d.callee == callee && d.outcome == InlineDecisionOutcome::DeclinedHintNever
            }),
            "missing DeclinedHintNever for {callee}: {:#?}",
            rep.telemetry.inline.decisions
        );
    }
}

#[test]
fn inline_always_expands_above_small_threshold_and_respects_small_budget_deterministically() {
    let sp = at(1, 2);
    let lang = Known::of(&[]);
    let make_mod = |hint: Option<InlineHint>, calls: u32| {
        let mut expr = app(global("Lib", "mid", sp), local("x", sp), at(10, 15));
        for i in 1..calls {
            let s = at(10 + i * 10, 15 + i * 10);
            expr = add(expr, app(global("Lib", "mid", s), local("x", s), s), s);
        }
        let lib_mid = Generic {
            type_params: vec![],
            dicts: vec![],
            dict_constraints: vec![],
            body: Expr::new(
                ExprKind::Lambda {
                    params: vec![param("x")],
                    body: Box::new(medium_chain("x")),
                },
                sp,
            ),
            projection: None,
            cases: Vec::new(),
            inline: hint,
            optimize: None,
            no_alloc: None,
        };
        (
            module("App", vec![value("caller", None, vec![param("x")], expr)]),
            lib_mid,
        )
    };

    // With `@inline` (Prefer) on JS (`NoInlineCost`), an 11-node body stays a call.
    let (mut prefer_mod, prefer_gen) = make_mod(Some(InlineHint::Prefer), 1);
    let exported = |_: &str| true;
    let arity = |m: &str, n: &str| (m == "Lib" && n == "mid").then_some(1);
    let builtin = |_: &str| false;
    let eval_cfg = EvalConfig::default();
    let g_prefer = |m: &str, n: &str| (m == "Lib" && n == "mid").then(|| prefer_gen.clone());
    let ctx_prefer =
        OptimizeContext::minimal(&exported, &g_prefer, &arity, &lang, &builtin, &eval_cfg);
    let rep_prefer = optimize_with_telemetry(&mut prefer_mod, &ctx_prefer);
    assert!(has_call_to(&prefer_mod, "caller", "Lib", "mid"));
    assert_eq!(rep_prefer.report.inline.calls_inlined_always, 0);

    // With `@inline always`, the same 11-node body expands under `NoInlineCost`.
    let (mut always_mod, always_gen) = make_mod(Some(InlineHint::Always), 1);
    let g_always = |m: &str, n: &str| (m == "Lib" && n == "mid").then(|| always_gen.clone());
    let ctx_always =
        OptimizeContext::minimal(&exported, &g_always, &arity, &lang, &builtin, &eval_cfg);
    let rep_always = optimize_with_telemetry(&mut always_mod, &ctx_always);
    assert!(!has_call_to(&always_mod, "caller", "Lib", "mid"));
    assert_eq!(rep_always.report.inline.calls_inlined_always, 1);
    assert!(rep_always.telemetry.inline.decisions.iter().any(|d| {
        d.callee == "Lib.mid"
            && d.policy == InlinePolicy::HintAlways
            && d.outcome == InlineDecisionOutcome::Accepted
    }));

    // Small module growth budget caps many `@inline always` sites deterministically.
    let small_budget = SmallBudgetCost {
        enabled: false,
        budget: InlineBudget {
            max_callee_nodes: 32,
            max_call_growth: 32,
            max_module_growth: 20,
        },
        work: InlineWorkBudget::default(),
    };
    let run_capped = || {
        let (mut m, g) = make_mod(Some(InlineHint::Always), 8);
        let gen_fn = |owner: &str, name: &str| (owner == "Lib" && name == "mid").then(|| g.clone());
        let ctx = OptimizeContext {
            exported: &exported,
            generics: &gen_fn,
            definitions: &gen_fn,
            arity: &arity,
            lang: &lang,
            builtin: &builtin,
            eval_config: &eval_cfg,
            primitives: &NoPrimitives,
            inline_cost: &small_budget,
            instances: &NoInstanceLookup,
            spans: &|_| {},
        };
        let rep = optimize_with_telemetry(&mut m, &ctx);
        (m, rep)
    };
    let (m1, r1) = run_capped();
    let (m2, r2) = run_capped();
    assert_eq!(m1, m2);
    assert_eq!(r1.report.inline, r2.report.inline);
    assert_eq!(r1.telemetry.inline, r2.telemetry.inline);
    assert!(r1.report.inline.calls_inlined_always >= 1);
    assert!(r1.report.inline.calls_inlined_always < 8);
    assert!(r1.report.inline.inline_node_growth <= 20);
    assert!(r1.report.inline.calls_declined_budget >= 1);
    assert!(has_call_to(&m1, "caller", "Lib", "mid"));
    assert!(r1.telemetry.inline.decisions.iter().any(|d| {
        d.callee == "Lib.mid"
            && d.policy == InlinePolicy::HintAlways
            && d.outcome == InlineDecisionOutcome::DeclinedSizeBudget
    }));
}

fn build_barrier_module(sp: Span) -> Module {
    let barrier_body = Expr::new(
        ExprKind::Storage(Box::new(StorageExpr {
            evidence: None,
            op: StorageOp::RegionParam { region: "s".into() },
            operands: vec![local("x", sp)],
        })),
        sp,
    );
    let sensitive_foreign = Item {
        kind: ItemKind::Foreign(Foreign {
            name: "secret_op".into(),
            source_name: None,
            mode: ForeignMode::Pure,
            binding: Binding::Module {
                from: "host".into(),
                name: "secretOp".into(),
            },
            stages: vec![false],
            dicts: 0,
            arity: 1,
            adapter: Adapter {
                words: vec![BackendAdapter {
                    name: "secret_sink".into(),
                    args: vec![],
                    span: sp,
                }],
                ..Adapter::default()
            },
            catch: None,
            type_params: vec![],
            ty: None,
        }),
        span: sp,
    };
    module(
        "App",
        vec![
            sensitive_foreign,
            value(
                "direct_rec",
                Some(InlineHint::Always),
                vec![param("x")],
                app(global("App", "direct_rec", sp), local("x", sp), sp),
            ),
            value(
                "ping",
                Some(InlineHint::Always),
                vec![param("x")],
                app(global("App", "pong", sp), local("x", sp), sp),
            ),
            value(
                "pong",
                Some(InlineHint::Always),
                vec![param("x")],
                app(global("App", "ping", sp), local("x", sp), sp),
            ),
            value(
                "cross_a",
                Some(InlineHint::Always),
                vec![param("x")],
                app(global("Lib", "cross_b", sp), local("x", sp), at(50, 55)),
            ),
            value(
                "has_barrier",
                Some(InlineHint::Always),
                vec![param("x")],
                barrier_body,
            ),
            value(
                "calls_secret",
                Some(InlineHint::Always),
                vec![param("x")],
                app(global("App", "secret_op", sp), local("x", sp), sp),
            ),
            value(
                "caller",
                None,
                vec![param("x")],
                add(
                    add(
                        app(global("App", "direct_rec", sp), local("x", sp), at(10, 14)),
                        app(global("App", "ping", sp), local("x", sp), at(15, 19)),
                        at(10, 19),
                    ),
                    add(
                        app(global("App", "has_barrier", sp), local("x", sp), at(20, 24)),
                        app(
                            global("App", "calls_secret", sp),
                            local("x", sp),
                            at(25, 29),
                        ),
                        at(20, 29),
                    ),
                    at(10, 29),
                ),
            ),
        ],
    )
}

#[test]
fn inline_always_declines_recursion_mutual_cycles_and_ineligible_barriers() {
    let sp = at(1, 2);
    let lang = Known::of(&[]);
    let mut m = build_barrier_module(sp);
    let cross_b = Generic {
        type_params: vec![],
        dicts: vec![],
        dict_constraints: vec![],
        body: Expr::new(
            ExprKind::Lambda {
                params: vec![param("x")],
                body: Box::new(app(global("App", "cross_a", sp), local("x", sp), sp)),
            },
            sp,
        ),
        projection: None,
        cases: Vec::new(),
        inline: Some(InlineHint::Always),
        optimize: None,
        no_alloc: None,
    };
    let exported = |_: &str| true;
    let generics =
        |owner: &str, name: &str| (owner == "Lib" && name == "cross_b").then(|| cross_b.clone());
    let arity = |owner: &str, name: &str| (owner == "Lib" && name == "cross_b").then_some(1);
    let builtin = |_: &str| false;
    let eval_cfg = EvalConfig::default();
    let ctx = OptimizeContext::minimal(&exported, &generics, &arity, &lang, &builtin, &eval_cfg);
    let rep = optimize_with_telemetry(&mut m, &ctx);

    assert!(has_call_to(&m, "caller", "App", "direct_rec"));
    assert!(has_call_to(&m, "caller", "App", "ping"));
    assert!(has_call_to(&m, "caller", "App", "has_barrier"));
    assert!(has_call_to(&m, "caller", "App", "calls_secret"));
    // Cross-module mutual cycle `App.cross_a -> Lib.cross_b -> App.cross_a` terminates
    // with `App.cross_a` still calling itself rather than unrolling forever.
    assert!(has_call_to(&m, "cross_a", "App", "cross_a"));
    assert!(rep.telemetry.inline.decisions.iter().any(|d| {
        d.callee == "App.direct_rec" && d.outcome == InlineDecisionOutcome::DeclinedRecursive
    }));
    assert!(rep.telemetry.inline.decisions.iter().any(|d| {
        d.callee == "App.ping" && d.outcome == InlineDecisionOutcome::DeclinedRecursive
    }));
    assert!(rep.telemetry.inline.decisions.iter().any(|d| {
        d.callee == "App.has_barrier" && d.outcome == InlineDecisionOutcome::DeclinedIneligible
    }));
    assert!(rep.telemetry.inline.decisions.iter().any(|d| {
        d.callee == "App.calls_secret" && d.outcome == InlineDecisionOutcome::DeclinedIneligible
    }));
}
