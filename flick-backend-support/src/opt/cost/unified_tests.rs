//! Unit tests for the unified call-site cost decision engine (#810):
//! separate work vs size budgets, cheap fast paths, bounded retries, single
//! expansion ownership, storage/owner barriers, and stats reporting.

use std::cell::Cell;
use std::collections::BTreeMap;

use flick_ir::{
    Arith, Arm, BinOp, Exports, Expr, ExprKind, FileId, Initialization, InlineHint, IrType, Item,
    ItemKind, Lit, Module, Num, Param, Pat, Span, Stage, StorageExpr, StorageOp, TypeRef,
};

use super::{
    CostScope, InlineBudget, InlineCost, InlineWorkBudget, ModuleInlineStats, NoInlineCost,
    OptimizeContext,
};
use crate::Known;
use crate::dict_norm::NoInstanceLookup;
use crate::opt::eval::{EvalConfig, NoPrimitives};
use crate::opt::{Generic, optimize_with_cost, optimize_with_telemetry};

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

fn typed(kind: ExprKind, span: Span, ty: TypeRef) -> Expr {
    Expr::with_ty(kind, span, Some(ty))
}

fn local(name: &str, span: Span) -> Expr {
    typed(ExprKind::Local(name.into()), span, int_ty())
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
        int_ty(),
    )
}

fn add_ints(lhs: Expr, rhs: Expr, span: Span) -> Expr {
    let op = BinOp::Arith(Arith::Add, Num::Int);
    typed(
        ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)),
        span,
        int_ty(),
    )
}

fn bind_param(name: &str) -> Param {
    Param {
        pat: Pat::Bind(name.into()),
        stage: Stage::Pure,
        ty: Some(int_ty()),
        binder_types: vec![(name.into(), int_ty())],
    }
}

/// 9-node arithmetic chain (> `SMALL = 8`), so only `SingleUsePrivate` or
/// target `InlineCost` can inline it.
fn medium_body(param: &str) -> Expr {
    let sp = at(1, 2);
    let p = || local(param, sp);
    let s1 = add_ints(p(), p(), sp);
    let s2 = add_ints(s1, p(), sp);
    let s3 = add_ints(s2, p(), sp);
    add_ints(s3, p(), sp)
}

fn value_item(name: &str, params: Vec<Param>, body: Expr) -> Item {
    Item {
        kind: ItemKind::Value {
            name: name.into(),
            type_params: vec![],
            dicts: vec![],
            dict_constraints: vec![],
            ty: None,
            inline: None,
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

fn test_module(items: Vec<Item>) -> Module {
    Module {
        builtin: false,
        name: "App".into(),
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

struct ConfigurableCost {
    size_budget: InlineBudget,
    work_budget: InlineWorkBudget,
    savings: u32,
    invocations: Cell<u32>,
}

impl InlineCost for ConfigurableCost {
    fn is_enabled(&self) -> bool {
        true
    }

    fn budget(&self) -> InlineBudget {
        self.size_budget
    }

    fn work_budget(&self) -> InlineWorkBudget {
        self.work_budget
    }

    fn boundary_savings(&self, _call: &Expr, _inlined: &Expr, _scope: &CostScope<'_>) -> u32 {
        self.invocations.set(self.invocations.get() + 1);
        self.savings
    }
}

fn run_with(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    cost: &dyn InlineCost,
) -> ModuleInlineStats {
    let known = Known::of(&[]);
    let eval_config = EvalConfig::default();
    let ctx = OptimizeContext {
        exported,
        generics: &|_: &str, _: &str| None,
        definitions: &|_: &str, _: &str| None,
        arity: &|_, _| None,
        lang: &known,
        builtin: &|_| false,
        eval_config: &eval_config,
        primitives: &NoPrimitives,
        inline_cost: cost,
        instances: &NoInstanceLookup,
        spans: &|_| {},
    };
    optimize_with_cost(module, &ctx).inline
}

#[test]
fn work_budget_and_size_budget_are_tracked_and_enforced_separately() {
    let helper = value_item("helper", vec![bind_param("x")], medium_body("x"));
    let c1 = app(
        global("App", "helper", at(10, 20)),
        local("a", at(15, 16)),
        at(10, 20),
    );
    let c2 = app(
        global("App", "helper", at(30, 40)),
        local("b", at(35, 36)),
        at(30, 40),
    );
    let entry = value_item(
        "entry",
        vec![bind_param("a"), bind_param("b")],
        add_ints(c1, c2, at(10, 40)),
    );

    // Generous size budget, tight trial count (max_trials = 1): accepts first
    // call and declines second on work budget without touching size declines.
    let mut m_trials = test_module(vec![helper.clone(), entry.clone()]);
    let trial_capped = ConfigurableCost {
        size_budget: InlineBudget::default(),
        work_budget: InlineWorkBudget {
            max_trials: 1,
            max_trial_work: 16_384,
            max_failed_retries: 2,
        },
        savings: 4,
        invocations: Cell::new(0),
    };
    let s1 = run_with(&mut m_trials, &|_| true, &trial_capped);
    assert_eq!(s1.calls_inlined, 1);
    assert_eq!(s1.trials_run, 1);
    assert_eq!(s1.calls_declined_budget, 0);
    assert!(s1.calls_declined_work_budget >= 1);

    // Zero trial work budget rejects all speculative trials cleanly.
    let mut m_work = test_module(vec![helper, entry]);
    let work_capped = ConfigurableCost {
        size_budget: InlineBudget::default(),
        work_budget: InlineWorkBudget {
            max_trials: 512,
            max_trial_work: 1,
            max_failed_retries: 2,
        },
        savings: 4,
        invocations: Cell::new(0),
    };
    let s2 = run_with(&mut m_work, &|_| true, &work_capped);
    assert_eq!(s2.calls_inlined, 0);
    assert_eq!(s2.trials_run, 0);
    assert_eq!(s2.calls_declined_budget, 0);
    assert!(s2.calls_declined_work_budget >= 2);
}

#[test]
fn cheap_fast_paths_bypass_speculative_work_budget() {
    // Small helper (`x + x`, 3 nodes), single-use private helper (9 nodes),
    // and exported entry calling both.
    let tiny = value_item(
        "tiny",
        vec![bind_param("x")],
        add_ints(local("x", at(1, 2)), local("x", at(3, 4)), at(1, 4)),
    );
    let private_once = value_item("private_once", vec![bind_param("y")], medium_body("y"));
    let c_tiny = app(
        global("App", "tiny", at(10, 15)),
        local("n", at(12, 13)),
        at(10, 15),
    );
    let c_once = app(
        global("App", "private_once", at(20, 25)),
        local("n", at(22, 23)),
        at(20, 25),
    );
    let entry = value_item(
        "entry",
        vec![bind_param("n")],
        add_ints(c_tiny, c_once, at(10, 25)),
    );
    let mut module = test_module(vec![tiny, private_once, entry]);

    // Even with zero speculative work budget, cheap fast paths still inline.
    let zero_work = ConfigurableCost {
        size_budget: InlineBudget::default(),
        work_budget: InlineWorkBudget {
            max_trials: 0,
            max_trial_work: 0,
            max_failed_retries: 0,
        },
        savings: 4,
        invocations: Cell::new(0),
    };
    let stats = run_with(&mut module, &|n| n != "private_once", &zero_work);
    assert_eq!(stats.calls_inlined_small, 1);
    assert_eq!(stats.calls_inlined_once, 1);
    assert_eq!(stats.trials_run, 0);
    assert_eq!(stats.total_calls_inlined(), 2);
    assert_eq!(zero_work.invocations.get(), 0);
    // Single-use private helper is deleted after inlining.
    assert!(
        !module
            .items
            .iter()
            .any(|i| matches!(&i.kind, ItemKind::Value { name, .. } if name == "private_once")),
        "single-use private callee should be removed once inlined"
    );
}

#[test]
fn declined_speculative_call_is_not_retried_unchanged_across_rounds() {
    let helper = value_item("helper", vec![bind_param("x")], medium_body("x"));
    let call = app(
        global("App", "helper", at(10, 20)),
        local("a", at(15, 16)),
        at(10, 20),
    );
    // Include a sibling constant fold so round 1 marks `entry` dirty and round 2
    // revisits `entry`, proving the per-site retry tracker skips the unchanged call.
    let sibling_fold = add_ints(
        Expr::new(ExprKind::Lit(Lit::Int(1)), at(21, 22)),
        Expr::new(ExprKind::Lit(Lit::Int(2)), at(23, 24)),
        at(21, 24),
    );
    let entry = value_item(
        "entry",
        vec![bind_param("a")],
        add_ints(call, sibling_fold, at(10, 25)),
    );
    let mut module = test_module(vec![helper, entry]);

    let zero_savings = ConfigurableCost {
        size_budget: InlineBudget::default(),
        work_budget: InlineWorkBudget::default(),
        savings: 0,
        invocations: Cell::new(0),
    };
    let stats = run_with(&mut module, &|_| true, &zero_savings);
    assert_eq!(zero_savings.invocations.get(), 1);
    assert_eq!(stats.trials_run, 1);
    assert_eq!(stats.calls_declined_cost, 1);
    assert!(
        stats.calls_declined_work_budget >= 1,
        "second round should skip unchanged failed call via retry tracker: {stats:?}"
    );
}

#[test]
fn multi_use_private_callee_is_retained_under_no_inline_cost() {
    let helper = value_item("helper", vec![bind_param("x")], medium_body("x"));
    let c1 = app(
        global("App", "helper", at(10, 20)),
        local("a", at(15, 16)),
        at(10, 20),
    );
    let c2 = app(
        global("App", "helper", at(30, 40)),
        local("b", at(35, 36)),
        at(30, 40),
    );
    let entry = value_item(
        "entry",
        vec![bind_param("a"), bind_param("b")],
        add_ints(c1, c2, at(10, 40)),
    );
    let mut module = test_module(vec![helper, entry]);
    let stats = run_with(&mut module, &|n| n == "entry", &NoInlineCost);
    assert_eq!(stats.calls_inlined_once, 0);
    assert_eq!(stats.calls_inlined_small, 0);
    assert_eq!(stats.total_calls_inlined(), 0);
    assert!(
        module
            .items
            .iter()
            .any(|i| matches!(&i.kind, ItemKind::Value { name, .. } if name == "helper")),
        "multi-use private callee must stay in module when not inlined"
    );
}

#[test]
fn storage_bodies_and_owner_brackets_are_never_inlined_by_cost_trials() {
    let borrow = Expr::new(
        ExprKind::Storage(Box::new(StorageExpr {
            evidence: None,
            op: StorageOp::Borrow {
                region: "r0".into(),
            },
            operands: vec![local("x", at(1, 2))],
        })),
        at(1, 2),
    );
    let with_borrow = value_item("with_borrow", vec![bind_param("x")], borrow);
    let tiny = value_item(
        "tiny",
        vec![bind_param("x")],
        add_ints(local("x", at(3, 4)), local("x", at(5, 6)), at(3, 6)),
    );
    let owned_call = Expr::new(
        ExprKind::WithOwnerEvidence(
            Box::new(local("owner", at(7, 8))),
            Box::new(app(
                global("App", "tiny", at(9, 12)),
                local("n", at(10, 11)),
                at(9, 12),
            )),
        ),
        at(7, 12),
    );
    let borrow_call = app(
        global("App", "with_borrow", at(13, 18)),
        local("n", at(15, 16)),
        at(13, 18),
    );
    let entry = value_item(
        "entry",
        vec![bind_param("owner"), bind_param("n")],
        add_ints(owned_call, borrow_call, at(7, 18)),
    );
    let mut module = test_module(vec![with_borrow, tiny, entry]);
    let eager = ConfigurableCost {
        size_budget: InlineBudget::default(),
        work_budget: InlineWorkBudget::default(),
        savings: 10,
        invocations: Cell::new(0),
    };
    let stats = run_with(&mut module, &|_| true, &eager);
    assert_eq!(stats.total_calls_inlined(), 0);
    let rendered = format!("{:?}", module.items[2]);
    assert!(
        rendered.contains("\"with_borrow\"") && rendered.contains("\"tiny\""),
        "storage body and owned bracket call must stay intact: {rendered}"
    );
}

#[test]
fn projection_fast_path_counts_and_skips_speculative_trials() {
    let proj_body = Expr::new(
        ExprKind::Field(
            Box::new(Expr::new(ExprKind::Local("r".into()), at(1, 2))),
            "x".to_owned().into(),
        ),
        at(1, 3),
    );
    let get_x = value_item("get_x", vec![bind_param("r")], proj_body);
    let call = app(
        global("App", "get_x", at(10, 15)),
        Expr::new(ExprKind::Lit(Lit::Int(1)), at(12, 13)),
        at(10, 15),
    );
    let entry = value_item("entry", vec![bind_param("n")], call);
    let mut module = test_module(vec![get_x, entry]);
    let eager = ConfigurableCost {
        size_budget: InlineBudget::default(),
        work_budget: InlineWorkBudget::default(),
        savings: 10,
        invocations: Cell::new(0),
    };
    let stats = run_with(&mut module, &|_| true, &eager);
    assert_eq!(stats.calls_inlined_projection, 1);
    assert_eq!(stats.trials_run, 0);
}

#[test]
fn builtin_identity_confers_no_ordinary_inlining_privilege() {
    let sp = at(1, 2);
    let lang = Known::of(&[]);
    let ext_small = Generic {
        type_params: vec![],
        dicts: vec![],
        dict_constraints: vec![],
        body: Expr::new(
            ExprKind::Lambda {
                params: vec![bind_param("x")],
                body: Box::new(add_ints(
                    local("x", sp),
                    typed(ExprKind::Lit(Lit::Int(1)), sp, int_ty()),
                    sp,
                )),
            },
            sp,
        ),
        projection: None,
        cases: Vec::new(),
        inline: None,
        optimize: None,
        no_alloc: None,
    };
    let ext_hinted = Generic {
        inline: Some(InlineHint::Prefer),
        ..ext_small.clone()
    };
    let make_app = || {
        test_module(vec![
            value_item(
                "pair",
                vec![bind_param("x")],
                Expr::new(ExprKind::Tuple(vec![medium_body("x"), local("x", sp)]), sp),
            ),
            value_item(
                "caller",
                vec![bind_param("x")],
                add_ints(
                    add_ints(
                        app(global("Lib", "small", sp), local("x", sp), at(10, 14)),
                        app(global("Lib", "hinted", sp), local("x", sp), at(15, 19)),
                        at(10, 19),
                    ),
                    Expr::new(
                        ExprKind::Match(
                            Box::new(app(global("App", "pair", sp), local("x", sp), at(20, 24))),
                            vec![Arm {
                                pat: Pat::Tuple(vec![Pat::Bind("a".into()), Pat::Wild]),
                                guard: None,
                                body: local("a", sp),
                                binder_types: vec![],
                            }],
                        ),
                        at(20, 30),
                    ),
                    at(10, 30),
                ),
            ),
        ])
    };
    let run = |is_builtin: bool| {
        let mut m = make_app();
        let exported = |_: &str| true;
        let generics = |owner: &str, name: &str| match (owner, name) {
            ("Lib", "small") => Some(ext_small.clone()),
            ("Lib", "hinted") => Some(ext_hinted.clone()),
            _ => None,
        };
        let arity = |owner: &str, name: &str| {
            (owner == "Lib" && matches!(name, "small" | "hinted")).then_some(1)
        };
        let builtin = |_: &str| is_builtin;
        let eval_cfg = EvalConfig::default();
        let ctx =
            OptimizeContext::minimal(&exported, &generics, &arity, &lang, &builtin, &eval_cfg);
        let rep = optimize_with_telemetry(&mut m, &ctx);
        (m, rep)
    };

    let (m_user, r_user) = run(false);
    let (m_builtin, r_builtin) = run(true);
    assert_eq!(m_user, m_builtin);
    assert_eq!(r_user.report.inline, r_builtin.report.inline);
    assert_eq!(r_user.telemetry.inline, r_builtin.telemetry.inline);
    let rendered = format!("{:?}", m_builtin.items[1]);
    assert!(
        rendered.contains("\"small\"")
            && rendered.contains("\"pair\"")
            && !rendered.contains("\"hinted\""),
        "only @inline-hinted foreign callee should expand regardless of builtin: {rendered}"
    );
}
