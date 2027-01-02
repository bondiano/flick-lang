use std::cell::Cell;
use std::collections::BTreeMap;

use flick_ir::{
    Arith, BinOp, Exports, Expr, ExprKind, FileId, Initialization, IrType, Item, ItemKind, Lit,
    Module, Num, Param, Pat, Span, Stage, Stmt, TypeRef,
};

use super::{
    CostScope, InlineBudget, InlineCost, ModuleInlineStats, NoInlineCost, OptimizeContext,
};
use crate::Known;
use crate::dict_norm::NoInstanceLookup;
use crate::opt::eval::{EvalConfig, NoPrimitives};
use crate::opt::optimize_with_cost;

fn at() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn int_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Int".into(),
        args: vec![],
    })
}

fn var_ty(name: &str) -> TypeRef {
    TypeRef::new(IrType::Var(name.into()))
}

fn expr(kind: ExprKind) -> Expr {
    Expr::new(kind, at())
}

fn typed(kind: ExprKind, ty: TypeRef) -> Expr {
    let mut e = expr(kind);
    e.ty = Some(ty);
    e
}

fn int_lit(n: i32) -> Expr {
    typed(ExprKind::Lit(Lit::Int(n)), int_ty())
}

fn local(name: &str, ty: TypeRef) -> Expr {
    typed(ExprKind::Local(name.into()), ty)
}

fn global(module: &str, name: &str, type_args: Vec<TypeRef>) -> Expr {
    expr(ExprKind::Global {
        module: module.into(),
        name: name.into(),
        type_args,
    })
}

fn app(func: Expr, arg: Expr, arg_first: bool, ty: TypeRef) -> Expr {
    typed(
        ExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first,
        },
        ty,
    )
}

fn add_ints(lhs: Expr, rhs: Expr) -> Expr {
    let op = BinOp::Arith(Arith::Add, Num::Int);
    typed(ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)), int_ty())
}

fn bind_param(name: &str, ty: TypeRef) -> Param {
    Param {
        pat: Pat::Bind(name.into()),
        stage: Stage::Pure,
        ty: Some(ty.clone()),
        binder_types: vec![(name.into(), ty)],
    }
}

fn wild_param() -> Param {
    Param {
        pat: Pat::Wild,
        stage: Stage::Pure,
        ty: None,
        binder_types: vec![],
    }
}

/// Builds an arithmetic chain bigger than the default 8-node unconditional inline threshold
/// (`size == 9` for 5 operands) so only `CostRound` can inline it.
fn medium_helper_body(param: &str, ty: &TypeRef) -> Expr {
    let p = || local(param, ty.clone());
    let s1 = add_ints(p(), p());
    let s2 = add_ints(s1, p());
    let s3 = add_ints(s2, p());
    add_ints(s3, p())
}

fn value_item(name: &str, type_params: Vec<String>, params: Vec<Param>, body: Expr) -> Item {
    let lam = expr(ExprKind::Lambda {
        params,
        body: Box::new(body),
    });
    Item {
        kind: ItemKind::Value {
            name: name.into(),
            type_params,
            dicts: vec![],
            dict_constraints: vec![],
            ty: None,
            inline: None,
            optimize: None,
            body: lam,
        },
        span: at(),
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

struct MockCost {
    budget: InlineBudget,
    savings: u32,
    invocations: Cell<u32>,
}

impl InlineCost for MockCost {
    fn is_enabled(&self) -> bool {
        true
    }

    fn budget(&self) -> InlineBudget {
        self.budget
    }

    fn boundary_savings(&self, _call: &Expr, _inlined: &Expr, _scope: &CostScope<'_>) -> u32 {
        self.invocations.set(self.invocations.get() + 1);
        self.savings
    }
}

fn run_opt(module: &mut Module, cost: &dyn InlineCost) -> ModuleInlineStats {
    let known = Known::of(&[]);
    let eval_config = EvalConfig::default();
    let ctx = OptimizeContext {
        exported: &|_| true,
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
fn no_inline_cost_is_a_strict_no_op() {
    let helper = value_item(
        "helper",
        vec![],
        vec![bind_param("x", int_ty())],
        medium_helper_body("x", &int_ty()),
    );
    let call = app(
        global("App", "helper", vec![]),
        local("a", int_ty()),
        false,
        int_ty(),
    );
    let entry = value_item("entry", vec![], vec![bind_param("a", int_ty())], call);
    let mut m_default = test_module(vec![helper, entry]);
    let mut m_zero = m_default.clone();

    let stats_default = run_opt(&mut m_default, &NoInlineCost);
    assert_eq!(stats_default.calls_inlined, 0);
    assert_eq!(stats_default.calls_declined_budget, 0);
    assert_eq!(stats_default.inline_node_growth, 0);

    let zero_cost = MockCost {
        budget: InlineBudget::default(),
        savings: 0,
        invocations: Cell::new(0),
    };
    let stats_zero = run_opt(&mut m_zero, &zero_cost);
    assert!(zero_cost.invocations.get() > 0);
    assert_eq!(stats_zero.calls_inlined, 0);
    assert_eq!(m_default, m_zero);
}

#[test]
fn per_call_and_per_module_budgets_gate_inlining() {
    let helper = value_item(
        "helper",
        vec![],
        vec![bind_param("x", int_ty())],
        medium_helper_body("x", &int_ty()),
    );
    let c1 = app(
        global("App", "helper", vec![]),
        local("a", int_ty()),
        false,
        int_ty(),
    );
    let c2 = app(
        global("App", "helper", vec![]),
        local("b", int_ty()),
        false,
        int_ty(),
    );
    let entry = value_item(
        "entry",
        vec![],
        vec![bind_param("a", int_ty()), bind_param("b", int_ty())],
        add_ints(c1, c2),
    );

    // Tight per-call growth budget declines both calls.
    let mut m_tight_call = test_module(vec![helper.clone(), entry.clone()]);
    let tight_call = MockCost {
        budget: InlineBudget {
            max_callee_nodes: 32,
            max_call_growth: 2,
            max_module_growth: 100,
        },
        savings: 4,
        invocations: Cell::new(0),
    };
    let s1 = run_opt(&mut m_tight_call, &tight_call);
    assert_eq!(s1.calls_inlined, 0);
    assert!(s1.calls_declined_budget >= 2);

    // Module growth budget of 10 fits the first call (growth ~7) and declines the second.
    let mut m_capped = test_module(vec![helper, entry]);
    let capped = MockCost {
        budget: InlineBudget {
            max_callee_nodes: 32,
            max_call_growth: 32,
            max_module_growth: 10,
        },
        savings: 4,
        invocations: Cell::new(0),
    };
    let s2 = run_opt(&mut m_capped, &capped);
    assert_eq!(s2.calls_inlined, 1);
    assert!(s2.calls_declined_budget >= 1);
    assert!(s2.inline_node_growth <= 10);
}

#[test]
fn direct_and_mutual_recursion_are_never_inlined() {
    let self_call = app(
        global("App", "self_rec", vec![]),
        local("x", int_ty()),
        false,
        int_ty(),
    );
    let self_rec = value_item(
        "self_rec",
        vec![],
        vec![bind_param("x", int_ty())],
        add_ints(medium_helper_body("x", &int_ty()), self_call),
    );
    let call_b = app(
        global("App", "mut_b", vec![]),
        local("x", int_ty()),
        false,
        int_ty(),
    );
    let mut_a = value_item(
        "mut_a",
        vec![],
        vec![bind_param("x", int_ty())],
        add_ints(medium_helper_body("x", &int_ty()), call_b),
    );
    let call_a = app(
        global("App", "mut_a", vec![]),
        local("y", int_ty()),
        false,
        int_ty(),
    );
    let mut_b = value_item(
        "mut_b",
        vec![],
        vec![bind_param("y", int_ty())],
        add_ints(medium_helper_body("y", &int_ty()), call_a),
    );
    let entry_body = add_ints(
        app(
            global("App", "self_rec", vec![]),
            int_lit(1),
            false,
            int_ty(),
        ),
        app(global("App", "mut_a", vec![]), int_lit(2), false, int_ty()),
    );
    let entry = value_item("entry", vec![], vec![wild_param()], entry_body);

    let mut module = test_module(vec![self_rec, mut_a, mut_b, entry]);
    let eager = MockCost {
        budget: InlineBudget::default(),
        savings: 10,
        invocations: Cell::new(0),
    };
    let stats = run_opt(&mut module, &eager);
    assert_eq!(stats.calls_inlined, 0);
}

#[test]
fn piped_effectful_arguments_keep_source_evaluation_order_and_concrete_types() {
    let a_var = var_ty("a");
    let body = Expr {
        kind: ExprKind::Block(
            vec![Stmt::let_typed(
                Pat::Bind("keep".into()),
                vec![("keep".into(), a_var.clone())],
                local("second", a_var.clone()),
            )],
            Box::new(add_ints(
                add_ints(local("first", a_var.clone()), local("keep", a_var.clone())),
                add_ints(
                    add_ints(local("first", a_var.clone()), local("keep", a_var.clone())),
                    local("keep", a_var.clone()),
                ),
            )),
        ),
        span: at(),
        ty: Some(int_ty()),
    };
    let helper = value_item(
        "pair_pick",
        vec!["a".into()],
        vec![
            bind_param("first", a_var.clone()),
            bind_param("second", a_var),
        ],
        body,
    );

    let eff = |tag: &str| {
        typed(
            ExprKind::App {
                func: Box::new(global("Host", tag, vec![])),
                arg: Box::new(int_lit(0)),
                stage: Stage::Runtime,
                arg_first: false,
            },
            int_ty(),
        )
    };
    // `eff "piped_rhs" |> pair_pick (eff "first_arg")` evaluates `piped_rhs` BEFORE `first_arg`.
    let partial = app(
        global("App", "pair_pick", vec![int_ty()]),
        eff("first_arg"),
        false,
        int_ty(),
    );
    let piped_call = app(partial, eff("piped_rhs"), true, int_ty());
    let entry = value_item("entry", vec![], vec![wild_param()], piped_call);

    let mut module = test_module(vec![helper, entry]);
    let eager = MockCost {
        budget: InlineBudget::default(),
        savings: 4,
        invocations: Cell::new(0),
    };
    let stats = run_opt(&mut module, &eager);
    assert_eq!(stats.calls_inlined, 1);
    assert_eq!(stats.boundary_cost_saved, 4);

    let exported_poly = format!("{:?}", module.items[0]);
    assert!(
        exported_poly.contains("Var(\"a\")"),
        "exported polymorphic function must preserve its public ABI: {exported_poly}"
    );
    let rendered = format!("{:?}", module.items[1]);
    let pos_piped = rendered.find("\"piped_rhs\"").expect("piped arg kept");
    let pos_first = rendered.find("\"first_arg\"").expect("first arg kept");
    assert!(
        pos_piped < pos_first,
        "piped argument must evaluate before curried argument: {rendered}"
    );
    assert_eq!(rendered.matches("\"piped_rhs\"").count(), 1);
    assert_eq!(rendered.matches("\"first_arg\"").count(), 1);
    assert!(
        !rendered.contains("Var(\"a\")"),
        "all type variables in inlined body must instantiate to concrete types: {rendered}"
    );
}
