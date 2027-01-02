//! Unit tests for materializing known top-level records of functions and
//! beta-ready lambda propagation (#1052).

use std::collections::HashSet;

use flick_ir::{
    Arith, BinOp, Dict, ExprKind, ItemKind, Lit, Num, Param, Pat, RecordField, Stage, Stmt,
};

use super::super::materialize::expr_cost;
use super::{app, bin, ctor, empty_module, ex, global, int, lam, local, val_item};
use crate::Known;
use crate::dict_norm::NoInstanceLookup;
use crate::opt::eval::{
    DefTable, DictEnv, Env, EvalBudget, EvalConfig, EvalOutcome, NoPrimitives, StopReason, evaluate,
};
use crate::opt::{Generic, optimize_with_eval, simplify};

#[test]
fn top_level_records_of_closures_materialize_with_distinct_captures_and_collapse() {
    let make_pair = lam(
        &["k"],
        ex(ExprKind::Record(vec![
            (
                "get".into(),
                lam(
                    &["x"],
                    bin(BinOp::Arith(Arith::Add, Num::Int), local("x"), local("k")),
                ),
            ),
            ("tag".into(), local("k")),
        ])),
    );
    let rec_a = app(global("App", "make"), int(10));
    let rec_b = app(global("App", "make"), int(20));
    let read_get = lam(
        &["r", "x"],
        app(
            ex(ExprKind::Field(
                Box::new(local("r")),
                RecordField::from("get".to_owned()),
            )),
            local("x"),
        ),
    );
    let use_both = bin(
        BinOp::Arith(Arith::Add, Num::Int),
        app(app(global("App", "apply"), global("App", "rec_a")), int(5)),
        app(app(global("App", "apply"), global("App", "rec_b")), int(5)),
    );
    let mut module = empty_module(
        "App",
        vec![
            val_item("make", make_pair),
            val_item("rec_a", rec_a),
            val_item("rec_b", rec_b),
            val_item("apply", read_get),
            val_item("use_both", use_both),
        ],
    );
    let known = Known::of(&[]);
    let generics = |_: &str, _: &str| None;
    let arity = |_: &str, _: &str| None;
    let counters = optimize_with_eval(
        &mut module,
        &|n| matches!(n, "rec_a" | "rec_b" | "use_both"),
        &generics,
        &arity,
        &known,
        &|_| false,
        &EvalConfig::default(),
        &NoPrimitives,
    );
    assert!(counters.success >= 2, "{counters:?}");
    let find_body = |name: &str| {
        module
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Value { name: n, body, .. } if n == name => Some(body),
                _ => None,
            })
            .expect("item present")
    };
    assert!(
        matches!(find_body("use_both").kind, ExprKind::Lit(Lit::Int(40))),
        "expected 15 + 25 = 40, got {:?}",
        find_body("use_both")
    );
    // `rec_a` and `rec_b` stay materialized independently as records containing closures.
    assert!(matches!(find_body("rec_a").kind, ExprKind::Record(_)));
    assert!(matches!(find_body("rec_b").kind, ExprKind::Record(_)));
    assert_ne!(
        expr_cost(find_body("rec_a")).bytes,
        0,
        "expected preserved literal payload in rec_a"
    );
}

/// `{ run = large }.run` is `large` of another module, not its code.
#[test]
fn a_large_named_function_is_written_back_as_its_name() {
    let grown = (0..12).fold(local("n"), |sum, _| {
        bin(BinOp::Arith(Arith::Add, Num::Int), sum, local("n"))
    });
    let parts = ex(ExprKind::Record(vec![(
        "run".into(),
        global("Ext", "large"),
    )]));
    let run = ex(ExprKind::Field(
        Box::new(app(global("App", "id"), parts)),
        RecordField::from("run".to_owned()),
    ));
    let mut module = empty_module(
        "App",
        vec![
            val_item("id", lam(&["r"], local("r"))),
            val_item("use", lam(&["n"], app(run, local("n")))),
        ],
    );
    let large = lam(&["n"], grown);
    let generics = move |owner: &str, name: &str| {
        (owner == "Ext" && name == "large").then(|| Generic {
            type_params: vec![],
            dicts: vec![],
            dict_constraints: vec![],
            body: large.clone(),
            projection: None,
            cases: vec![],
            inline: None,
            optimize: None,
            no_alloc: None,
        })
    };
    optimize_with_eval(
        &mut module,
        &|_| true,
        &generics,
        &|_, _| None,
        &Known::of(&[]),
        &|_| false,
        &EvalConfig::default(),
        &NoPrimitives,
    );
    let ItemKind::Value { body, .. } = &module.items[1].kind else {
        panic!("`use` is a value");
    };
    let call = lam(&["n"], app(global("Ext", "large"), local("n")));
    assert_eq!(body.kind, call.kind);
}

/// `{ put = fun x -> wrap x }` with a constructor for `wrap`.
#[test]
fn a_constructor_that_a_function_keeps_is_written_back() {
    let wrapped = ExprKind::Con(ctor("App", "Box", "Box", 1));
    let make = lam(
        &["wrap"],
        ex(ExprKind::Record(vec![(
            "put".into(),
            lam(&["x"], app(local("wrap"), local("x"))),
        )])),
    );
    let put = ex(ExprKind::Field(
        Box::new(app(global("App", "make"), ex(wrapped.clone()))),
        RecordField::from("put".to_owned()),
    ));
    let mut module = empty_module(
        "App",
        vec![
            val_item("make", make),
            val_item("use", lam(&["n"], app(put, local("n")))),
        ],
    );
    optimize_with_eval(
        &mut module,
        &|_| true,
        &|_: &str, _: &str| None,
        &|_, _| None,
        &Known::of(&[]),
        &|_| false,
        &EvalConfig::default(),
        &NoPrimitives,
    );
    let ItemKind::Value { body, .. } = &module.items[1].kind else {
        panic!("`use` is a value");
    };
    let ExprKind::Lambda { body, .. } = &body.kind else {
        panic!("`use` is a function, got {body:?}");
    };
    let ExprKind::App { func, arg, .. } = &body.kind else {
        panic!("only the constructor is left, got {body:?}");
    };
    assert_eq!(func.kind, wrapped);
    assert_eq!(arg.kind, ExprKind::Local("n".into()));
}

/// `(fun (Pair a b) -> a + b) p` is `{ let Pair a b = p; a + b }`.
#[test]
fn a_call_of_a_function_that_takes_its_argument_apart_is_a_destructuring() {
    let names = || vec![Pat::Bind("a".into()), Pat::Bind("b".into())];
    let pair = Pat::Con(ctor("App", "Pair", "Pair", 2), names());
    let sum = bin(BinOp::Arith(Arith::Add, Num::Int), local("a"), local("b"));
    let apart = ex(ExprKind::Lambda {
        params: vec![Param {
            pat: pair.clone(),
            stage: Stage::Pure,
            ty: None,
            binder_types: Vec::new(),
        }],
        body: Box::new(sum.clone()),
    });
    let mut call = app(apart, local("p"));
    simplify(&mut call, &Known::of(&[]));
    assert_eq!(
        call.kind,
        ExprKind::Block(vec![Stmt::let_bind(pair, local("p"))], Box::new(sum))
    );
}

#[test]
fn beta_ready_lambda_moves_into_single_branch_and_collapses() {
    let mut expr = ex(ExprKind::Block(
        vec![
            Stmt::let_bind(
                Pat::Bind("f".into()),
                lam(
                    &["a", "b"],
                    bin(BinOp::Arith(Arith::Add, Num::Int), local("a"), local("b")),
                ),
            ),
            Stmt::let_bind(Pat::Bind("flag".into()), local("cond")),
        ],
        Box::new(ex(ExprKind::If(
            Box::new(local("flag")),
            Box::new(app(app(local("f"), int(3)), int(4))),
            Box::new(int(0)),
        ))),
    ));
    let known = Known::of(&[]);
    simplify(&mut expr, &known);
    let ExprKind::If(_, then_branch, _) = &expr.kind else {
        panic!("expected block around `f` to vanish, leaving `If`, got {expr:?}");
    };
    assert!(
        matches!(then_branch.kind, ExprKind::Lit(Lit::Int(7))),
        "expected beta + fold to reduce branch to 7, got {then_branch:?}"
    );
}

#[test]
fn closure_materialization_rejects_free_mutable_var_and_private_external_dict_value() {
    use super::super::materialize::{
        ClosureContext, MaterializeContext, MaterializeLimits, materialize_with_closures,
    };

    let known = Known::of(&[]);
    let visible_ctors = HashSet::new();
    let visible_globals = HashSet::new();
    let mat_ctx = MaterializeContext {
        current_module: "App",
        lang: &known,
        visible_external_ctors: &visible_ctors,
    };
    let limits = MaterializeLimits::from_config(&EvalConfig::default());

    // A closure referencing a free mutable `Var` must decline materialization.
    let mut defs = DefTable::default();
    let var_closure_expr = lam(
        &["x"],
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            local("x"),
            ex(ExprKind::Var("m".into())),
        ),
    );
    let mut budget = EvalBudget::new(&EvalConfig::default(), 20_000);
    let EvalOutcome::Known(var_closure) = evaluate(
        &var_closure_expr,
        &defs,
        Env::default(),
        DictEnv::default(),
        &known,
        &NoPrimitives,
        &mut budget,
    ) else {
        panic!("lambda must evaluate to closure");
    };
    let mut fresh = 0;
    let export_generics = |_: &str, _: &str| None;
    let mut cctx = ClosureContext {
        fresh: &mut fresh,
        export_generics: &export_generics,
        visible_external_globals: &visible_globals,
        names: &NoInstanceLookup,
        preserve_types: false,
    };
    assert_eq!(
        materialize_with_closures(&var_closure, super::sp(0, 1), &mat_ctx, &mut cctx, limits)
            .expect_err("free mutable var closure must decline materialization"),
        StopReason::Unmaterializable
    );

    // A closure capturing an unexported external `Dict::Value` must decline materialization.
    let dict_closure_expr = ex(ExprKind::Dicts(
        Box::new(ex(ExprKind::Abstract(
            vec!["$d".into()],
            Box::new(lam(
                &["x"],
                app(
                    ex(ExprKind::Method {
                        dict: Dict::Given("$d".into()),
                        name: "show".into(),
                        type_args: Vec::new(),
                    }),
                    local("x"),
                ),
            )),
        ))),
        vec![Dict::Value {
            module: "Other".into(),
            name: "private_dict".into(),
        }],
    ));
    defs.insert_value("App", "holder", vec![], dict_closure_expr);
    let call = global("App", "holder");
    let mut budget = EvalBudget::new(&EvalConfig::default(), 20_000);
    let EvalOutcome::Known(dict_closure) = evaluate(
        &call,
        &defs,
        Env::default(),
        DictEnv::default(),
        &known,
        &NoPrimitives,
        &mut budget,
    ) else {
        panic!("dict-applied lambda must evaluate to closure");
    };
    assert_eq!(
        materialize_with_closures(&dict_closure, super::sp(0, 1), &mat_ctx, &mut cctx, limits)
            .expect_err("private external dict value closure must decline materialization"),
        StopReason::Unmaterializable
    );
}

#[test]
fn closure_materialization_instantiates_dict_apply_parameters() {
    use super::super::materialize::{
        ClosureContext, MaterializeContext, MaterializeLimits, materialize_with_closures,
    };

    let known = Known::of(&[]);
    let (visible_ctors, visible_globals) = (HashSet::new(), HashSet::new());
    let mat_ctx = MaterializeContext {
        current_module: "App",
        lang: &known,
        visible_external_ctors: &visible_ctors,
    };
    let limits = MaterializeLimits::from_config(&EvalConfig::default());
    let export_generics = |_: &str, _: &str| None;
    let inst = |name: &str| Dict::Instance {
        module: "App".into(),
        name: name.into(),
        args: Vec::new(),
    };
    let apply_dict = Dict::Apply {
        func: Box::new(Dict::Super {
            dict: Box::new(Dict::Given("$t".into())),
            class: "Monad".into(),
        }),
        args: vec![Dict::Given("$m".into())],
    };
    let bound_expr = ex(ExprKind::Dicts(
        Box::new(ex(ExprKind::Abstract(
            vec!["$t".into(), "$m".into()],
            Box::new(lam(
                &["x"],
                app(
                    ex(ExprKind::Method {
                        dict: apply_dict,
                        name: "pure".into(),
                        type_args: Vec::new(),
                    }),
                    local("x"),
                ),
            )),
        ))),
        vec![inst("MonadTrans T"), inst("Monad M")],
    ));
    let mut defs = DefTable::default();
    defs.insert_value("App", "mk_bound", vec![], bound_expr);
    let call = global("App", "mk_bound");
    let mut budget = EvalBudget::new(&EvalConfig::default(), 20_000);
    let EvalOutcome::Known(bound_closure) = evaluate(
        &call,
        &defs,
        Env::default(),
        DictEnv::default(),
        &known,
        &NoPrimitives,
        &mut budget,
    ) else {
        panic!("bound Dict::Apply lambda must evaluate to closure");
    };
    let mut fresh = 0;
    let mut cctx = ClosureContext {
        fresh: &mut fresh,
        export_generics: &export_generics,
        visible_external_globals: &visible_globals,
        names: &NoInstanceLookup,
        preserve_types: false,
    };
    let mat =
        materialize_with_closures(&bound_closure, super::sp(0, 1), &mat_ctx, &mut cctx, limits)
            .expect("bound Dict::Apply closure should materialize");
    let ExprKind::Lambda { body, .. } = &mat.expr.kind else {
        panic!("expected materialized lambda, got {:?}", mat.expr);
    };
    let ExprKind::App { func, .. } = &body.kind else {
        panic!("expected method call, got {body:?}");
    };
    let ExprKind::Method {
        dict: Dict::Apply { func: fdict, args },
        ..
    } = &func.kind
    else {
        panic!("expected instantiated Dict::Apply, got {func:?}");
    };
    assert!(matches!(
        &**fdict,
        Dict::Super { dict, .. }
            if matches!(&**dict, Dict::Instance { name, .. } if name == "MonadTrans T")
    ));
    assert!(matches!(
        args.as_slice(),
        [Dict::Instance { name, .. }] if name == "Monad M"
    ));
}

#[test]
fn closure_materialization_rejects_unbound_given_dict_in_dict_apply() {
    use super::super::materialize::{
        ClosureContext, MaterializeContext, MaterializeLimits, materialize_with_closures,
    };

    let known = Known::of(&[]);
    let visible_ctors = HashSet::new();
    let visible_globals = HashSet::new();
    let mat_ctx = MaterializeContext {
        current_module: "App",
        lang: &known,
        visible_external_ctors: &visible_ctors,
    };
    let limits = MaterializeLimits::from_config(&EvalConfig::default());
    let export_generics = |_: &str, _: &str| None;
    let defs = DefTable::default();
    let unbound_expr = lam(
        &["x"],
        app(
            ex(ExprKind::Method {
                dict: Dict::Apply {
                    func: Box::new(Dict::Super {
                        dict: Box::new(Dict::Given("$t".into())),
                        class: "Monad".into(),
                    }),
                    args: vec![Dict::Given("$m".into())],
                },
                name: "pure".into(),
                type_args: Vec::new(),
            }),
            local("x"),
        ),
    );
    let mut budget = EvalBudget::new(&EvalConfig::default(), 20_000);
    let EvalOutcome::Known(unbound_closure) = evaluate(
        &unbound_expr,
        &defs,
        Env::default(),
        DictEnv::default(),
        &known,
        &NoPrimitives,
        &mut budget,
    ) else {
        panic!("lambda must evaluate to closure");
    };
    let mut fresh = 0;
    let mut cctx = ClosureContext {
        fresh: &mut fresh,
        export_generics: &export_generics,
        visible_external_globals: &visible_globals,
        names: &NoInstanceLookup,
        preserve_types: false,
    };
    assert_eq!(
        materialize_with_closures(
            &unbound_closure,
            super::sp(0, 1),
            &mat_ctx,
            &mut cctx,
            limits
        )
        .expect_err("unbound Dict::Given inside Dict::Apply must decline materialization"),
        StopReason::Unmaterializable
    );
}

#[cfg(feature = "typed-ir")]
#[test]
fn closure_materialization_declines_uninstantiated_foreign_type_var() {
    use flick_ir::{Expr, IrType, Param, Stage, TypeRef};

    use super::super::materialize::{
        ClosureContext, MaterializeContext, MaterializeLimits, materialize_with_closures,
    };

    let known = Known::of(&[]);
    let visible_ctors = HashSet::new();
    let visible_globals = HashSet::new();
    let mat_ctx = MaterializeContext {
        current_module: "App",
        lang: &known,
        visible_external_ctors: &visible_ctors,
    };
    let limits = MaterializeLimits::from_config(&EvalConfig::default());
    let export_generics = |_: &str, _: &str| None;

    let ty_a = TypeRef::new(IrType::Var("a".into()));
    let body = Expr::with_ty(
        ExprKind::Lambda {
            params: vec![Param {
                pat: Pat::Bind("x".into()),
                stage: Stage::Pure,
                ty: Some(ty_a.clone()),
                binder_types: vec![("x".into(), ty_a.clone())],
            }],
            body: Box::new(Expr::with_ty(
                ExprKind::Local("x".into()),
                super::sp(0, 1),
                Some(ty_a.clone()),
            )),
        },
        super::sp(0, 1),
        Some(TypeRef::new(IrType::Fun {
            param: ty_a.clone(),
            stage: Stage::Pure,
            result: ty_a,
        })),
    );
    let mut defs = DefTable::default();
    defs.insert_value("App", "poly_id", vec![], body);
    let call = global("App", "poly_id");
    let mut budget = EvalBudget::new(&EvalConfig::default(), 20_000);
    let EvalOutcome::Known(closure) = evaluate(
        &call,
        &defs,
        Env::default(),
        DictEnv::default(),
        &known,
        &NoPrimitives,
        &mut budget,
    ) else {
        panic!("poly_id must evaluate to closure");
    };
    let mut fresh = 0;
    let mut cctx = ClosureContext {
        fresh: &mut fresh,
        export_generics: &export_generics,
        visible_external_globals: &visible_globals,
        names: &NoInstanceLookup,
        preserve_types: true,
    };
    assert_eq!(
        materialize_with_closures(&closure, super::sp(0, 1), &mat_ctx, &mut cctx, limits)
            .expect_err("uninstantiated foreign type var must decline in typed-ir mode"),
        StopReason::Unmaterializable
    );
}
