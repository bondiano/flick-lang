//! Unit tests for admitted closure-family defunctionalization cases (`#2560`).

use std::collections::BTreeMap;
use std::slice;

use flick_ir::{
    Arith, BinOp, Exports, Expr, ExprKind, FileId, Initialization, IrType, Item, ItemKind, Lang,
    LangItem, Lit, Module, Namespace, Num, Param, Pat, Program, Span, Stage, Stmt, TypeRef,
    VERSION as IR_VERSION,
};

use crate::layout::PrimitiveTable;
use crate::specialize::{
    SpecExpr, SpecExprKind, SpecStmt, SpecializeConfig, SpecializedProgram, specialize,
};

use super::{DefuncConfig, DefuncSkipReason, DispatchStrategy, defunctionalize};

pub(super) fn sp() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

pub(super) fn int_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Int".into(),
        args: Vec::new(),
    })
}

pub(super) fn bool_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Bool".into(),
        args: Vec::new(),
    })
}

pub(super) fn str_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "String".into(),
        args: Vec::new(),
    })
}

pub(super) fn fun_ty(params: &[TypeRef], ret: TypeRef) -> TypeRef {
    params.iter().rev().fold(ret, |acc, p| {
        TypeRef::new(IrType::Fun {
            param: p.clone(),
            stage: Stage::Pure,
            result: acc,
        })
    })
}

pub(super) fn ex(kind: ExprKind, ty: TypeRef) -> Expr {
    Expr::with_ty(kind, sp(), Some(ty))
}

pub(super) fn loc(name: &str, ty: TypeRef) -> Expr {
    ex(ExprKind::Local(name.into()), ty)
}

pub(super) fn ilit(v: i32) -> Expr {
    ex(ExprKind::Lit(Lit::Int(v)), int_ty())
}

pub(super) fn bin(op: BinOp, l: Expr, r: Expr, ty: TypeRef) -> Expr {
    ex(ExprKind::Binary(op, Box::new(l), Box::new(r)), ty)
}

pub(super) fn app(f: Expr, a: Expr, ty: TypeRef) -> Expr {
    ex(
        ExprKind::App {
            func: Box::new(f),
            arg: Box::new(a),
            stage: Stage::Pure,
            arg_first: false,
        },
        ty,
    )
}

pub(super) fn param(name: &str, ty: TypeRef) -> Param {
    Param {
        pat: Pat::Bind(name.into()),
        stage: Stage::Pure,
        ty: Some(ty.clone()),
        binder_types: vec![(name.into(), ty)],
    }
}

pub(super) fn val_item(name: &str, ty: TypeRef, body: Expr) -> Item {
    Item {
        kind: ItemKind::Value {
            name: name.into(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: Some(ty),
            inline: None,
            optimize: None,
            body,
        },
        span: sp(),
    }
}

pub(super) fn specialize_prog(items: Vec<Item>, root: &str) -> (Program, SpecializedProgram) {
    let lang: Vec<LangItem> = [
        (Lang::Int, "Int"),
        (Lang::Bool, "Bool"),
        (Lang::String, "String"),
        (Lang::Unit, "Unit"),
    ]
    .into_iter()
    .map(|(l, name)| LangItem {
        lang: l.name().into(),
        module: "Prelude".into(),
        namespace: Namespace::Type,
        name: name.into(),
        package: None,
    })
    .collect();
    let prog = Program {
        ir_version: IR_VERSION.into(),
        compiler: "0.5.0".into(),
        files: vec!["defunc.fl".into()],
        modules: vec![Module {
            name: "M".into(),
            items,
            types: Vec::new(),
            preambles: Vec::new(),
            labels: BTreeMap::new(),
            initialization: Initialization::default(),
            records: BTreeMap::new(),
            package: None,
            exports: Exports::default(),
            builtin: false,
        }],
        lang,
    };
    let spec = specialize(
        &prog,
        &[("M".into(), root.into())],
        &PrimitiveTable::target_64(),
        &SpecializeConfig::default(),
    )
    .expect("specialize");
    (prog, spec)
}

#[expect(
    clippy::too_many_lines,
    reason = "constructs two-way mixed-capture loop IR fixture for defunc unit tests"
)]
pub(super) fn two_way_loop_item() -> Item {
    let i = int_ty();
    let b = bool_ty();
    let f_ty = fun_ty(slice::from_ref(&i), i.clone());
    let lam0 = ex(
        ExprKind::Lambda {
            params: vec![param("x", i.clone())],
            body: Box::new(bin(
                BinOp::Arith(Arith::Add, Num::Int),
                loc("x", i.clone()),
                loc("bias", i.clone()),
                i.clone(),
            )),
        },
        f_ty.clone(),
    );
    let lam1 = ex(
        ExprKind::Lambda {
            params: vec![param("x", i.clone())],
            body: Box::new(bin(
                BinOp::Arith(Arith::Mul, Num::Int),
                loc("x", i.clone()),
                ilit(2),
                i.clone(),
            )),
        },
        f_ty.clone(),
    );
    let choose = ex(
        ExprKind::If(
            Box::new(loc("cond", b.clone())),
            Box::new(lam0),
            Box::new(lam1),
        ),
        f_ty.clone(),
    );
    let loop_body = ex(
        ExprKind::Block(
            vec![
                Stmt::Assign(
                    "acc".into(),
                    app(
                        loc("f", f_ty.clone()),
                        ex(ExprKind::Var("acc".into()), i.clone()),
                        i.clone(),
                    ),
                ),
                Stmt::Assign(
                    "i".into(),
                    bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        ex(ExprKind::Var("i".into()), i.clone()),
                        ilit(1),
                        i.clone(),
                    ),
                ),
            ],
            Box::new(ex(ExprKind::Lit(Lit::Unit), i.clone())),
        ),
        i.clone(),
    );
    let while_e = ex(
        ExprKind::Loop {
            condition: Box::new(bin(
                BinOp::Lt,
                ex(ExprKind::Var("i".into()), i.clone()),
                loc("n", i.clone()),
                b.clone(),
            )),
            body: Box::new(loop_body),
        },
        i.clone(),
    );
    let run_ty = fun_ty(&[b.clone(), i.clone(), i.clone()], i.clone());
    val_item(
        "run",
        run_ty.clone(),
        ex(
            ExprKind::Lambda {
                params: vec![
                    param("cond", b),
                    param("bias", i.clone()),
                    param("n", i.clone()),
                ],
                body: Box::new(ex(
                    ExprKind::Block(
                        vec![
                            Stmt::let_typed(
                                Pat::Bind("f".into()),
                                vec![("f".into(), f_ty)],
                                choose,
                            ),
                            Stmt::var("acc".into(), Some(i.clone()), ilit(1)),
                            Stmt::var("i".into(), Some(i.clone()), ilit(0)),
                            Stmt::Expr(while_e),
                        ],
                        Box::new(ex(ExprKind::Var("acc".into()), i.clone())),
                    ),
                    i,
                )),
            },
            run_ty,
        ),
    )
}

fn contains_lambda(expr: &SpecExpr) -> bool {
    match &expr.kind {
        SpecExprKind::Lambda { .. } => true,
        SpecExprKind::Block(stmts, tail) => {
            stmts.iter().any(|s| match s {
                SpecStmt::Let { value, .. }
                | SpecStmt::Var { value, .. }
                | SpecStmt::Assign(_, value)
                | SpecStmt::Expr(value)
                | SpecStmt::Fun { value, .. } => contains_lambda(value),
            }) || contains_lambda(tail)
        }
        SpecExprKind::If(c, t, e) => contains_lambda(c) || contains_lambda(t) || contains_lambda(e),
        SpecExprKind::Loop { condition, body } => {
            contains_lambda(condition) || contains_lambda(body)
        }
        SpecExprKind::App { func, arg, .. } | SpecExprKind::Binary(_, func, arg) => {
            contains_lambda(func) || contains_lambda(arg)
        }
        _ => false,
    }
}

#[test]
fn single_callee_stays_on_direct_path() {
    let i = int_ty();
    let f_ty = fun_ty(slice::from_ref(&i), i.clone());
    let lam = ex(
        ExprKind::Lambda {
            params: vec![param("x", i.clone())],
            body: Box::new(bin(
                BinOp::Arith(Arith::Add, Num::Int),
                loc("x", i.clone()),
                loc("k", i.clone()),
                i.clone(),
            )),
        },
        f_ty.clone(),
    );
    let item = val_item(
        "single",
        f_ty.clone(),
        ex(
            ExprKind::Lambda {
                params: vec![param("k", i.clone())],
                body: Box::new(ex(
                    ExprKind::Block(
                        vec![Stmt::let_typed(
                            Pat::Bind("f".into()),
                            vec![("f".into(), f_ty.clone())],
                            lam,
                        )],
                        Box::new(app(loc("f", f_ty.clone()), ilit(10), i.clone())),
                    ),
                    i,
                )),
            },
            f_ty,
        ),
    );
    let (prog, mut spec) = specialize_prog(vec![item], "single");
    let before = spec.clone();
    let report = defunctionalize(&mut spec, &DefuncConfig::default().with_lang(&prog.lang));
    assert_eq!(report.admitted_sites, 0);
    assert_eq!(
        report.skipped.get(&DefuncSkipReason::SingleCalleeDirect),
        Some(&1)
    );
    assert_eq!(spec, before, "single-callee binding must stay untouched");
}

#[test]
fn two_way_choice_eliminates_closures_under_both_strategies() {
    let (prog, spec_orig) = specialize_prog(vec![two_way_loop_item()], "run");

    let mut spec_hoist = spec_orig.clone();
    let cfg_hoist = DefuncConfig::default().with_lang(&prog.lang);
    let rep_hoist = defunctionalize(&mut spec_hoist, &cfg_hoist);
    assert_eq!(rep_hoist.admitted_sites, 1);
    assert_eq!(rep_hoist.eliminated_closures, 2);
    assert_eq!(rep_hoist.eliminated_indirect_calls, 1);
    assert_eq!(rep_hoist.lifted_functions, 2);
    assert_eq!(
        rep_hoist.sites[0].strategy_used,
        Some(DispatchStrategy::DispatchOutsideLoop)
    );
    let root_sym = &spec_hoist.roots[&("M".into(), "run".into())];
    let SpecExprKind::Lambda { body, .. } = &spec_hoist.definitions[root_sym].body.kind else {
        panic!("expected outer lambda");
    };
    assert!(
        !contains_lambda(body),
        "all local closures must be lifted out of run body"
    );

    let mut spec_tag = spec_orig;
    let cfg_tag = DefuncConfig::default()
        .with_lang(&prog.lang)
        .with_strategy(DispatchStrategy::TagSwitch);
    let rep_tag = defunctionalize(&mut spec_tag, &cfg_tag);
    assert_eq!(rep_tag.admitted_sites, 1);
    assert_eq!(
        rep_tag.sites[0].strategy_used,
        Some(DispatchStrategy::TagSwitch)
    );
    assert!(
        rep_tag.code_growth_nodes < rep_hoist.code_growth_nodes,
        "tag switch ({}) should grow fewer nodes than duplicating the loop ({})",
        rep_tag.code_growth_nodes,
        rep_hoist.code_growth_nodes
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "constructs factory helper + tail-recursive higher-order worker IR fixture"
)]
fn factory_helper_and_recursive_worker_are_defunctionalized() {
    let i = int_ty();
    let b = bool_ty();
    let s = str_ty();
    let f_ty = fun_ty(slice::from_ref(&i), i.clone());

    let factory_ty = fun_ty(&[b.clone(), i.clone()], f_ty.clone());
    let factory = val_item(
        "choose",
        factory_ty.clone(),
        ex(
            ExprKind::Lambda {
                params: vec![param("cond", b.clone()), param("bias", i.clone())],
                body: Box::new(ex(
                    ExprKind::If(
                        Box::new(loc("cond", b.clone())),
                        Box::new(ex(
                            ExprKind::Lambda {
                                params: vec![param("x", i.clone())],
                                body: Box::new(bin(
                                    BinOp::Arith(Arith::Add, Num::Int),
                                    loc("x", i.clone()),
                                    loc("bias", i.clone()),
                                    i.clone(),
                                )),
                            },
                            f_ty.clone(),
                        )),
                        Box::new(ex(
                            ExprKind::Lambda {
                                params: vec![param("x", i.clone())],
                                body: Box::new(bin(
                                    BinOp::Arith(Arith::Mul, Num::Int),
                                    loc("x", i.clone()),
                                    ilit(2),
                                    i.clone(),
                                )),
                            },
                            f_ty.clone(),
                        )),
                    ),
                    f_ty.clone(),
                )),
            },
            factory_ty.clone(),
        ),
    );

    let worker_ty = fun_ty(&[f_ty.clone(), i.clone(), i.clone()], i.clone());
    let rec_call = app(
        app(
            app(
                ex(
                    ExprKind::Global {
                        module: "M".into(),
                        name: "fold_n".into(),
                        type_args: Vec::new(),
                    },
                    worker_ty.clone(),
                ),
                loc("f", f_ty.clone()),
                fun_ty(&[i.clone(), i.clone()], i.clone()),
            ),
            bin(
                BinOp::Arith(Arith::Sub, Num::Int),
                loc("n", i.clone()),
                ilit(1),
                i.clone(),
            ),
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        app(loc("f", f_ty.clone()), loc("acc", i.clone()), i.clone()),
        i.clone(),
    );
    let worker = val_item(
        "fold_n",
        worker_ty.clone(),
        ex(
            ExprKind::Lambda {
                params: vec![
                    param("f", f_ty.clone()),
                    param("n", i.clone()),
                    param("acc", i.clone()),
                ],
                body: Box::new(ex(
                    ExprKind::If(
                        Box::new(bin(BinOp::Le, loc("n", i.clone()), ilit(0), b.clone())),
                        Box::new(loc("acc", i.clone())),
                        Box::new(rec_call),
                    ),
                    i.clone(),
                )),
            },
            worker_ty.clone(),
        ),
    );

    let caller_ty = fun_ty(&[b.clone(), i.clone(), i.clone(), s.clone()], i.clone());
    let call_choose = app(
        app(
            ex(
                ExprKind::Global {
                    module: "M".into(),
                    name: "choose".into(),
                    type_args: Vec::new(),
                },
                factory_ty,
            ),
            loc("cond", b.clone()),
            fun_ty(slice::from_ref(&i), f_ty.clone()),
        ),
        loc("bias", i.clone()),
        f_ty.clone(),
    );
    let call_worker = app(
        app(
            app(
                ex(
                    ExprKind::Global {
                        module: "M".into(),
                        name: "fold_n".into(),
                        type_args: Vec::new(),
                    },
                    worker_ty,
                ),
                loc("f", f_ty.clone()),
                fun_ty(&[i.clone(), i.clone()], i.clone()),
            ),
            loc("n", i.clone()),
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        ilit(1),
        i.clone(),
    );
    let caller = val_item(
        "run_all",
        caller_ty.clone(),
        ex(
            ExprKind::Lambda {
                params: vec![
                    param("cond", b),
                    param("bias", i.clone()),
                    param("n", i.clone()),
                    param("_unused", s),
                ],
                body: Box::new(ex(
                    ExprKind::Block(
                        vec![Stmt::let_typed(
                            Pat::Bind("f".into()),
                            vec![("f".into(), f_ty)],
                            call_choose,
                        )],
                        Box::new(call_worker),
                    ),
                    i,
                )),
            },
            caller_ty,
        ),
    );

    let (prog, mut spec) = specialize_prog(vec![factory, worker, caller], "run_all");
    let report = defunctionalize(&mut spec, &DefuncConfig::default().with_lang(&prog.lang));
    assert_eq!(report.admitted_sites, 1, "report: {report:?}");
    assert_eq!(report.eliminated_closures, 2);
    assert_eq!(
        report.lifted_functions, 4,
        "2 lifted lambdas + 2 specialized fold_n workers"
    );
}
