//! Shared Flick IR fixture builders for `flick/native` tests.

use std::collections::BTreeMap;
use std::slice;

use flick_ir::{
    Arith, BinOp, Exports, Expr, ExprKind, FileId, Handled, Handler, HostExport, Initialization,
    IrType, Item, ItemKind, Lang, LangItem, Lit, Module, Namespace, Num, OpArm, OpClass, Param,
    Pat, Program, Span, Stage, Stmt, TypeDecl, TypeRef, VERSION as IR_VERSION,
};

pub(super) fn s() -> Span {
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

pub(super) fn expr(kind: ExprKind, ty: TypeRef) -> Expr {
    Expr::with_ty(kind, s(), Some(ty))
}

pub(super) fn local(name: &str, ty: TypeRef) -> Expr {
    expr(ExprKind::Local(name.into()), ty)
}

pub(super) fn int_lit(v: i32) -> Expr {
    expr(ExprKind::Lit(Lit::Int(v)), int_ty())
}

pub(super) fn global(module: &str, name: &str, ty: TypeRef) -> Expr {
    expr(
        ExprKind::Global {
            module: module.into(),
            name: name.into(),
            type_args: Vec::new(),
        },
        ty,
    )
}

pub(super) fn app(func: Expr, arg: Expr, ty: TypeRef) -> Expr {
    expr(
        ExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first: false,
        },
        ty,
    )
}

pub(super) fn bin(op: BinOp, l: Expr, r: Expr, ty: TypeRef) -> Expr {
    expr(ExprKind::Binary(op, Box::new(l), Box::new(r)), ty)
}

pub(super) fn param(name: &str, ty: TypeRef) -> Param {
    Param {
        pat: Pat::Bind(name.into()),
        stage: Stage::Pure,
        ty: Some(ty.clone()),
        binder_types: vec![(name.into(), ty)],
    }
}

pub(super) fn base_lang() -> Vec<LangItem> {
    [
        (Lang::Int, "Int"),
        (Lang::Bool, "Bool"),
        (Lang::String, "String"),
        (Lang::Unit, "Unit"),
    ]
    .into_iter()
    .map(|(lang, name)| LangItem {
        lang: lang.name().into(),
        module: "Prelude".into(),
        namespace: Namespace::Type,
        name: name.into(),
        package: None,
    })
    .collect()
}

pub(super) fn make_program(modules: Vec<Module>) -> Program {
    Program {
        ir_version: IR_VERSION.into(),
        compiler: "0.5.0".into(),
        files: vec!["suite.fl".into()],
        modules,
        lang: base_lang(),
    }
}

pub(super) fn make_module(
    name: &str,
    items: Vec<Item>,
    types: Vec<TypeDecl>,
    host: Vec<HostExport>,
) -> Module {
    Module {
        name: name.into(),
        items,
        types,
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports {
            host,
            ..Exports::default()
        },
        builtin: false,
    }
}

pub(super) fn value_item(name: &str, ty: TypeRef, body: Expr) -> Item {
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
        span: s(),
    }
}

/// Shared Flick program covering numeric edges, 1M direct + mutual tail recursion,
/// and `#2530` closed pure scalar tail-resume (`score(1048576, 12345) == 15158`).
pub(super) fn build_scalar_suite_program() -> Program {
    let i = int_ty();
    let b = bool_ty();
    let unary_int = fun_ty(slice::from_ref(&i), i.clone());
    let binary_int = fun_ty(&[i.clone(), i.clone()], i.clone());
    let int_pred = fun_ty(slice::from_ref(&i), b.clone());

    let numeric_edges = build_numeric_edges_item(&i, &b, &unary_int);
    let sum_down = build_sum_down_item(&i, &b, &binary_int);
    let (is_even, is_odd) = build_mutual_parity_items(&i, &b, &int_pred);
    let score = build_probe_score_item(&i, &b, &binary_int);

    let host = ["numeric_edges", "sum_down", "is_even", "is_odd", "score"]
        .into_iter()
        .map(|name| HostExport {
            name: name.into(),
            export_name: name.into(),
            span: s(),
        })
        .collect();

    make_program(vec![make_module(
        "Suite",
        vec![numeric_edges, sum_down, is_even, is_odd, score],
        Vec::new(),
        host,
    )])
}

fn build_numeric_edges_item(i: &TypeRef, b: &TypeRef, i_to_i: &TypeRef) -> Item {
    let sel = local("sel", i.clone());
    let edge_body = expr(
        ExprKind::If(
            Box::new(bin(BinOp::Eq, sel.clone(), int_lit(0), b.clone())),
            Box::new(bin(
                BinOp::Arith(Arith::Add, Num::Int),
                int_lit(i32::MAX),
                int_lit(1),
                i.clone(),
            )),
            Box::new(expr(
                ExprKind::If(
                    Box::new(bin(BinOp::Eq, sel.clone(), int_lit(1), b.clone())),
                    Box::new(bin(
                        BinOp::Arith(Arith::Div, Num::Int),
                        int_lit(7),
                        int_lit(0),
                        i.clone(),
                    )),
                    Box::new(expr(
                        ExprKind::If(
                            Box::new(bin(BinOp::Eq, sel.clone(), int_lit(2), b.clone())),
                            Box::new(bin(
                                BinOp::Arith(Arith::Div, Num::Int),
                                int_lit(i32::MIN),
                                int_lit(-1),
                                i.clone(),
                            )),
                            Box::new(expr(
                                ExprKind::If(
                                    Box::new(bin(BinOp::Eq, sel.clone(), int_lit(3), b.clone())),
                                    Box::new(bin(
                                        BinOp::Arith(Arith::Rem, Num::Int),
                                        int_lit(i32::MIN),
                                        int_lit(-1),
                                        i.clone(),
                                    )),
                                    Box::new(expr(
                                        ExprKind::If(
                                            Box::new(bin(BinOp::Eq, sel, int_lit(4), b.clone())),
                                            Box::new(bin(
                                                BinOp::Arith(Arith::Div, Num::Int),
                                                int_lit(-7),
                                                int_lit(2),
                                                i.clone(),
                                            )),
                                            Box::new(bin(
                                                BinOp::Arith(Arith::Rem, Num::Int),
                                                int_lit(-7),
                                                int_lit(2),
                                                i.clone(),
                                            )),
                                        ),
                                        i.clone(),
                                    )),
                                ),
                                i.clone(),
                            )),
                        ),
                        i.clone(),
                    )),
                ),
                i.clone(),
            )),
        ),
        i.clone(),
    );
    value_item(
        "numeric_edges",
        i_to_i.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("sel", i.clone())],
                body: Box::new(edge_body),
            },
            i_to_i.clone(),
        ),
    )
}

fn build_sum_down_item(i: &TypeRef, b: &TypeRef, ii_to_i: &TypeRef) -> Item {
    let sum_rec = app(
        app(
            global("Suite", "sum_down", ii_to_i.clone()),
            bin(
                BinOp::Arith(Arith::Sub, Num::Int),
                local("n", i.clone()),
                int_lit(1),
                i.clone(),
            ),
            fun_ty(slice::from_ref(i), i.clone()),
        ),
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            local("acc", i.clone()),
            int_lit(1),
            i.clone(),
        ),
        i.clone(),
    );
    value_item(
        "sum_down",
        ii_to_i.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("n", i.clone()), param("acc", i.clone())],
                body: Box::new(expr(
                    ExprKind::If(
                        Box::new(bin(BinOp::Le, local("n", i.clone()), int_lit(0), b.clone())),
                        Box::new(local("acc", i.clone())),
                        Box::new(sum_rec),
                    ),
                    i.clone(),
                )),
            },
            ii_to_i.clone(),
        ),
    )
}

fn build_mutual_parity_items(i: &TypeRef, b: &TypeRef, i_to_b: &TypeRef) -> (Item, Item) {
    let is_even = value_item(
        "is_even",
        i_to_b.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("n", i.clone())],
                body: Box::new(expr(
                    ExprKind::If(
                        Box::new(bin(BinOp::Eq, local("n", i.clone()), int_lit(0), b.clone())),
                        Box::new(expr(ExprKind::Lit(Lit::Bool(true)), b.clone())),
                        Box::new(app(
                            global("Suite", "is_odd", i_to_b.clone()),
                            bin(
                                BinOp::Arith(Arith::Sub, Num::Int),
                                local("n", i.clone()),
                                int_lit(1),
                                i.clone(),
                            ),
                            b.clone(),
                        )),
                    ),
                    b.clone(),
                )),
            },
            i_to_b.clone(),
        ),
    );
    let is_odd = value_item(
        "is_odd",
        i_to_b.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("n", i.clone())],
                body: Box::new(expr(
                    ExprKind::If(
                        Box::new(bin(BinOp::Eq, local("n", i.clone()), int_lit(0), b.clone())),
                        Box::new(expr(ExprKind::Lit(Lit::Bool(false)), b.clone())),
                        Box::new(app(
                            global("Suite", "is_even", i_to_b.clone()),
                            bin(
                                BinOp::Arith(Arith::Sub, Num::Int),
                                local("n", i.clone()),
                                int_lit(1),
                                i.clone(),
                            ),
                            b.clone(),
                        )),
                    ),
                    b.clone(),
                )),
            },
            i_to_b.clone(),
        ),
    );
    (is_even, is_odd)
}

#[expect(
    clippy::too_many_lines,
    reason = "constructs the complete #2530 Probe.score IR fixture"
)]
fn build_probe_score_item(i: &TypeRef, b: &TypeRef, ii_to_i: &TypeRef) -> Item {
    let step_arg = bin(
        BinOp::Arith(Arith::Rem, Num::Int),
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            bin(
                BinOp::Arith(Arith::Mul, Num::Int),
                expr(ExprKind::Var("x".into()), i.clone()),
                int_lit(173),
                i.clone(),
            ),
            int_lit(13849),
            i.clone(),
        ),
        int_lit(65521),
        i.clone(),
    );
    let perform_adjust = app(
        expr(
            ExprKind::Perform {
                effect: "Suite.Policy".into(),
                op: "adjust".into(),
                stages: vec![Stage::Runtime],
            },
            fun_ty(slice::from_ref(i), i.clone()),
        ),
        step_arg,
        i.clone(),
    );
    let loop_body = expr(
        ExprKind::Block(
            vec![
                Stmt::Assign("x".into(), perform_adjust),
                Stmt::Assign(
                    "i".into(),
                    bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        expr(ExprKind::Var("i".into()), i.clone()),
                        int_lit(1),
                        i.clone(),
                    ),
                ),
            ],
            Box::new(expr(ExprKind::Lit(Lit::Unit), i.clone())),
        ),
        i.clone(),
    );
    let score_try_body = expr(
        ExprKind::Block(
            vec![
                Stmt::var("i".into(), Some(i.clone()), int_lit(0)),
                Stmt::var("x".into(), Some(i.clone()), local("seed", i.clone())),
                Stmt::Expr(expr(
                    ExprKind::Loop {
                        condition: Box::new(bin(
                            BinOp::Lt,
                            expr(ExprKind::Var("i".into()), i.clone()),
                            local("n", i.clone()),
                            b.clone(),
                        )),
                        body: Box::new(loop_body),
                    },
                    i.clone(),
                )),
            ],
            Box::new(expr(ExprKind::Var("x".into()), i.clone())),
        ),
        i.clone(),
    );
    let resume_arg = expr(
        ExprKind::If(
            Box::new(bin(
                BinOp::Lt,
                local("v", i.clone()),
                int_lit(16384),
                b.clone(),
            )),
            Box::new(bin(
                BinOp::Arith(Arith::Add, Num::Int),
                local("v", i.clone()),
                int_lit(23),
                i.clone(),
            )),
            Box::new(bin(
                BinOp::Arith(Arith::Sub, Num::Int),
                local("v", i.clone()),
                int_lit(7),
                i.clone(),
            )),
        ),
        i.clone(),
    );
    let k_ty = fun_ty(slice::from_ref(i), i.clone());
    let arm_fn = expr(
        ExprKind::Lambda {
            params: vec![param("v", i.clone()), param("resume", k_ty.clone())],
            body: Box::new(app(local("resume", k_ty.clone()), resume_arg, i.clone())),
        },
        fun_ty(&[i.clone(), k_ty], i.clone()),
    );
    value_item(
        "score",
        ii_to_i.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("n", i.clone()), param("seed", i.clone())],
                body: Box::new(expr(
                    ExprKind::Handle(Box::new(Handler {
                        effects: vec![Handled {
                            record: false,
                            effect: "Suite.Policy".into(),
                            operations: vec![OpArm {
                                name: "adjust".into(),
                                class: OpClass::Control,
                                dicts: 0,
                                arity: 1,
                                covers: true,
                                function: arm_fn,
                            }],
                        }],
                        body: score_try_body,
                        ret: None,
                        errors: Vec::new(),
                    })),
                    i.clone(),
                )),
            },
            ii_to_i.clone(),
        ),
    )
}
