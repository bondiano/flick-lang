//! Synthetic IR fixture for recursive CPS chaining and abortive LIFO cleanup of managed slots.

use std::slice;

use flick_ir::{
    Arith, Arm, BinOp, Constructor, ConstructorDecl, ExprKind, Handled, Handler, IrType, Lit, Num,
    OpArm, OpClass, Pat, Rep, Stmt, TypeDecl, TypeRef,
};

use super::tests_cps_fixtures::{host_export, perform_expr};
use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program,
    param, str_ty, value_item,
};

/// Builds recursive `may_suspend` function holding a heap-allocated ADT across `Perform`,
/// tested with both normal `resume` and an abortive arm that drops live slots in LIFO order.
#[expect(
    clippy::too_many_lines,
    reason = "constructs recursive ADT + abort/resume continuation cleanup fixture"
)]
pub(super) fn build_abort_and_chain_program() -> flick_ir::Program {
    let i = int_ty();
    let s_ty = str_ty();
    let b = bool_ty();
    let node_ty = TypeRef::new(IrType::Named {
        module: "AbortTest".into(),
        name: "Node".into(),
        args: Vec::new(),
    });
    let node_decl = TypeDecl {
        name: "Node".into(),
        params: Vec::new(),
        error: false,
        constructors: vec![
            ConstructorDecl {
                name: "Leaf".into(),
                rep: Rep::Tagged,
                type_params: Vec::new(),
                existentials: Vec::new(),
                constraints: Vec::new(),
                fields: vec![i.clone(), s_ty.clone()],
                record: None,
                record_written_order: None,
                result_args: None,
            },
            ConstructorDecl {
                name: "Link".into(),
                rep: Rep::Tagged,
                type_params: Vec::new(),
                existentials: Vec::new(),
                constraints: Vec::new(),
                fields: vec![i.clone(), node_ty.clone()],
                record: None,
                record_written_order: None,
                result_args: None,
            },
        ],
        alias: None,
        foreign_forms: Vec::new(),
    };
    let leaf_ctor = Constructor {
        module: "AbortTest".into(),
        ty: "Node".into(),
        name: "Leaf".into(),
        arity: 2,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![i.clone(), s_ty.clone()],
        type_args: Vec::new(),
    };
    let link_ctor = Constructor {
        module: "AbortTest".into(),
        ty: "Node".into(),
        name: "Link".into(),
        arity: 2,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![i.clone(), node_ty.clone()],
        type_args: Vec::new(),
    };

    let node_val_ty = fun_ty(slice::from_ref(&node_ty), i.clone());
    let node_val = value_item(
        "node_val",
        node_val_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("n", node_ty.clone())],
                body: Box::new(expr(
                    ExprKind::Match(
                        Box::new(local("n", node_ty.clone())),
                        vec![
                            Arm {
                                pat: Pat::Con(
                                    leaf_ctor.clone(),
                                    vec![Pat::Bind("v".into()), Pat::Wild],
                                ),
                                binder_types: vec![("v".into(), i.clone())],
                                guard: None,
                                body: local("v", i.clone()),
                            },
                            Arm {
                                pat: Pat::Con(
                                    link_ctor.clone(),
                                    vec![Pat::Bind("v".into()), Pat::Wild],
                                ),
                                binder_types: vec![("v".into(), i.clone())],
                                guard: None,
                                body: local("v", i.clone()),
                            },
                        ],
                    ),
                    i.clone(),
                )),
            },
            node_val_ty.clone(),
        ),
    );

    let fn_ty = fun_ty(slice::from_ref(&i), i.clone());
    let mk_leaf = app(
        app(
            expr(
                ExprKind::Con(leaf_ctor),
                fun_ty(&[i.clone(), s_ty.clone()], node_ty.clone()),
            ),
            local("d", i.clone()),
            fun_ty(slice::from_ref(&s_ty), node_ty.clone()),
        ),
        expr(ExprKind::Lit(Lit::String("hi".into())), s_ty),
        node_ty.clone(),
    );
    let mk_link = app(
        app(
            expr(
                ExprKind::Con(link_ctor),
                fun_ty(&[i.clone(), node_ty.clone()], node_ty.clone()),
            ),
            local("d", i.clone()),
            fun_ty(slice::from_ref(&node_ty), node_ty.clone()),
        ),
        mk_leaf,
        node_ty.clone(),
    );

    // walk(d) = if d <= 0 then 0 else { let n = Link(d, Leaf(d, "hi")); let r = Accum.step d; let rest = walk(d - 1); r + rest + node_val(n) }
    let walk_body = expr(
        ExprKind::If(
            Box::new(bin(BinOp::Le, local("d", i.clone()), int_lit(0), b)),
            Box::new(int_lit(0)),
            Box::new(expr(
                ExprKind::Block(
                    vec![
                        Stmt::Let {
                            pat: Pat::Bind("n".into()),
                            binder_types: vec![("n".into(), node_ty.clone())],
                            value: mk_link,
                        },
                        Stmt::Let {
                            pat: Pat::Bind("r".into()),
                            binder_types: vec![("r".into(), i.clone())],
                            value: perform_expr("Accum", "step", local("d", i.clone()), i.clone()),
                        },
                        Stmt::Let {
                            pat: Pat::Bind("rest".into()),
                            binder_types: vec![("rest".into(), i.clone())],
                            value: app(
                                global("AbortTest", "walk", fn_ty.clone()),
                                bin(
                                    BinOp::Arith(Arith::Sub, Num::Int),
                                    local("d", i.clone()),
                                    int_lit(1),
                                    i.clone(),
                                ),
                                i.clone(),
                            ),
                        },
                    ],
                    Box::new(bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        bin(
                            BinOp::Arith(Arith::Add, Num::Int),
                            local("r", i.clone()),
                            local("rest", i.clone()),
                            i.clone(),
                        ),
                        app(
                            global("AbortTest", "node_val", node_val_ty),
                            local("n", node_ty),
                            i.clone(),
                        ),
                        i.clone(),
                    )),
                ),
                i.clone(),
            )),
        ),
        i.clone(),
    );

    let walk = value_item(
        "walk",
        fn_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("d", i.clone())],
                body: Box::new(walk_body),
            },
            fn_ty.clone(),
        ),
    );

    let resume_ty = fun_ty(slice::from_ref(&i), i.clone());
    let call_walk = app(
        global("AbortTest", "walk", fn_ty.clone()),
        local("d", i.clone()),
        i.clone(),
    );

    let run_resume = value_item(
        "run_resume",
        fn_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("d", i.clone())],
                body: Box::new(expr(
                    ExprKind::Handle(Box::new(Handler {
                        body: call_walk.clone(),
                        ret: None,
                        effects: vec![Handled {
                            record: false,
                            effect: "Accum".into(),
                            operations: vec![OpArm {
                                name: "step".into(),
                                class: OpClass::Control,
                                dicts: 0,
                                arity: 1,
                                covers: true,
                                function: expr(
                                    ExprKind::Lambda {
                                        params: vec![
                                            param("v", i.clone()),
                                            param("resume", resume_ty.clone()),
                                        ],
                                        body: Box::new(bin(
                                            BinOp::Arith(Arith::Add, Num::Int),
                                            app(
                                                local("resume", resume_ty.clone()),
                                                bin(
                                                    BinOp::Arith(Arith::Mul, Num::Int),
                                                    local("v", i.clone()),
                                                    int_lit(2),
                                                    i.clone(),
                                                ),
                                                i.clone(),
                                            ),
                                            int_lit(1),
                                            i.clone(),
                                        )),
                                    },
                                    fun_ty(&[i.clone(), resume_ty], i.clone()),
                                ),
                            }],
                        }],
                        errors: Vec::new(),
                    })),
                    i.clone(),
                )),
            },
            fn_ty.clone(),
        ),
    );

    let run_abort = value_item(
        "run_abort",
        fn_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("d", i.clone())],
                body: Box::new(expr(
                    ExprKind::Handle(Box::new(Handler {
                        body: call_walk,
                        ret: None,
                        effects: vec![Handled {
                            record: false,
                            effect: "Accum".into(),
                            operations: vec![OpArm {
                                name: "step".into(),
                                class: OpClass::Abort,
                                dicts: 0,
                                arity: 1,
                                covers: true,
                                function: expr(
                                    ExprKind::Lambda {
                                        params: vec![param("v", i.clone())],
                                        body: Box::new(int_lit(999)),
                                    },
                                    fn_ty.clone(),
                                ),
                            }],
                        }],
                        errors: Vec::new(),
                    })),
                    i,
                )),
            },
            fn_ty,
        ),
    );

    let module = make_module(
        "AbortTest",
        vec![node_val, walk, run_resume, run_abort],
        vec![node_decl],
        vec![host_export("run_resume"), host_export("run_abort")],
    );
    make_program(vec![module])
}
