//! Synthetic IR fixture exercising unboxed pair, Option Int, Step, and local closure SROA.

use std::slice;

use flick_ir::{
    Arith, Arm, BinOp, Constructor, ConstructorDecl, ExprKind, HostExport, IrType, Lit, Num, Pat,
    Rep, Stmt, TypeDecl, TypeRef,
};

use super::tests_fixtures::{
    app, bin, expr, fun_ty, int_lit, int_ty, local, make_module, make_program, param, s, value_item,
};

#[expect(
    clippy::too_many_lines,
    reason = "constructs synthetic IR fixture covering pair, Option Int, Step, and local closure"
)]
pub(super) fn build_unboxed_zero_alloc_program() -> flick_ir::Program {
    let i = int_ty();
    let b = TypeRef::new(IrType::Named {
        module: "Core".into(),
        name: "Bool".into(),
        args: Vec::new(),
    });
    let step_ty = TypeRef::new(IrType::Named {
        module: "Unbox".into(),
        name: "Step".into(),
        args: Vec::new(),
    });
    let opt_int_ty = TypeRef::new(IrType::Named {
        module: "Unbox".into(),
        name: "OptInt".into(),
        args: Vec::new(),
    });
    let pair_ty = TypeRef::new(IrType::Tuple(vec![i.clone(), i.clone()]));

    let step_decl = TypeDecl {
        name: "Step".into(),
        params: Vec::new(),
        error: false,
        constructors: vec![
            ConstructorDecl {
                name: "Add".into(),
                rep: Rep::Tagged,
                type_params: Vec::new(),
                existentials: Vec::new(),
                constraints: Vec::new(),
                fields: vec![i.clone(), i.clone()],
                record: None,
                record_written_order: None,
                result_args: None,
            },
            ConstructorDecl {
                name: "Scale".into(),
                rep: Rep::Tagged,
                type_params: Vec::new(),
                existentials: Vec::new(),
                constraints: Vec::new(),
                fields: vec![i.clone(), i.clone()],
                record: None,
                record_written_order: None,
                result_args: None,
            },
        ],
        alias: None,
        foreign_forms: Vec::new(),
    };
    let opt_decl = TypeDecl {
        name: "OptInt".into(),
        params: Vec::new(),
        error: false,
        constructors: vec![
            ConstructorDecl {
                name: "NoneI".into(),
                rep: Rep::Tagged,
                type_params: Vec::new(),
                existentials: Vec::new(),
                constraints: Vec::new(),
                fields: Vec::new(),
                record: None,
                record_written_order: None,
                result_args: None,
            },
            ConstructorDecl {
                name: "SomeI".into(),
                rep: Rep::Tagged,
                type_params: Vec::new(),
                existentials: Vec::new(),
                constraints: Vec::new(),
                fields: vec![i.clone()],
                record: None,
                record_written_order: None,
                result_args: None,
            },
        ],
        alias: None,
        foreign_forms: Vec::new(),
    };

    let add_ctor = Constructor {
        module: "Unbox".into(),
        ty: "Step".into(),
        name: "Add".into(),
        arity: 2,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![i.clone(), i.clone()],
        type_args: Vec::new(),
    };
    let scale_ctor = Constructor {
        module: "Unbox".into(),
        ty: "Step".into(),
        name: "Scale".into(),
        arity: 2,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![i.clone(), i.clone()],
        type_args: Vec::new(),
    };
    let none_ctor = Constructor {
        module: "Unbox".into(),
        ty: "OptInt".into(),
        name: "NoneI".into(),
        arity: 0,
        rep: Rep::Tagged,
        dicts: 0,
        fields: Vec::new(),
        type_args: Vec::new(),
    };
    let some_ctor = Constructor {
        module: "Unbox".into(),
        ty: "OptInt".into(),
        name: "SomeI".into(),
        arity: 1,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![i.clone()],
        type_args: Vec::new(),
    };

    // sum_pair : (Int, Int) -> Int
    let sum_pair_ty = fun_ty(slice::from_ref(&pair_ty), i.clone());
    let sum_pair = value_item(
        "sum_pair",
        sum_pair_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("p", pair_ty.clone())],
                body: Box::new(expr(
                    ExprKind::Match(
                        Box::new(local("p", pair_ty.clone())),
                        vec![Arm {
                            pat: Pat::Tuple(vec![Pat::Bind("a".into()), Pat::Bind("b".into())]),
                            binder_types: vec![("a".into(), i.clone()), ("b".into(), i.clone())],
                            guard: None,
                            body: bin(
                                BinOp::Arith(Arith::Add, Num::Int),
                                local("a", i.clone()),
                                local("b", i.clone()),
                                i.clone(),
                            ),
                        }],
                    ),
                    i.clone(),
                )),
            },
            sum_pair_ty,
        ),
    );

    // opt_or : OptInt -> Int -> Int
    let opt_or_ty = fun_ty(&[opt_int_ty.clone(), i.clone()], i.clone());
    let opt_or = value_item(
        "opt_or",
        opt_or_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("o", opt_int_ty.clone()), param("d", i.clone())],
                body: Box::new(expr(
                    ExprKind::Match(
                        Box::new(local("o", opt_int_ty.clone())),
                        vec![
                            Arm {
                                pat: Pat::Con(none_ctor.clone(), Vec::new()),
                                binder_types: Vec::new(),
                                guard: None,
                                body: local("d", i.clone()),
                            },
                            Arm {
                                pat: Pat::Con(some_ctor.clone(), vec![Pat::Bind("v".into())]),
                                binder_types: vec![("v".into(), i.clone())],
                                guard: None,
                                body: local("v", i.clone()),
                            },
                        ],
                    ),
                    i.clone(),
                )),
            },
            opt_or_ty,
        ),
    );

    // apply_step : Int -> Step -> Int  (with non-escaping local closure `add_bias`)
    let cl_ty = fun_ty(slice::from_ref(&i), i.clone());
    let add_bias = expr(
        ExprKind::Lambda {
            params: vec![param("v", i.clone())],
            body: Box::new(bin(
                BinOp::Arith(Arith::Rem, Num::Int),
                bin(
                    BinOp::Arith(Arith::Add, Num::Int),
                    local("v", i.clone()),
                    local("bias", i.clone()),
                    i.clone(),
                ),
                int_lit(65521),
                i.clone(),
            )),
        },
        cl_ty.clone(),
    );
    let apply_step_ty = fun_ty(&[i.clone(), step_ty.clone()], i.clone());
    let apply_step = value_item(
        "apply_step",
        apply_step_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("bias", i.clone()), param("st", step_ty.clone())],
                body: Box::new(expr(
                    ExprKind::Block(
                        vec![Stmt::let_typed(
                            Pat::Bind("add_bias".into()),
                            vec![("add_bias".into(), cl_ty.clone())],
                            add_bias,
                        )],
                        Box::new(expr(
                            ExprKind::Match(
                                Box::new(local("st", step_ty.clone())),
                                vec![
                                    Arm {
                                        pat: Pat::Con(
                                            add_ctor.clone(),
                                            vec![Pat::Bind("a".into()), Pat::Bind("b".into())],
                                        ),
                                        binder_types: vec![
                                            ("a".into(), i.clone()),
                                            ("b".into(), i.clone()),
                                        ],
                                        guard: None,
                                        body: app(
                                            local("add_bias", cl_ty.clone()),
                                            bin(
                                                BinOp::Arith(Arith::Add, Num::Int),
                                                local("a", i.clone()),
                                                local("b", i.clone()),
                                                i.clone(),
                                            ),
                                            i.clone(),
                                        ),
                                    },
                                    Arm {
                                        pat: Pat::Con(
                                            scale_ctor.clone(),
                                            vec![Pat::Bind("k".into()), Pat::Bind("v".into())],
                                        ),
                                        binder_types: vec![
                                            ("k".into(), i.clone()),
                                            ("v".into(), i.clone()),
                                        ],
                                        guard: None,
                                        body: app(
                                            local("add_bias", cl_ty.clone()),
                                            bin(
                                                BinOp::Arith(Arith::Mul, Num::Int),
                                                local("k", i.clone()),
                                                local("v", i.clone()),
                                                i.clone(),
                                            ),
                                            i.clone(),
                                        ),
                                    },
                                ],
                            ),
                            i.clone(),
                        )),
                    ),
                    i.clone(),
                )),
            },
            apply_step_ty,
        ),
    );

    // run_all : Int -> Int
    // Exercises pair pass, Option Int match, immediately invoked closure, and 100k Step loop.
    let imm_lambda = app(
        expr(
            ExprKind::Lambda {
                params: vec![param("z", i.clone())],
                body: Box::new(bin(
                    BinOp::Arith(Arith::Add, Num::Int),
                    local("z", i.clone()),
                    int_lit(5),
                    i.clone(),
                )),
            },
            cl_ty,
        ),
        int_lit(7),
        i.clone(),
    );
    let call_pair = app(
        expr(
            ExprKind::Global {
                module: "Unbox".into(),
                name: "sum_pair".into(),
                type_args: Vec::new(),
            },
            fun_ty(slice::from_ref(&pair_ty), i.clone()),
        ),
        expr(ExprKind::Tuple(vec![int_lit(3), int_lit(4)]), pair_ty),
        i.clone(),
    );
    let call_opt_some = app(
        app(
            expr(
                ExprKind::Global {
                    module: "Unbox".into(),
                    name: "opt_or".into(),
                    type_args: Vec::new(),
                },
                fun_ty(&[opt_int_ty.clone(), i.clone()], i.clone()),
            ),
            app(
                expr(
                    ExprKind::Con(some_ctor),
                    fun_ty(slice::from_ref(&i), opt_int_ty.clone()),
                ),
                int_lit(10),
                opt_int_ty.clone(),
            ),
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        int_lit(99),
        i.clone(),
    );
    let call_opt_none = app(
        app(
            expr(
                ExprKind::Global {
                    module: "Unbox".into(),
                    name: "opt_or".into(),
                    type_args: Vec::new(),
                },
                fun_ty(&[opt_int_ty.clone(), i.clone()], i.clone()),
            ),
            expr(ExprKind::Con(none_ctor), opt_int_ty),
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        int_lit(20),
        i.clone(),
    );

    let step_if = expr(
        ExprKind::If(
            Box::new(bin(
                BinOp::Eq,
                bin(
                    BinOp::Arith(Arith::Rem, Num::Int),
                    expr(ExprKind::Var("i".into()), i.clone()),
                    int_lit(2),
                    i.clone(),
                ),
                int_lit(0),
                b.clone(),
            )),
            Box::new(app(
                app(
                    expr(
                        ExprKind::Con(add_ctor),
                        fun_ty(&[i.clone(), i.clone()], step_ty.clone()),
                    ),
                    expr(ExprKind::Var("s".into()), i.clone()),
                    fun_ty(slice::from_ref(&i), step_ty.clone()),
                ),
                bin(
                    BinOp::Arith(Arith::Rem, Num::Int),
                    expr(ExprKind::Var("i".into()), i.clone()),
                    int_lit(97),
                    i.clone(),
                ),
                step_ty.clone(),
            )),
            Box::new(app(
                app(
                    expr(
                        ExprKind::Con(scale_ctor),
                        fun_ty(&[i.clone(), i.clone()], step_ty.clone()),
                    ),
                    int_lit(3),
                    fun_ty(slice::from_ref(&i), step_ty.clone()),
                ),
                expr(ExprKind::Var("s".into()), i.clone()),
                step_ty.clone(),
            )),
        ),
        step_ty.clone(),
    );
    let while_body = expr(
        ExprKind::Block(
            vec![
                Stmt::let_typed(
                    Pat::Bind("step".into()),
                    vec![("step".into(), step_ty.clone())],
                    step_if,
                ),
                Stmt::Assign(
                    "s".into(),
                    app(
                        app(
                            expr(
                                ExprKind::Global {
                                    module: "Unbox".into(),
                                    name: "apply_step".into(),
                                    type_args: Vec::new(),
                                },
                                fun_ty(&[i.clone(), step_ty.clone()], i.clone()),
                            ),
                            int_lit(13),
                            fun_ty(slice::from_ref(&step_ty), i.clone()),
                        ),
                        local("step", step_ty),
                        i.clone(),
                    ),
                ),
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
    let while_loop = expr(
        ExprKind::Loop {
            condition: Box::new(bin(
                BinOp::Lt,
                expr(ExprKind::Var("i".into()), i.clone()),
                local("n", i.clone()),
                b,
            )),
            body: Box::new(while_body),
        },
        i.clone(),
    );

    let run_ty = fun_ty(slice::from_ref(&i), i.clone());
    let run_all = value_item(
        "run_all",
        run_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("n", i.clone())],
                body: Box::new(expr(
                    ExprKind::Block(
                        vec![
                            Stmt::Var {
                                name: "s".into(),
                                ty: Some(i.clone()),
                                value: int_lit(17),
                            },
                            Stmt::Var {
                                name: "i".into(),
                                ty: Some(i.clone()),
                                value: int_lit(0),
                            },
                            Stmt::Expr(while_loop),
                        ],
                        Box::new(bin(
                            BinOp::Arith(Arith::Add, Num::Int),
                            expr(ExprKind::Var("s".into()), i.clone()),
                            bin(
                                BinOp::Arith(Arith::Add, Num::Int),
                                bin(
                                    BinOp::Arith(Arith::Add, Num::Int),
                                    call_pair,
                                    imm_lambda,
                                    i.clone(),
                                ),
                                bin(
                                    BinOp::Arith(Arith::Add, Num::Int),
                                    call_opt_some,
                                    call_opt_none,
                                    i.clone(),
                                ),
                                i.clone(),
                            ),
                            i.clone(),
                        )),
                    ),
                    i.clone(),
                )),
            },
            run_ty,
        ),
    );

    make_program(vec![make_module(
        "Unbox",
        vec![sum_pair, opt_or, apply_step, run_all],
        vec![step_decl, opt_decl],
        vec![HostExport {
            name: "run_all".into(),
            export_name: "run_all".into(),
            span: s(),
        }],
    )])
}
