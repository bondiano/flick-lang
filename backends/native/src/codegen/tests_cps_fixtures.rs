//! Synthetic IR fixtures for `#2532` (`suspend_pressure`, sync fast-path, `return` clause,
//! and dead-vs-live continuation frame slot sizing).

use std::slice;

use flick_ir::{
    Arith, BinOp, Expr, ExprKind, Handled, Handler, HostExport, IrType, Lit, Num, OpArm, OpClass,
    Pat, Stage, Stmt, TypeRef,
};

use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program,
    param, s, value_item,
};

pub(super) fn perform_expr(effect: &str, op: &str, arg: Expr, ret_ty: TypeRef) -> Expr {
    let arg_ty = arg.ty.clone().expect("arg ty");
    app(
        expr(
            ExprKind::Perform {
                effect: effect.into(),
                op: op.into(),
                stages: vec![Stage::Runtime],
            },
            fun_ty(&[arg_ty], ret_ty.clone()),
        ),
        arg,
        ret_ty,
    )
}

pub(super) fn host_export(name: &str) -> HostExport {
    HostExport {
        name: name.into(),
        export_name: name.into(),
        span: s(),
    }
}

/// Builds the `#2527` `suspend_pressure` loop + sync fast-path + `return`-clause fixture.
#[expect(
    clippy::too_many_lines,
    reason = "constructs suspend_pressure, sync fast-path, and return-clause IR definitions"
)]
pub(super) fn build_suspend_pressure_program() -> flick_ir::Program {
    let i = int_ty();
    let unit = TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Unit".into(),
        args: Vec::new(),
    });
    let b = bool_ty();
    let resume_ty = fun_ty(slice::from_ref(&i), i.clone());

    let step_arm = OpArm {
        name: "step".into(),
        class: OpClass::Control,
        dicts: 0,
        arity: 1,
        covers: true,
        function: expr(
            ExprKind::Lambda {
                params: vec![param("v", i.clone()), param("resume", resume_ty.clone())],
                body: Box::new(bin(
                    BinOp::Arith(Arith::Add, Num::Int),
                    app(
                        local("resume", resume_ty.clone()),
                        bin(
                            BinOp::Arith(Arith::Add, Num::Int),
                            local("v", i.clone()),
                            int_lit(1),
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
    };

    let handle_step = expr(
        ExprKind::Handle(Box::new(Handler {
            body: perform_expr(
                "Accum",
                "step",
                bin(
                    BinOp::Arith(Arith::Rem, Num::Int),
                    expr(ExprKind::Var("i".into()), i.clone()),
                    int_lit(13),
                    i.clone(),
                ),
                i.clone(),
            ),
            ret: None,
            effects: vec![Handled {
                record: false,
                effect: "Accum".into(),
                operations: vec![step_arm.clone()],
            }],
            errors: Vec::new(),
        })),
        i.clone(),
    );

    let loop_body = expr(
        ExprKind::Block(
            vec![
                Stmt::Let {
                    pat: Pat::Bind("d".into()),
                    binder_types: vec![("d".into(), i.clone())],
                    value: handle_step,
                },
                Stmt::Assign(
                    "total".into(),
                    bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        expr(ExprKind::Var("total".into()), i.clone()),
                        local("d", i.clone()),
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
            Box::new(expr(ExprKind::Lit(Lit::Unit), unit.clone())),
        ),
        unit.clone(),
    );

    let run_fn_ty = fun_ty(slice::from_ref(&i), i.clone());
    let run = value_item(
        "run",
        run_fn_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("n", i.clone())],
                body: Box::new(expr(
                    ExprKind::Block(
                        vec![
                            Stmt::var("i".into(), Some(i.clone()), int_lit(0)),
                            Stmt::var("total".into(), Some(i.clone()), int_lit(0)),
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
                                unit,
                            )),
                        ],
                        Box::new(expr(ExprKind::Var("total".into()), i.clone())),
                    ),
                    i.clone(),
                )),
            },
            run_fn_ty.clone(),
        ),
    );

    // maybe_susp(flag) = if flag == 0 then 42 else Accum.step 10
    let maybe_susp = value_item(
        "maybe_susp",
        run_fn_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("flag", i.clone())],
                body: Box::new(expr(
                    ExprKind::If(
                        Box::new(bin(BinOp::Eq, local("flag", i.clone()), int_lit(0), b)),
                        Box::new(int_lit(42)),
                        Box::new(perform_expr("Accum", "step", int_lit(10), i.clone())),
                    ),
                    i.clone(),
                )),
            },
            run_fn_ty.clone(),
        ),
    );

    // fast_sync(flag) = try maybe_susp flag with | Accum.step v -> resume (v + 1) + 1
    let fast_sync = value_item(
        "fast_sync",
        run_fn_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("flag", i.clone())],
                body: Box::new(expr(
                    ExprKind::Handle(Box::new(Handler {
                        body: app(
                            global("CpsTest", "maybe_susp", run_fn_ty.clone()),
                            local("flag", i.clone()),
                            i.clone(),
                        ),
                        ret: None,
                        effects: vec![Handled {
                            record: false,
                            effect: "Accum".into(),
                            operations: vec![step_arm.clone()],
                        }],
                        errors: Vec::new(),
                    })),
                    i.clone(),
                )),
            },
            run_fn_ty.clone(),
        ),
    );

    // ret_clause(x) = try Accum.step x with | return r -> r * 10 | Accum.step v -> resume (v + 1) + 1
    let ret_clause = value_item(
        "ret_clause",
        run_fn_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("x", i.clone())],
                body: Box::new(expr(
                    ExprKind::Handle(Box::new(Handler {
                        body: perform_expr("Accum", "step", local("x", i.clone()), i.clone()),
                        ret: Some(expr(
                            ExprKind::Lambda {
                                params: vec![param("r", i.clone())],
                                body: Box::new(bin(
                                    BinOp::Arith(Arith::Mul, Num::Int),
                                    local("r", i.clone()),
                                    int_lit(10),
                                    i.clone(),
                                )),
                            },
                            run_fn_ty.clone(),
                        )),
                        effects: vec![Handled {
                            record: false,
                            effect: "Accum".into(),
                            operations: vec![step_arm],
                        }],
                        errors: Vec::new(),
                    })),
                    i,
                )),
            },
            run_fn_ty,
        ),
    );

    let module = make_module(
        "CpsTest",
        vec![run, maybe_susp, fast_sync, ret_clause],
        Vec::new(),
        vec![
            host_export("run"),
            host_export("fast_sync"),
            host_export("ret_clause"),
        ],
    );
    make_program(vec![module])
}

/// Builds a suspending function comparing dead locals vs live locals across `Perform`.
pub(super) fn build_dead_vs_live_program(use_live: bool) -> flick_ir::Program {
    let i = int_ty();
    let fn_ty = fun_ty(slice::from_ref(&i), i.clone());
    let mut stmts = Vec::new();
    for k in 1..=6 {
        let name = format!("v{k}");
        stmts.push(Stmt::Let {
            pat: Pat::Bind(name.clone()),
            binder_types: vec![(name, i.clone())],
            value: bin(
                BinOp::Arith(Arith::Add, Num::Int),
                local("x", i.clone()),
                int_lit(k),
                i.clone(),
            ),
        });
    }
    stmts.push(Stmt::Let {
        pat: Pat::Bind("res".into()),
        binder_types: vec![("res".into(), i.clone())],
        value: perform_expr("Accum", "step", local("x", i.clone()), i.clone()),
    });
    let tail = if use_live {
        let mut acc = local("res", i.clone());
        for k in 1..=6 {
            acc = bin(
                BinOp::Arith(Arith::Add, Num::Int),
                acc,
                local(&format!("v{k}"), i.clone()),
                i.clone(),
            );
        }
        acc
    } else {
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            local("res", i.clone()),
            int_lit(1),
            i.clone(),
        )
    };
    let work = value_item(
        "work",
        fn_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("x", i.clone())],
                body: Box::new(expr(ExprKind::Block(stmts, Box::new(tail)), i)),
            },
            fn_ty,
        ),
    );
    make_program(vec![make_module(
        "FrameSize",
        vec![work],
        Vec::new(),
        Vec::new(),
    )])
}
