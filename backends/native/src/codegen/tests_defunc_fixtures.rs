//! Flick IR fixture builders for `#2560` native defunctionalization tests.

use std::slice;

use flick_ir::{
    Adapter, Arith, BinOp, Binding, Expr, ExprKind, Foreign, ForeignMode, Handled, Handler, IrType,
    Item, ItemKind, Lit, Module, Num, OpArm, OpClass, Pat, Program, Stage, Stmt, TypeRef,
};

use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program,
    param, s, str_ty, value_item,
};

fn unit_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Unit".into(),
        args: Vec::new(),
    })
}

fn mod_plain(name: &str, items: Vec<Item>) -> Module {
    make_module(name, items, Vec::new(), Vec::new())
}

fn let_one(name: &str, ty: TypeRef, value: Expr) -> Stmt {
    Stmt::let_typed(Pat::Bind(name.into()), vec![(name.into(), ty)], value)
}

fn if_e(cond: Expr, then_br: Expr, else_br: Expr, ty: TypeRef) -> Expr {
    expr(
        ExprKind::If(Box::new(cond), Box::new(then_br), Box::new(else_br)),
        ty,
    )
}

fn lam(params: Vec<flick_ir::Param>, body: Expr, ty: TypeRef) -> Expr {
    expr(
        ExprKind::Lambda {
            params,
            body: Box::new(body),
        },
        ty,
    )
}

fn blk(stmts: Vec<Stmt>, tail: Expr, ty: TypeRef) -> Expr {
    expr(ExprKind::Block(stmts, Box::new(tail)), ty)
}

fn iadd(l: Expr, r: Expr) -> Expr {
    bin(BinOp::Arith(Arith::Add, Num::Int), l, r, int_ty())
}

fn imul(l: Expr, r: Expr) -> Expr {
    bin(BinOp::Arith(Arith::Mul, Num::Int), l, r, int_ty())
}

fn var_ref(name: &str) -> Expr {
    expr(ExprKind::Var(name.into()), int_ty())
}

fn mk_add_lam(k: i32) -> Expr {
    let i = int_ty();
    let f_ty = fun_ty(slice::from_ref(&i), i.clone());
    lam(
        vec![param("x", i.clone())],
        iadd(local("x", i), int_lit(k)),
        f_ty,
    )
}

fn string_length_module() -> Module {
    mod_plain(
        "String",
        vec![Item {
            kind: ItemKind::Foreign(Foreign {
                name: "length".into(),
                source_name: None,
                mode: ForeignMode::Pure,
                binding: Binding::Module {
                    from: "flick:rt".into(),
                    name: "length".into(),
                },
                stages: vec![false],
                dicts: 0,
                arity: 1,
                adapter: Adapter::default(),
                catch: None,
                type_params: Vec::new(),
                ty: Some(fun_ty(&[str_ty()], int_ty())),
            }),
            span: s(),
        }],
    )
}

pub(super) fn build_mixed_capture_branch_program() -> Program {
    let i = int_ty();
    let b = bool_ty();
    let st = str_ty();
    let u = unit_ty();
    let f_ty = fun_ty(slice::from_ref(&i), i.clone());

    let msg_val = bin(
        BinOp::Concat,
        expr(ExprKind::Lit(Lit::String("ab".into())), st.clone()),
        expr(ExprKind::Lit(Lit::String("c!".into())), st.clone()),
        st.clone(),
    );
    let len_call = app(
        global("String", "length", fun_ty(slice::from_ref(&st), i.clone())),
        local("msg", st.clone()),
        i.clone(),
    );
    let lam_managed = blk(
        vec![let_one("msg", st, msg_val)],
        lam(
            vec![param("x", i.clone())],
            iadd(local("x", i.clone()), len_call),
            f_ty.clone(),
        ),
        f_ty.clone(),
    );
    let lam_scalar = lam(
        vec![param("x", i.clone())],
        iadd(
            imul(local("x", i.clone()), int_lit(2)),
            local("bias", i.clone()),
        ),
        f_ty.clone(),
    );
    let choose = if_e(
        local("cond", b.clone()),
        lam_managed,
        lam_scalar,
        f_ty.clone(),
    );
    let loop_expr = expr(
        ExprKind::Loop {
            condition: Box::new(bin(
                BinOp::Lt,
                var_ref("i"),
                local("n", i.clone()),
                b.clone(),
            )),
            body: Box::new(blk(
                vec![
                    Stmt::Assign(
                        "acc".into(),
                        iadd(
                            var_ref("acc"),
                            app(local("f", f_ty.clone()), var_ref("i"), i.clone()),
                        ),
                    ),
                    Stmt::Assign("i".into(), iadd(var_ref("i"), int_lit(1))),
                ],
                expr(ExprKind::Lit(Lit::Unit), u.clone()),
                u.clone(),
            )),
        },
        u,
    );

    let run_ty = fun_ty(&[b.clone(), i.clone(), i.clone()], i.clone());
    let run_item = value_item(
        "run_branch",
        run_ty.clone(),
        lam(
            vec![
                param("cond", b),
                param("bias", i.clone()),
                param("n", i.clone()),
            ],
            blk(
                vec![
                    let_one("f", f_ty, choose),
                    Stmt::Var {
                        name: "i".into(),
                        ty: Some(i.clone()),
                        value: int_lit(0),
                    },
                    Stmt::Var {
                        name: "acc".into(),
                        ty: Some(i.clone()),
                        value: int_lit(0),
                    },
                    Stmt::Expr(loop_expr),
                ],
                var_ref("acc"),
                i,
            ),
            run_ty,
        ),
    );
    make_program(vec![
        string_length_module(),
        mod_plain("Defunc", vec![run_item]),
    ])
}

#[expect(
    clippy::too_many_lines,
    reason = "constructs closure factory + self-tail-recursive higher-order worker IR fixture"
)]
pub(super) fn build_factory_worker_program() -> Program {
    let i = int_ty();
    let b = bool_ty();
    let f_ty = fun_ty(slice::from_ref(&i), i.clone());
    let factory_ty = fun_ty(&[b.clone(), i.clone()], f_ty.clone());
    let factory = value_item(
        "choose",
        factory_ty.clone(),
        lam(
            vec![param("cond", b.clone()), param("bias", i.clone())],
            if_e(
                local("cond", b.clone()),
                lam(
                    vec![param("x", i.clone())],
                    iadd(local("x", i.clone()), local("bias", i.clone())),
                    f_ty.clone(),
                ),
                lam(
                    vec![param("x", i.clone())],
                    imul(local("x", i.clone()), int_lit(2)),
                    f_ty.clone(),
                ),
                f_ty.clone(),
            ),
            factory_ty.clone(),
        ),
    );
    let worker_ty = fun_ty(&[f_ty.clone(), i.clone(), i.clone()], i.clone());
    let rec_call = app(
        app(
            app(
                global("FoldMod", "fold_n", worker_ty.clone()),
                local("f", f_ty.clone()),
                fun_ty(&[i.clone(), i.clone()], i.clone()),
            ),
            bin(
                BinOp::Arith(Arith::Sub, Num::Int),
                local("n", i.clone()),
                int_lit(1),
                i.clone(),
            ),
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        iadd(
            local("acc", i.clone()),
            app(local("f", f_ty.clone()), local("n", i.clone()), i.clone()),
        ),
        i.clone(),
    );
    let worker = value_item(
        "fold_n",
        worker_ty.clone(),
        lam(
            vec![
                param("f", f_ty.clone()),
                param("n", i.clone()),
                param("acc", i.clone()),
            ],
            if_e(
                bin(BinOp::Le, local("n", i.clone()), int_lit(0), b.clone()),
                local("acc", i.clone()),
                rec_call,
                i.clone(),
            ),
            worker_ty.clone(),
        ),
    );
    let run_ty = fun_ty(&[b.clone(), i.clone(), i.clone()], i.clone());
    let call_choose = app(
        app(
            global("FoldMod", "choose", factory_ty),
            local("cond", b.clone()),
            fun_ty(slice::from_ref(&i), f_ty.clone()),
        ),
        local("bias", i.clone()),
        f_ty.clone(),
    );
    let call_worker = app(
        app(
            app(
                global("FoldMod", "fold_n", worker_ty),
                local("f", f_ty.clone()),
                fun_ty(&[i.clone(), i.clone()], i.clone()),
            ),
            local("n", i.clone()),
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        int_lit(0),
        i.clone(),
    );
    let runner = value_item(
        "run_fold",
        run_ty.clone(),
        lam(
            vec![
                param("cond", b),
                param("bias", i.clone()),
                param("n", i.clone()),
            ],
            blk(vec![let_one("f", f_ty, call_choose)], call_worker, i),
            run_ty,
        ),
    );
    make_program(vec![mod_plain("FoldMod", vec![factory, worker, runner])])
}

#[expect(
    clippy::too_many_lines,
    reason = "constructs escaping, opaque, partially applied, and effectful fallback fixtures"
)]
pub(super) fn build_fallback_program() -> Program {
    let i = int_ty();
    let b = bool_ty();
    let f_ty = fun_ty(slice::from_ref(&i), i.clone());

    let make_esc_ty = fun_ty(&[b.clone(), i.clone()], f_ty.clone());
    let make_esc = value_item(
        "make_esc",
        make_esc_ty.clone(),
        lam(
            vec![param("c", b.clone()), param("k", i.clone())],
            blk(
                vec![let_one(
                    "f",
                    f_ty.clone(),
                    if_e(
                        local("c", b.clone()),
                        lam(
                            vec![param("x", i.clone())],
                            iadd(local("x", i.clone()), local("k", i.clone())),
                            f_ty.clone(),
                        ),
                        mk_add_lam(10),
                        f_ty.clone(),
                    ),
                )],
                local("f", f_ty.clone()),
                f_ty.clone(),
            ),
            make_esc_ty.clone(),
        ),
    );
    let call_esc_ty = fun_ty(&[b.clone(), i.clone(), i.clone()], i.clone());
    let esc_fn_val = app(
        app(
            global("Fallback", "make_esc", make_esc_ty),
            local("c", b.clone()),
            fun_ty(slice::from_ref(&i), f_ty.clone()),
        ),
        local("k", i.clone()),
        f_ty.clone(),
    );
    let call_esc = value_item(
        "call_esc",
        call_esc_ty.clone(),
        lam(
            vec![
                param("c", b.clone()),
                param("k", i.clone()),
                param("x", i.clone()),
            ],
            blk(
                vec![let_one("g", f_ty.clone(), esc_fn_val)],
                app(local("g", f_ty.clone()), local("x", i.clone()), i.clone()),
                i.clone(),
            ),
            call_esc_ty,
        ),
    );

    let opq_ty = fun_ty(&[b.clone(), f_ty.clone(), i.clone()], i.clone());
    let apply_opq = value_item(
        "apply_opq",
        opq_ty.clone(),
        lam(
            vec![
                param("c", b.clone()),
                param("cb", f_ty.clone()),
                param("x", i.clone()),
            ],
            blk(
                vec![let_one(
                    "f",
                    f_ty.clone(),
                    if_e(
                        local("c", b.clone()),
                        mk_add_lam(3),
                        local("cb", f_ty.clone()),
                        f_ty.clone(),
                    ),
                )],
                app(local("f", f_ty.clone()), local("x", i.clone()), i.clone()),
                i.clone(),
            ),
            opq_ty.clone(),
        ),
    );
    let call_opq_ty = fun_ty(&[b.clone(), i.clone()], i.clone());
    let call_opq = value_item(
        "call_opq",
        call_opq_ty.clone(),
        lam(
            vec![param("c", b.clone()), param("x", i.clone())],
            app(
                app(
                    app(
                        global("Fallback", "apply_opq", opq_ty),
                        local("c", b.clone()),
                        fun_ty(&[f_ty.clone(), i.clone()], i.clone()),
                    ),
                    mk_add_lam(20),
                    f_ty.clone(),
                ),
                local("x", i.clone()),
                i.clone(),
            ),
            call_opq_ty,
        ),
    );

    // Partially applied top-level 2-arg functions chosen dynamically at runtime.
    let bin_fn_ty = fun_ty(&[i.clone(), i.clone()], i.clone());
    let add2_a = value_item(
        "add2_a",
        bin_fn_ty.clone(),
        lam(
            vec![param("x", i.clone()), param("y", i.clone())],
            iadd(
                local("x", i.clone()),
                iadd(local("y", i.clone()), int_lit(1)),
            ),
            bin_fn_ty.clone(),
        ),
    );
    let add2_b = value_item(
        "add2_b",
        bin_fn_ty.clone(),
        lam(
            vec![param("x", i.clone()), param("y", i.clone())],
            iadd(
                local("x", i.clone()),
                iadd(local("y", i.clone()), int_lit(2)),
            ),
            bin_fn_ty.clone(),
        ),
    );
    let part_ty = fun_ty(&[b.clone(), i.clone()], i.clone());
    let call_part = value_item(
        "call_part",
        part_ty.clone(),
        lam(
            vec![param("c", b.clone()), param("y", i.clone())],
            blk(
                vec![let_one(
                    "f",
                    f_ty.clone(),
                    if_e(
                        local("c", b.clone()),
                        app(
                            global("Fallback", "add2_a", bin_fn_ty.clone()),
                            int_lit(10),
                            f_ty.clone(),
                        ),
                        app(
                            global("Fallback", "add2_b", bin_fn_ty),
                            int_lit(10),
                            f_ty.clone(),
                        ),
                        f_ty.clone(),
                    ),
                )],
                app(local("f", f_ty.clone()), local("y", i.clone()), i.clone()),
                i.clone(),
            ),
            part_ty,
        ),
    );

    // Closure live across a suspending `OpClass::Control` `Handle` (`E.step`).
    let resume_ty = fun_ty(slice::from_ref(&i), i.clone());
    let step_arm = OpArm {
        name: "step".into(),
        class: OpClass::Control,
        dicts: 0,
        arity: 1,
        covers: true,
        function: lam(
            vec![param("v", i.clone()), param("resume", resume_ty.clone())],
            iadd(
                app(
                    local("resume", resume_ty.clone()),
                    iadd(local("v", i.clone()), int_lit(1)),
                    i.clone(),
                ),
                int_lit(1),
            ),
            fun_ty(&[i.clone(), resume_ty], i.clone()),
        ),
    };
    let perform_step = app(
        expr(
            ExprKind::Perform {
                effect: "E".into(),
                op: "step".into(),
                stages: vec![Stage::Runtime],
            },
            f_ty.clone(),
        ),
        local("x", i.clone()),
        i.clone(),
    );
    let eff_ty = fun_ty(&[b.clone(), i.clone()], i.clone());
    let eff_branch = value_item(
        "eff_branch",
        eff_ty.clone(),
        lam(
            vec![param("c", b.clone()), param("x", i.clone())],
            blk(
                vec![let_one(
                    "f",
                    f_ty.clone(),
                    if_e(local("c", b), mk_add_lam(100), mk_add_lam(5), f_ty.clone()),
                )],
                expr(
                    ExprKind::Handle(Box::new(Handler {
                        effects: vec![Handled {
                            record: false,
                            effect: "E".into(),
                            operations: vec![step_arm],
                        }],
                        body: blk(
                            vec![let_one("y", i.clone(), perform_step)],
                            app(local("f", f_ty), local("y", i.clone()), i.clone()),
                            i.clone(),
                        ),
                        ret: None,
                        errors: Vec::new(),
                    })),
                    i.clone(),
                ),
                i,
            ),
            eff_ty,
        ),
    );

    make_program(vec![mod_plain(
        "Fallback",
        vec![
            make_esc, call_esc, apply_opq, call_opq, add2_a, add2_b, call_part, eff_branch,
        ],
    )])
}
