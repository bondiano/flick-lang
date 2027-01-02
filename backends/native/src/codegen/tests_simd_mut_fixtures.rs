//! Negative proof-premise mutation fixtures for `#2562` dense SIMD refusal tests.

use std::slice;

use flick_ir::{
    Arith, BinOp, ExprKind, Handled, Handler, HostExport, Lit, Num, OpArm, OpClass, Program, Stage,
    Stmt, StorageOp, StorageOwner,
};

use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, int_lit, int_ty, local, make_module, make_program, param, s,
    value_item,
};
use super::tests_simd_fixtures::{
    add_extra_lang, float_ty, local_arr_ty, step_i, storage_e, unit_e, var_e,
};

/// Builds negative proof-premise mutation probes (must reject dense SIMD path & preserve exact semantics).
#[expect(
    clippy::too_many_lines,
    reason = "constructs all negative mutation probes (step=2, FP reduction, division, effect)"
)]
pub(super) fn build_mutated_dense_probes() -> Program {
    let i = int_ty();
    let b = bool_ty();
    let f = float_ty();
    let la_i = local_arr_ty(i.clone());
    let la_f = local_arr_ty(f.clone());
    let loc_r = StorageOwner::Local("r".into());

    // 1. Mutated stride: `i = i + 2`
    let step2_ty = fun_ty(&[la_i.clone(), i.clone()], i.clone());
    let mut_step2 = value_item(
        "mut_step2_i32",
        step2_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("a", la_i.clone()), param("n", i.clone())],
                body: Box::new(expr(
                    ExprKind::Block(
                        vec![
                            Stmt::var("i".into(), Some(i.clone()), int_lit(0)),
                            Stmt::var("acc".into(), Some(i.clone()), int_lit(0)),
                            Stmt::Expr(expr(
                                ExprKind::Loop {
                                    condition: Box::new(bin(
                                        BinOp::Lt,
                                        var_e("i", i.clone()),
                                        local("n", i.clone()),
                                        b.clone(),
                                    )),
                                    body: Box::new(expr(
                                        ExprKind::Block(
                                            vec![
                                                Stmt::Assign(
                                                    "acc".into(),
                                                    bin(
                                                        BinOp::Arith(Arith::Add, Num::Int),
                                                        var_e("acc", i.clone()),
                                                        storage_e(
                                                            StorageOp::ArrayLoad {
                                                                owner: loc_r.clone(),
                                                            },
                                                            vec![
                                                                local("a", la_i.clone()),
                                                                var_e("i", i.clone()),
                                                            ],
                                                            i.clone(),
                                                        ),
                                                        i.clone(),
                                                    ),
                                                ),
                                                step_i(2),
                                            ],
                                            Box::new(unit_e()),
                                        ),
                                        i.clone(),
                                    )),
                                },
                                i.clone(),
                            )),
                        ],
                        Box::new(var_e("acc", i.clone())),
                    ),
                    i.clone(),
                )),
            },
            step2_ty,
        ),
    );

    // 2. Non-associative IEEE 754 Float reduction (`sum = sum + a[i]`)
    let fp_ty = fun_ty(&[la_f.clone(), i.clone()], f.clone());
    let mut_fp = value_item(
        "mut_fp_reduce",
        fp_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("a", la_f.clone()), param("n", i.clone())],
                body: Box::new(expr(
                    ExprKind::Block(
                        vec![
                            Stmt::var("i".into(), Some(i.clone()), int_lit(0)),
                            Stmt::var(
                                "sum".into(),
                                Some(f.clone()),
                                expr(ExprKind::Lit(Lit::Float(0.0)), f.clone()),
                            ),
                            Stmt::Expr(expr(
                                ExprKind::Loop {
                                    condition: Box::new(bin(
                                        BinOp::Lt,
                                        var_e("i", i.clone()),
                                        local("n", i.clone()),
                                        b.clone(),
                                    )),
                                    body: Box::new(expr(
                                        ExprKind::Block(
                                            vec![
                                                Stmt::Assign(
                                                    "sum".into(),
                                                    bin(
                                                        BinOp::Arith(Arith::Add, Num::Float),
                                                        var_e("sum", f.clone()),
                                                        storage_e(
                                                            StorageOp::ArrayLoad {
                                                                owner: loc_r.clone(),
                                                            },
                                                            vec![
                                                                local("a", la_f),
                                                                var_e("i", i.clone()),
                                                            ],
                                                            f.clone(),
                                                        ),
                                                        f.clone(),
                                                    ),
                                                ),
                                                step_i(1),
                                            ],
                                            Box::new(unit_e()),
                                        ),
                                        i.clone(),
                                    )),
                                },
                                i.clone(),
                            )),
                        ],
                        Box::new(var_e("sum", f.clone())),
                    ),
                    f,
                )),
            },
            fp_ty,
        ),
    );

    // 3. Trapping/checked division inside loop (`dst[i] = src[i] / d`)
    let div_ty = fun_ty(
        &[la_i.clone(), la_i.clone(), i.clone(), i.clone()],
        i.clone(),
    );
    let mut_div = value_item(
        "mut_div_i32",
        div_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![
                    param("src", la_i.clone()),
                    param("dst", la_i.clone()),
                    param("n", i.clone()),
                    param("d", i.clone()),
                ],
                body: Box::new(expr(
                    ExprKind::Block(
                        vec![
                            Stmt::var("i".into(), Some(i.clone()), int_lit(0)),
                            Stmt::Expr(expr(
                                ExprKind::Loop {
                                    condition: Box::new(bin(
                                        BinOp::Lt,
                                        var_e("i", i.clone()),
                                        local("n", i.clone()),
                                        b.clone(),
                                    )),
                                    body: Box::new(expr(
                                        ExprKind::Block(
                                            vec![
                                                Stmt::Expr(storage_e(
                                                    StorageOp::ArrayStore {
                                                        owner: loc_r.clone(),
                                                    },
                                                    vec![
                                                        local("dst", la_i.clone()),
                                                        var_e("i", i.clone()),
                                                        bin(
                                                            BinOp::Arith(Arith::Div, Num::Int),
                                                            storage_e(
                                                                StorageOp::ArrayLoad {
                                                                    owner: loc_r.clone(),
                                                                },
                                                                vec![
                                                                    local("src", la_i.clone()),
                                                                    var_e("i", i.clone()),
                                                                ],
                                                                i.clone(),
                                                            ),
                                                            local("d", i.clone()),
                                                            i.clone(),
                                                        ),
                                                    ],
                                                    i.clone(),
                                                )),
                                                step_i(1),
                                            ],
                                            Box::new(unit_e()),
                                        ),
                                        i.clone(),
                                    )),
                                },
                                i.clone(),
                            )),
                        ],
                        Box::new(local("n", i.clone())),
                    ),
                    i.clone(),
                )),
            },
            div_ty,
        ),
    );

    // 4. Effectful `Perform` inside loop body (must refuse dense SIMD even with pure inline handler)
    let eff_ty = fun_ty(&[la_i.clone(), i.clone()], i.clone());
    let k_ty = fun_ty(slice::from_ref(&i), i.clone());
    let arm_fn = expr(
        ExprKind::Lambda {
            params: vec![param("v", i.clone()), param("resume", k_ty.clone())],
            body: Box::new(app(
                local("resume", k_ty.clone()),
                bin(
                    BinOp::Arith(Arith::Add, Num::Int),
                    local("v", i.clone()),
                    int_lit(1),
                    i.clone(),
                ),
                i.clone(),
            )),
        },
        fun_ty(&[i.clone(), k_ty], i.clone()),
    );
    let perf_step = app(
        expr(
            ExprKind::Perform {
                effect: "MutDense.Tick".into(),
                op: "bump".into(),
                stages: vec![Stage::Runtime],
            },
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        storage_e(
            StorageOp::ArrayLoad { owner: loc_r },
            vec![local("a", la_i.clone()), var_e("i", i.clone())],
            i.clone(),
        ),
        i.clone(),
    );
    let mut_eff = value_item(
        "mut_effect_loop",
        eff_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("a", la_i), param("n", i.clone())],
                body: Box::new(expr(
                    ExprKind::Handle(Box::new(Handler {
                        effects: vec![Handled {
                            record: false,
                            effect: "MutDense.Tick".into(),
                            operations: vec![OpArm {
                                name: "bump".into(),
                                class: OpClass::Control,
                                dicts: 0,
                                arity: 1,
                                covers: true,
                                function: arm_fn,
                            }],
                        }],
                        body: expr(
                            ExprKind::Block(
                                vec![
                                    Stmt::var("i".into(), Some(i.clone()), int_lit(0)),
                                    Stmt::var("acc".into(), Some(i.clone()), int_lit(0)),
                                    Stmt::Expr(expr(
                                        ExprKind::Loop {
                                            condition: Box::new(bin(
                                                BinOp::Lt,
                                                var_e("i", i.clone()),
                                                local("n", i.clone()),
                                                b,
                                            )),
                                            body: Box::new(expr(
                                                ExprKind::Block(
                                                    vec![
                                                        Stmt::Assign(
                                                            "acc".into(),
                                                            bin(
                                                                BinOp::Arith(Arith::Add, Num::Int),
                                                                var_e("acc", i.clone()),
                                                                perf_step,
                                                                i.clone(),
                                                            ),
                                                        ),
                                                        step_i(1),
                                                    ],
                                                    Box::new(unit_e()),
                                                ),
                                                i.clone(),
                                            )),
                                        },
                                        i.clone(),
                                    )),
                                ],
                                Box::new(var_e("acc", i.clone())),
                            ),
                            i.clone(),
                        ),
                        ret: None,
                        errors: Vec::new(),
                    })),
                    i,
                )),
            },
            eff_ty,
        ),
    );

    let exports = [
        "mut_step2_i32",
        "mut_fp_reduce",
        "mut_div_i32",
        "mut_effect_loop",
    ]
    .into_iter()
    .map(|name| HostExport {
        name: name.into(),
        export_name: name.into(),
        span: s(),
    })
    .collect();
    let mut prog = make_program(vec![make_module(
        "MutDense",
        vec![mut_step2, mut_fp, mut_div, mut_eff],
        Vec::new(),
        exports,
    )]);
    add_extra_lang(&mut prog);
    prog
}
