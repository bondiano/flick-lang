//! Unit tests covering every explicit [`DefuncSkipReason`] decline path (`#2560`).

use std::slice;

use flick_ir::{Arith, BinOp, ExprKind, Handled, Handler, Num, OpArm, OpClass, Pat, Stage, Stmt};

use crate::opt::cost::InlineBudget;

use super::tests::{
    app, bin, bool_ty, ex, fun_ty, ilit, int_ty, loc, param, specialize_prog, two_way_loop_item,
    val_item,
};
use super::{DefuncConfig, DefuncSkipReason, MAX_FAMILY_SIZE, defunctionalize};

fn mk_add_lam(k: i32) -> flick_ir::Expr {
    let i = int_ty();
    let f_ty = fun_ty(slice::from_ref(&i), i.clone());
    ex(
        ExprKind::Lambda {
            params: vec![param("x", i.clone())],
            body: Box::new(bin(
                BinOp::Arith(Arith::Add, Num::Int),
                loc("x", i.clone()),
                ilit(k),
                i,
            )),
        },
        f_ty,
    )
}

#[test]
fn declines_family_too_large_and_budget_exceeded() {
    let i = int_ty();
    let b = bool_ty();
    let f_ty = fun_ty(slice::from_ref(&i), i.clone());

    let max_k = i32::try_from(MAX_FAMILY_SIZE).expect("MAX_FAMILY_SIZE fits i32");
    let mut chain = mk_add_lam(max_k);
    for k in (0..max_k).rev() {
        chain = ex(
            ExprKind::If(
                Box::new(bin(BinOp::Eq, loc("sel", i.clone()), ilit(k), b.clone())),
                Box::new(mk_add_lam(k)),
                Box::new(chain),
            ),
            f_ty.clone(),
        );
    }
    let big_item = val_item(
        "too_big",
        f_ty.clone(),
        ex(
            ExprKind::Lambda {
                params: vec![param("sel", i.clone())],
                body: Box::new(ex(
                    ExprKind::Block(
                        vec![Stmt::let_typed(
                            Pat::Bind("f".into()),
                            vec![("f".into(), f_ty.clone())],
                            chain,
                        )],
                        Box::new(app(loc("f", f_ty.clone()), ilit(1), i.clone())),
                    ),
                    i,
                )),
            },
            f_ty,
        ),
    );
    let (p1, mut s1) = specialize_prog(vec![big_item], "too_big");
    let r1 = defunctionalize(&mut s1, &DefuncConfig::default().with_lang(&p1.lang));
    assert_eq!(r1.admitted_sites, 0);
    assert_eq!(r1.skipped.get(&DefuncSkipReason::FamilyTooLarge), Some(&1));

    let (p2, mut s2) = specialize_prog(vec![two_way_loop_item()], "run");
    let tight = DefuncConfig::from_inline_budget(&InlineBudget {
        max_callee_nodes: 4,
        max_call_growth: 2,
        max_module_growth: 2,
    })
    .with_lang(&p2.lang);
    let r2 = defunctionalize(&mut s2, &tight);
    assert_eq!(r2.admitted_sites, 0);
    assert_eq!(r2.skipped.get(&DefuncSkipReason::BudgetExceeded), Some(&1));
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "verifies all five non-budget skip reasons end-to-end"
)]
fn declines_escaping_opaque_recursive_partial_and_effectful() {
    let i = int_ty();
    let b = bool_ty();
    let f_ty = fun_ty(slice::from_ref(&i), i.clone());

    // 1. EscapingValue
    let esc_choose = ex(
        ExprKind::If(
            Box::new(loc("c", b.clone())),
            Box::new(mk_add_lam(1)),
            Box::new(mk_add_lam(2)),
        ),
        f_ty.clone(),
    );
    let esc_item = val_item(
        "esc",
        fun_ty(slice::from_ref(&b), f_ty.clone()),
        ex(
            ExprKind::Lambda {
                params: vec![param("c", b.clone())],
                body: Box::new(ex(
                    ExprKind::Block(
                        vec![Stmt::let_typed(
                            Pat::Bind("f".into()),
                            vec![("f".into(), f_ty.clone())],
                            esc_choose,
                        )],
                        Box::new(loc("f", f_ty.clone())),
                    ),
                    f_ty.clone(),
                )),
            },
            fun_ty(slice::from_ref(&b), f_ty.clone()),
        ),
    );
    let (p3, mut s3) = specialize_prog(vec![esc_item], "esc");
    let r3 = defunctionalize(&mut s3, &DefuncConfig::default().with_lang(&p3.lang));
    assert_eq!(r3.skipped.get(&DefuncSkipReason::EscapingValue), Some(&1));

    // 2. OpaqueCallee
    let opq_choose = ex(
        ExprKind::If(
            Box::new(loc("c", b.clone())),
            Box::new(mk_add_lam(1)),
            Box::new(loc("cb", f_ty.clone())),
        ),
        f_ty.clone(),
    );
    let opq_item = val_item(
        "opq",
        fun_ty(&[b.clone(), f_ty.clone()], i.clone()),
        ex(
            ExprKind::Lambda {
                params: vec![param("c", b.clone()), param("cb", f_ty.clone())],
                body: Box::new(ex(
                    ExprKind::Block(
                        vec![Stmt::let_typed(
                            Pat::Bind("f".into()),
                            vec![("f".into(), f_ty.clone())],
                            opq_choose,
                        )],
                        Box::new(app(loc("f", f_ty.clone()), ilit(5), i.clone())),
                    ),
                    i.clone(),
                )),
            },
            fun_ty(&[b.clone(), f_ty.clone()], i.clone()),
        ),
    );
    let (p4, mut s4) = specialize_prog(vec![opq_item], "opq");
    let r4 = defunctionalize(&mut s4, &DefuncConfig::default().with_lang(&p4.lang));
    assert_eq!(r4.skipped.get(&DefuncSkipReason::OpaqueCallee), Some(&1));

    // 3. RecursiveCycle
    let rec_item = val_item(
        "rec_local",
        f_ty.clone(),
        ex(
            ExprKind::Lambda {
                params: vec![param("n", i.clone())],
                body: Box::new(ex(
                    ExprKind::Block(
                        vec![Stmt::Fun {
                            name: "f".into(),
                            rec: true,
                            type_params: Vec::new(),
                            dicts: Vec::new(),
                            dict_constraints: Vec::new(),
                            ty: Some(f_ty.clone()),
                            value: mk_add_lam(1),
                        }],
                        Box::new(app(loc("f", f_ty.clone()), loc("n", i.clone()), i.clone())),
                    ),
                    i.clone(),
                )),
            },
            f_ty.clone(),
        ),
    );
    let (p5, mut s5) = specialize_prog(vec![rec_item], "rec_local");
    let r5 = defunctionalize(&mut s5, &DefuncConfig::default().with_lang(&p5.lang));
    assert_eq!(r5.skipped.get(&DefuncSkipReason::RecursiveCycle), Some(&1));

    // 4. PartialAppMismatch
    let bin_fn_ty = fun_ty(&[i.clone(), i.clone()], i.clone());
    let mk_lam2 = |k: i32| {
        ex(
            ExprKind::Lambda {
                params: vec![param("x", i.clone()), param("y", i.clone())],
                body: Box::new(bin(
                    BinOp::Arith(Arith::Add, Num::Int),
                    loc("x", i.clone()),
                    bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        loc("y", i.clone()),
                        ilit(k),
                        i.clone(),
                    ),
                    i.clone(),
                )),
            },
            bin_fn_ty.clone(),
        )
    };
    let part_item = val_item(
        "part",
        fun_ty(slice::from_ref(&b), f_ty.clone()),
        ex(
            ExprKind::Lambda {
                params: vec![param("c", b.clone())],
                body: Box::new(ex(
                    ExprKind::Block(
                        vec![Stmt::let_typed(
                            Pat::Bind("f".into()),
                            vec![("f".into(), bin_fn_ty.clone())],
                            ex(
                                ExprKind::If(
                                    Box::new(loc("c", b.clone())),
                                    Box::new(mk_lam2(1)),
                                    Box::new(mk_lam2(2)),
                                ),
                                bin_fn_ty.clone(),
                            ),
                        )],
                        Box::new(app(loc("f", bin_fn_ty), ilit(3), f_ty.clone())),
                    ),
                    f_ty.clone(),
                )),
            },
            fun_ty(slice::from_ref(&b), f_ty.clone()),
        ),
    );
    let (p6, mut s6) = specialize_prog(vec![part_item], "part");
    let r6 = defunctionalize(&mut s6, &DefuncConfig::default().with_lang(&p6.lang));
    assert_eq!(
        r6.skipped.get(&DefuncSkipReason::PartialAppMismatch),
        Some(&1)
    );

    // 5. EffectfulOrSuspending
    let eff_lam = ex(
        ExprKind::Lambda {
            params: vec![param("x", i.clone())],
            body: Box::new(app(
                ex(
                    ExprKind::Perform {
                        effect: "E".into(),
                        op: "tick".into(),
                        stages: vec![Stage::Runtime],
                    },
                    f_ty.clone(),
                ),
                loc("x", i.clone()),
                i.clone(),
            )),
        },
        f_ty.clone(),
    );
    let eff_item = val_item(
        "eff",
        fun_ty(slice::from_ref(&b), i.clone()),
        ex(
            ExprKind::Lambda {
                params: vec![param("c", b.clone())],
                body: Box::new(ex(
                    ExprKind::Handle(Box::new(Handler {
                        effects: vec![Handled {
                            record: false,
                            effect: "E".into(),
                            operations: vec![OpArm {
                                name: "tick".into(),
                                class: OpClass::Tail,
                                dicts: 0,
                                arity: 1,
                                covers: true,
                                function: mk_add_lam(1),
                            }],
                        }],
                        body: ex(
                            ExprKind::Block(
                                vec![Stmt::let_typed(
                                    Pat::Bind("f".into()),
                                    vec![("f".into(), f_ty.clone())],
                                    ex(
                                        ExprKind::If(
                                            Box::new(loc("c", b.clone())),
                                            Box::new(eff_lam),
                                            Box::new(mk_add_lam(2)),
                                        ),
                                        f_ty.clone(),
                                    ),
                                )],
                                Box::new(app(loc("f", f_ty), ilit(4), i.clone())),
                            ),
                            i.clone(),
                        ),
                        ret: None,
                        errors: Vec::new(),
                    })),
                    i.clone(),
                )),
            },
            fun_ty(slice::from_ref(&b), i),
        ),
    );
    let (p7, mut s7) = specialize_prog(vec![eff_item], "eff");
    let r7 = defunctionalize(&mut s7, &DefuncConfig::default().with_lang(&p7.lang));
    assert_eq!(
        r7.skipped.get(&DefuncSkipReason::EffectfulOrSuspending),
        Some(&1)
    );
}
