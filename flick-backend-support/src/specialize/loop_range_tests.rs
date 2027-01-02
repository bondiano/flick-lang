//! Unit tests for `#2535` bounded `Int` loop invariant proofs and refusal mutations.

use std::collections::BTreeMap;

use flick_ir::{Arith, BinOp, FileId, Lit, Num, Span, Stage};

use super::loop_range::{
    InlineOpBody, IntInterval, MAX_SPECIALIZE_LOOP_NODES, NoWrapFlags, prove_self_tail_invariant,
    prove_while_loop_invariant,
};
use super::{SpecExpr, SpecExprKind, SpecPat, SpecStmt, SymbolId, ValueRep};

fn sp() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn se(kind: SpecExprKind) -> SpecExpr {
    SpecExpr {
        kind,
        span: sp(),
        ty: None,
        rep: ValueRep::Boxed,
    }
}

fn lit_i(v: i32) -> SpecExpr {
    se(SpecExprKind::Lit(Lit::Int(v)))
}

fn var(name: &str) -> SpecExpr {
    se(SpecExprKind::Var(name.into()))
}

fn local(name: &str) -> SpecExpr {
    se(SpecExprKind::Local(name.into()))
}

fn bin(op: BinOp, l: SpecExpr, r: SpecExpr) -> SpecExpr {
    se(SpecExprKind::Binary(op, Box::new(l), Box::new(r)))
}

fn cond_i_lt_n() -> SpecExpr {
    bin(BinOp::Lt, var("i"), local("n"))
}

fn make_probe_body(
    mul_k: i32,
    add_k: i32,
    div_expr: SpecExpr,
    arm_body: SpecExpr,
) -> (SpecExpr, SpecExpr) {
    let rem = bin(
        BinOp::Arith(Arith::Rem, Num::Int),
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            bin(BinOp::Arith(Arith::Mul, Num::Int), var("x"), lit_i(mul_k)),
            lit_i(add_k),
        ),
        div_expr,
    );
    let perf = se(SpecExprKind::App {
        func: Box::new(se(SpecExprKind::Perform {
            effect: "Policy".into(),
            op: "adjust".into(),
            stages: vec![Stage::Runtime],
            dicts: Vec::new(),
        })),
        arg: Box::new(rem),
        stage: Stage::Pure,
        arg_first: false,
    });
    let body = se(SpecExprKind::Block(
        vec![
            SpecStmt::Assign("x".into(), perf),
            SpecStmt::Assign(
                "i".into(),
                bin(BinOp::Arith(Arith::Add, Num::Int), var("i"), lit_i(1)),
            ),
        ],
        Box::new(se(SpecExprKind::Lit(Lit::Unit))),
    ));
    (body, arm_body)
}

fn valid_arm(split: i32, then_delta: i32, else_delta: i32) -> SpecExpr {
    let then_op = if then_delta >= 0 {
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            local("v"),
            lit_i(then_delta),
        )
    } else {
        bin(
            BinOp::Arith(Arith::Sub, Num::Int),
            local("v"),
            lit_i(-then_delta),
        )
    };
    let else_op = if else_delta >= 0 {
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            local("v"),
            lit_i(else_delta),
        )
    } else {
        bin(
            BinOp::Arith(Arith::Sub, Num::Int),
            local("v"),
            lit_i(-else_delta),
        )
    };
    se(SpecExprKind::If(
        Box::new(bin(BinOp::Lt, local("v"), lit_i(split))),
        Box::new(then_op),
        Box::new(else_op),
    ))
}

#[test]
fn proves_control_probe_inline_handler_invariant() {
    let (body, arm) = make_probe_body(173, 13849, lit_i(65521), valid_arm(16384, 23, -7));
    let mut arms = BTreeMap::new();
    arms.insert(
        ("Policy".into(), "adjust".into()),
        InlineOpBody {
            param: "v",
            body: &arm,
        },
    );
    let proof = prove_while_loop_invariant(&cond_i_lt_n(), &body, &arms)
        .expect("control_probe invariant must prove");
    assert_eq!(proof.var_name, "x");
    assert_eq!(proof.invariant, IntInterval { lo: 0, hi: 65520 });
    assert_eq!(proof.urem_nodes.len(), 1);
    // `* 173`, `+ 13849`, `v + 23`, `v - 7`: all 4 operations have both nsw and nuw justified!
    assert_eq!(proof.no_wrap_nodes.len(), 4);
    assert!(proof.no_wrap_nodes.values().all(|f| *f
        == NoWrapFlags {
            nsw: true,
            nuw: true
        }));
}

#[test]
fn proves_direct_probe_let_and_branch_invariant() {
    let rem = bin(
        BinOp::Arith(Arith::Rem, Num::Int),
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            bin(BinOp::Arith(Arith::Mul, Num::Int), var("x"), lit_i(173)),
            lit_i(13849),
        ),
        lit_i(65521),
    );
    let body = se(SpecExprKind::Block(
        vec![
            SpecStmt::Let {
                pat: SpecPat::Bind("v".into()),
                binder_reps: Vec::new(),
                value: rem,
            },
            SpecStmt::Assign("x".into(), valid_arm(16384, 23, -7)),
            SpecStmt::Assign(
                "i".into(),
                bin(BinOp::Arith(Arith::Add, Num::Int), var("i"), lit_i(1)),
            ),
        ],
        Box::new(se(SpecExprKind::Lit(Lit::Unit))),
    ));
    let proof = prove_while_loop_invariant(&cond_i_lt_n(), &body, &BTreeMap::new())
        .expect("direct_probe invariant must prove");
    assert_eq!(proof.var_name, "x");
    assert_eq!(proof.invariant, IntInterval { lo: 0, hi: 65520 });
    assert_eq!(proof.urem_nodes.len(), 1);
}

#[test]
fn refuses_broken_induction_overflow_and_unknown_divisor() {
    let cases = [
        // 1. Breaks lower bound: v < 16384 -> v - 23 can go negative (-23).
        make_probe_body(173, 13849, lit_i(65521), valid_arm(16384, -23, 7)),
        // 2. Breaks lower bound via shifted threshold: v >= 6 -> v - 7 can be -1.
        make_probe_body(173, 13849, lit_i(65521), valid_arm(6, 23, -7)),
        // 3. Breaks upper bound: 16383 + 70000 > 65520.
        make_probe_body(173, 13849, lit_i(65521), valid_arm(16384, 70000, -7)),
        // 4. Intermediate multiplication overflows i32::MAX: 65520 * 40000 > 2^31 - 1.
        make_probe_body(40000, 13849, lit_i(65521), valid_arm(16384, 23, -7)),
        // 5. Negative constant addition makes dividend possibly negative when x = 0.
        make_probe_body(173, -10, lit_i(65521), valid_arm(16384, 23, -7)),
        // 6. Dynamic divisor of unknown sign (`% d`).
        make_probe_body(173, 13849, local("d"), valid_arm(16384, 23, -7)),
        // 7. Zero divisor (`% 0`).
        make_probe_body(173, 13849, lit_i(0), valid_arm(16384, 23, -7)),
        // 8. Negative divisor (`% -65521`).
        make_probe_body(173, 13849, lit_i(-65521), valid_arm(16384, 23, -7)),
    ];
    for (idx, (body, arm)) in cases.iter().enumerate() {
        let mut arms = BTreeMap::new();
        arms.insert(
            ("Policy".into(), "adjust".into()),
            InlineOpBody {
                param: "v",
                body: arm,
            },
        );
        assert!(
            prove_while_loop_invariant(&cond_i_lt_n(), body, &arms).is_none(),
            "mutated case #{idx} MUST be refused"
        );
    }
}

#[test]
fn refuses_oversized_loop_body_to_bound_code_duplication() {
    let mut stmts = Vec::new();
    for k in 0..MAX_SPECIALIZE_LOOP_NODES {
        stmts.push(SpecStmt::Let {
            pat: SpecPat::Bind(format!("tmp{k}")),
            binder_reps: Vec::new(),
            value: lit_i(i32::try_from(k).expect("small")),
        });
    }
    stmts.push(SpecStmt::Assign(
        "x".into(),
        bin(BinOp::Arith(Arith::Rem, Num::Int), var("x"), lit_i(65521)),
    ));
    let body = se(SpecExprKind::Block(
        stmts,
        Box::new(se(SpecExprKind::Lit(Lit::Unit))),
    ));
    assert!(prove_while_loop_invariant(&cond_i_lt_n(), &body, &BTreeMap::new()).is_none());
}

#[test]
fn proves_self_tail_modular_loop_and_refuses_overflow() {
    let sym = SymbolId("M.burn".into());
    let mk_body = |mul_k: i32, add_k: i32, mod_k: i32| {
        let next_v = bin(
            BinOp::Arith(Arith::Rem, Num::Int),
            bin(
                BinOp::Arith(Arith::Add, Num::Int),
                bin(BinOp::Arith(Arith::Mul, Num::Int), local("v"), lit_i(mul_k)),
                lit_i(add_k),
            ),
            lit_i(mod_k),
        );
        let call1 = se(SpecExprKind::App {
            func: Box::new(se(SpecExprKind::CallDirect {
                target: sym.clone(),
                dicts: Vec::new(),
            })),
            arg: Box::new(bin(
                BinOp::Arith(Arith::Sub, Num::Int),
                local("k"),
                lit_i(1),
            )),
            stage: Stage::Pure,
            arg_first: false,
        });
        let call2 = se(SpecExprKind::App {
            func: Box::new(call1),
            arg: Box::new(next_v),
            stage: Stage::Pure,
            arg_first: false,
        });
        se(SpecExprKind::If(
            Box::new(bin(BinOp::Le, local("k"), lit_i(0))),
            Box::new(local("v")),
            Box::new(call2),
        ))
    };

    let safe = mk_body(37, 13, 1009);
    let (idx, proof) = prove_self_tail_invariant(&sym, &[Some("k"), Some("v")], &safe)
        .expect("bounded modular self-tail loop must prove");
    assert_eq!(idx, 1);
    assert_eq!(proof.var_name, "v");
    assert_eq!(proof.invariant, IntInterval { lo: 0, hi: 1008 });
    assert_eq!(proof.urem_nodes.len(), 1);

    // Overflowing multiplication (1000000006 * 1664525 > i32::MAX) must fail closed.
    let overflowing = mk_body(1_664_525, 1_013_904_223, 1_000_000_007);
    assert!(prove_self_tail_invariant(&sym, &[Some("k"), Some("v")], &overflowing).is_none());
}
