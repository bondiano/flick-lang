//! Unit and property-based soundness tests for [`RelDomain`] against an
//! exact signed 32-bit wrapping/`safeDiv` evaluator (`#2761`).

use std::rc::Rc;

use super::formula::Value;
use super::interval::Op;
use super::rel::{RelDomain, RelOp};
use crate::types::lang::Lang;

fn local(id: u32) -> Value {
    Value::Local(id)
}

fn length(xs: u32) -> Value {
    Value::Length(Lang::ListLength, Rc::new(local(xs)))
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % n as u64).expect("small")
    }
}

/// Exact Flick `Int` truncated division (matching `safeDiv 32 true`).
fn flick_int_div(a: i32, b: i32) -> i32 {
    if b == 0 { 0 } else { a.wrapping_div(b) }
}

#[test]
fn safe_midpoint_proves_bounds_and_succ_without_overflow() {
    let mut rel = RelDomain::new();
    let low = local(1);
    let high = local(2);
    let n = length(3);
    let dist = local(4);
    let half = local(5);
    let mid = local(6);
    let next = local(7);
    let one = rel.intern_lit(1).expect("lit");
    rel.learn_compare(&low, Op::Ge, 0, true);
    rel.learn_order(&low, &high, true);
    rel.learn_order(&n, &high, false); // high <= n
    let i_low = rel.intern(&low).expect("low");
    let i_high = rel.intern(&high).expect("high");
    let i_dist = rel.intern(&dist).expect("dist");
    let i_half = rel.intern(&half).expect("half");
    let i_mid = rel.intern(&mid).expect("mid");
    let i_next = rel.intern(&next).expect("next");
    rel.add_op(RelOp::Sub {
        dst: i_dist,
        lhs: i_high,
        rhs: i_low,
    });
    rel.add_op(RelOp::DivConst {
        dst: i_half,
        lhs: i_dist,
        divisor: 2,
    });
    rel.add_op(RelOp::Add {
        dst: i_mid,
        lhs: i_low,
        rhs: i_half,
    });
    rel.add_op(RelOp::Add {
        dst: i_next,
        lhs: i_mid,
        rhs: one,
    });
    rel.close();

    assert_eq!(rel.decide_compare(&mid, Op::Ge, 0), Some(true));
    assert_eq!(rel.decide_order(&mid, &high), Some(true));
    assert_eq!(rel.decide_order(&mid, &n), Some(true));
    assert_eq!(rel.decide_order(&mid, &low), Some(false)); // low <= mid
    assert_eq!(rel.decide_compare(&next, Op::Ge, 0), Some(true));
    assert_eq!(rel.decide_order(&high, &next), Some(false)); // next <= high
    assert_eq!(rel.decide_order(&n, &next), Some(false)); // next <= n
}

#[test]
fn overflowing_sum_midpoint_is_refused() {
    let mut rel = RelDomain::new();
    let low = local(1);
    let high = local(2);
    let n = length(3);
    let sum = local(4);
    let mid = local(5);
    rel.learn_compare(&low, Op::Ge, 0, true);
    rel.learn_order(&low, &high, true);
    rel.learn_order(&n, &high, false);
    let i_low = rel.intern(&low).expect("low");
    let i_high = rel.intern(&high).expect("high");
    let i_sum = rel.intern(&sum).expect("sum");
    let i_mid = rel.intern(&mid).expect("mid");
    rel.add_op(RelOp::Add {
        dst: i_sum,
        lhs: i_low,
        rhs: i_high,
    });
    rel.add_op(RelOp::DivConst {
        dst: i_mid,
        lhs: i_sum,
        divisor: 2,
    });
    rel.close();

    assert_eq!(rel.decide_compare(&mid, Op::Ge, 0), None);
    assert_eq!(rel.decide_order(&mid, &n), None);
}

#[test]
fn subtraction_without_lower_bound_is_refused() {
    let mut rel = RelDomain::new();
    let low = local(1);
    let high = local(2);
    let n = length(3);
    let dist = local(4);
    let half = local(5);
    let mid = local(6);
    // Missing `low >= 0`: `high - low` can wrap when `low < 0`.
    rel.learn_order(&low, &high, true);
    rel.learn_order(&n, &high, false);
    let i_low = rel.intern(&low).expect("low");
    let i_high = rel.intern(&high).expect("high");
    let i_dist = rel.intern(&dist).expect("dist");
    let i_half = rel.intern(&half).expect("half");
    let i_mid = rel.intern(&mid).expect("mid");
    rel.add_op(RelOp::Sub {
        dst: i_dist,
        lhs: i_high,
        rhs: i_low,
    });
    rel.add_op(RelOp::DivConst {
        dst: i_half,
        lhs: i_dist,
        divisor: 2,
    });
    rel.add_op(RelOp::Add {
        dst: i_mid,
        lhs: i_low,
        rhs: i_half,
    });
    rel.close();

    assert_eq!(rel.decide_compare(&mid, Op::Ge, 0), None);
    assert_eq!(rel.decide_order(&mid, &n), None);
}

#[test]
fn budget_exhaustion_discards_unproved_implications() {
    let mut rel = RelDomain::with_budget(2);
    let a = local(1);
    let b = local(2);
    let c = local(3);
    let d = local(4);
    rel.learn_order(&a, &b, true);
    rel.learn_order(&b, &c, true);
    rel.learn_order(&c, &d, true);
    rel.close();
    assert!(rel.is_exhausted());
    assert_eq!(rel.decide_order(&a, &d), None);
}

#[test]
fn contradictory_relational_facts_stay_conservative() {
    let mut rel = RelDomain::new();
    let a = local(1);
    let b = local(2);
    rel.learn_order(&a, &b, true);
    rel.learn_order(&b, &a, true);
    rel.close();
    assert_eq!(rel.decide_order(&a, &b), None);
    assert_eq!(rel.decide_compare(&a, Op::Ge, 0), None);
}

#[derive(Clone, Copy)]
enum ConcreteOp {
    Add(usize, usize),
    Sub(usize, usize),
    DivConst(usize, i32),
}

#[derive(Clone, Copy)]
enum Constraint {
    Compare(usize, Op, i32, bool),
    Order(usize, usize, bool),
}

impl Constraint {
    fn holds(self, vals: &[i32]) -> bool {
        match self {
            Constraint::Compare(i, op, c, res) => {
                let cmp = match op {
                    Op::Lt => vals[i] < c,
                    Op::Le => vals[i] <= c,
                    Op::Gt => vals[i] > c,
                    Op::Ge => vals[i] >= c,
                };
                cmp == res
            }
            Constraint::Order(i, j, res) => (vals[i] < vals[j]) == res,
        }
    }
}

struct RelCase {
    rel: RelDomain,
    constraints: Vec<Constraint>,
    ops: Vec<(usize, ConcreteOp)>,
}

fn sample_rel_case(rng: &mut Rng, vals_id: &[Value; 6]) -> RelCase {
    const BOUNDS: [i32; 7] = [i32::MIN, -1, 0, 1, 2, i32::MAX - 1, i32::MAX];
    const DIVISORS: [i32; 4] = [1, 2, 3, 4];
    const OPS: [Op; 4] = [Op::Lt, Op::Le, Op::Gt, Op::Ge];

    let mut rel = RelDomain::new();
    let mut idx = [0usize; 6];
    for (slot, val) in idx.iter_mut().zip(vals_id) {
        *slot = rel.intern(val).expect("fits MAX_VARS");
    }

    let mut constraints = Vec::new();
    for _ in 0..=rng.below(4) {
        if rng.below(2) == 0 {
            let v = rng.below(3);
            let op = OPS[rng.below(OPS.len())];
            let c = BOUNDS[rng.below(BOUNDS.len())];
            let res = rng.below(2) == 0;
            rel.learn_compare(&vals_id[v], op, c, res);
            constraints.push(Constraint::Compare(v, op, c, res));
        } else {
            let a = rng.below(3);
            let b = (a + 1 + rng.below(2)) % 3;
            let res = rng.below(2) == 0;
            rel.learn_order(&vals_id[a], &vals_id[b], res);
            constraints.push(Constraint::Order(a, b, res));
        }
    }

    let mut ops = Vec::new();
    for dst in 3..6 {
        let op = match rng.below(3) {
            0 => {
                let a = rng.below(dst);
                let b = rng.below(dst);
                rel.add_op(RelOp::Add {
                    dst: idx[dst],
                    lhs: idx[a],
                    rhs: idx[b],
                });
                ConcreteOp::Add(a, b)
            }
            1 => {
                let a = rng.below(dst);
                let b = rng.below(dst);
                rel.add_op(RelOp::Sub {
                    dst: idx[dst],
                    lhs: idx[a],
                    rhs: idx[b],
                });
                ConcreteOp::Sub(a, b)
            }
            _ => {
                let a = rng.below(dst);
                let k = DIVISORS[rng.below(DIVISORS.len())];
                rel.add_op(RelOp::DivConst {
                    dst: idx[dst],
                    lhs: idx[a],
                    divisor: i64::from(k),
                });
                ConcreteOp::DivConst(a, k)
            }
        };
        ops.push((dst, op));
    }

    rel.close();
    RelCase {
        rel,
        constraints,
        ops,
    }
}

fn verify_rel_case(case: &RelCase, vals_id: &[Value; 6]) -> (usize, usize) {
    const SAMPLES: [i32; 12] = [
        i32::MIN,
        i32::MIN + 1,
        -10,
        -2,
        -1,
        0,
        1,
        2,
        10,
        i32::MAX - 2,
        i32::MAX - 1,
        i32::MAX,
    ];

    let mut compare_verdicts = Vec::new();
    let mut order_verdicts = Vec::new();
    for dst in 3..6 {
        for op in [Op::Ge, Op::Lt] {
            if let Some(ans) = case.rel.decide_compare(&vals_id[dst], op, 0) {
                compare_verdicts.push((dst, op, 0, ans));
            }
        }
        for other in 0..6 {
            if other != dst
                && let Some(ans) = case.rel.decide_order(&vals_id[dst], &vals_id[other])
            {
                order_verdicts.push((dst, other, ans));
            }
        }
    }
    let proved = compare_verdicts.len() + order_verdicts.len();
    if proved == 0 {
        return (0, 0);
    }

    let mut witnesses = 0usize;
    for &x0 in &SAMPLES {
        for &x1 in &SAMPLES {
            for &x2 in &SAMPLES {
                if x2 < 0 {
                    continue; // length >= 0
                }
                let mut env = [x0, x1, x2, 0, 0, 0];
                if !case.constraints.iter().all(|c| c.holds(&env)) {
                    continue;
                }
                for &(dst, op) in &case.ops {
                    env[dst] = match op {
                        ConcreteOp::Add(a, b) => env[a].wrapping_add(env[b]),
                        ConcreteOp::Sub(a, b) => env[a].wrapping_sub(env[b]),
                        ConcreteOp::DivConst(a, k) => flick_int_div(env[a], k),
                    };
                }
                witnesses += 1;
                for &(dst, op, c, ans) in &compare_verdicts {
                    let actual = match op {
                        Op::Ge => env[dst] >= c,
                        Op::Lt => env[dst] < c,
                        _ => unreachable!(),
                    };
                    assert_eq!(
                        actual, ans,
                        "unsound compare verdict on var {dst} ({op:?} {c}) for env={env:?}"
                    );
                }
                for &(dst, other, ans) in &order_verdicts {
                    assert_eq!(
                        env[dst] < env[other],
                        ans,
                        "unsound order verdict on {dst} < {other} for env={env:?}"
                    );
                }
            }
        }
    }
    (proved, witnesses)
}

/// Property test: every bound or ordering `RelDomain` decides holds under exact
/// signed 32-bit wrapping arithmetic (`wrapping_add`/`wrapping_sub`/`safeDiv`)
/// for every concrete valuation satisfying the input facts, including near
/// `i32::MIN` and `i32::MAX`.
#[test]
fn rel_domain_is_sound_against_wrapping_int32_oracle() {
    let mut rng = Rng(0x517c_c1b7_2722_0a95);
    let vals_id: [Value; 6] = [local(0), local(1), length(2), local(3), local(4), local(5)];
    let (mut proved, mut witnesses) = (0usize, 0usize);
    for _ in 0..800 {
        let case = sample_rel_case(&mut rng, &vals_id);
        let (p, w) = verify_rel_case(&case, &vals_id);
        proved += p;
        witnesses += w;
    }
    assert!(
        proved > 500 && witnesses > 5_000,
        "expected rich coverage: proved={proved}, witnesses={witnesses}"
    );
}
