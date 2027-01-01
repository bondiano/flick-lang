//! What an operator of literals gives, against the policy and against the
//! optimizer, whose functions the checker does not use.

use flick_backend_support::Known;
use flick_backend_support::opt::simplify;
use flick_ir::{Arith, BinOp, Expr, ExprKind, Lit, Num};

use super::{local, span};
use crate::logic::Literal;
use crate::logic::rewrite::Undecided;
use crate::logic::rewrite::numbers::{Folds, Operator};

fn lit(literal: Lit) -> Expr {
    Expr::new(ExprKind::Lit(literal), span())
}

fn neg(num: Num, x: Lit) -> Expr {
    Expr::new(ExprKind::Neg(num, Box::new(lit(x))), span())
}

fn binary(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr::new(ExprKind::Binary(op, Box::new(a), Box::new(b)), span())
}

fn arith(op: Arith, num: Num, a: Lit, b: Lit) -> Expr {
    binary(BinOp::Arith(op, num), lit(a), lit(b))
}

fn value(e: &Expr) -> Lit {
    Folds::of(e)
        .unwrap_or_else(|why| panic!("{e:?}: {why:?}"))
        .1
}

/// One value, where the sign of a zero counts and the bits of `NaN` do not.
fn same(a: &Lit, b: &Lit) -> bool {
    match (a, b) {
        (Lit::Float(a), Lit::Float(b)) if a.is_nan() => b.is_nan(),
        (Lit::Float32(a), Lit::Float32(b)) if a.is_nan() => b.is_nan(),
        (a, b) => Literal(a.clone()) == Literal(b.clone()),
    }
}

/// The examples of `docs/backends/numeric-policy.md`, and what is at the ends of
/// each width.
#[test]
fn an_operator_gives_what_the_policy_says() {
    use Arith::{Add, Div, Mul, Rem, Sub};
    use Lit::{Float, Float32, Int, Int8, Int16, Int64, UInt8, UInt16, UInt32, UInt64};
    let inf = f64::INFINITY;
    for (e, expected) in [
        (arith(Add, Num::Int8, Int8(127), Int8(1)), Int8(-128)),
        (
            arith(Add, Num::Int16, Int16(32767), Int16(1)),
            Int16(-32768),
        ),
        (arith(Add, Num::Int, Int(i32::MAX), Int(1)), Int(i32::MIN)),
        (arith(Sub, Num::Int, Int(i32::MIN), Int(1)), Int(i32::MAX)),
        (arith(Mul, Num::Int, Int(65536), Int(65536)), Int(0)),
        (
            arith(Add, Num::Int64, Int64(i64::MAX), Int64(1)),
            Int64(i64::MIN),
        ),
        (
            arith(Mul, Num::Int64, Int64(i64::MIN), Int64(i64::MIN)),
            Int64(0),
        ),
        (arith(Add, Num::UInt8, UInt8(255), UInt8(1)), UInt8(0)),
        (arith(Sub, Num::UInt8, UInt8(0), UInt8(1)), UInt8(255)),
        (arith(Sub, Num::UInt16, UInt16(0), UInt16(1)), UInt16(65535)),
        (
            arith(Mul, Num::UInt32, UInt32(u32::MAX), UInt32(u32::MAX)),
            UInt32(1),
        ),
        (
            arith(Mul, Num::UInt64, UInt64(u64::MAX), UInt64(u64::MAX)),
            UInt64(1),
        ),
        (neg(Num::Int8, Int8(-128)), Int8(-128)),
        (neg(Num::Int, Int(i32::MIN)), Int(i32::MIN)),
        (neg(Num::UInt8, UInt8(1)), UInt8(255)),
        // division
        (arith(Div, Num::Int8, Int8(-7), Int8(2)), Int8(-3)),
        (arith(Div, Num::Int8, Int8(5), Int8(0)), Int8(0)),
        (arith(Div, Num::Int8, Int8(-128), Int8(-1)), Int8(-128)),
        (arith(Div, Num::Int, Int(7), Int(0)), Int(0)),
        (arith(Div, Num::Int, Int(i32::MIN), Int(-1)), Int(i32::MIN)),
        (
            arith(Div, Num::UInt64, UInt64(u64::MAX), UInt64(2)),
            UInt64(i64::MAX as u64),
        ),
        (arith(Rem, Num::Int8, Int8(-7), Int8(2)), Int8(-1)),
        (arith(Rem, Num::Int8, Int8(7), Int8(-2)), Int8(1)),
        (arith(Rem, Num::Int, Int(7), Int(0)), Int(0)),
        (arith(Rem, Num::Int64, Int64(i64::MIN), Int64(-1)), Int64(0)),
        // floats
        (
            arith(Add, Num::Float32, Float32(16_777_216.0), Float32(1.0)),
            Float32(16_777_216.0),
        ),
        (
            arith(Div, Num::Float32, Float32(1.0), Float32(-0.0)),
            Float32(f32::NEG_INFINITY),
        ),
        (arith(Div, Num::Float, Float(1.0), Float(0.0)), Float(inf)),
        (
            arith(Div, Num::Float, Float(0.0), Float(0.0)),
            Float(f64::NAN),
        ),
        (
            arith(Sub, Num::Float, Float(inf), Float(inf)),
            Float(f64::NAN),
        ),
        (arith(Mul, Num::Float, Float(0.0), Float(-1.0)), Float(-0.0)),
        (arith(Add, Num::Float, Float(-0.0), Float(0.0)), Float(0.0)),
        (
            arith(Add, Num::Float, Float(0.1), Float(0.2)),
            Float(0.300_000_000_000_000_04),
        ),
        (neg(Num::Float, Float(0.0)), Float(-0.0)),
    ] {
        let found = value(&e);
        assert!(same(&found, &expected), "{e:?} gives {found:?}");
    }
    let (zero, nan) = (Float(0.0), Float(f64::NAN));
    for (op, a, b, expected) in [
        (BinOp::Eq, nan.clone(), nan.clone(), true),
        (BinOp::NotEq, nan.clone(), nan.clone(), false),
        (BinOp::Eq, zero.clone(), Float(-0.0), true),
        (BinOp::Le, nan.clone(), nan.clone(), false),
        (BinOp::Ge, nan, zero.clone(), false),
        (BinOp::Lt, Float(-0.0), zero, false),
        (BinOp::Lt, Int(i32::MIN), Int(i32::MAX), true),
        (BinOp::Lt, UInt64(1), UInt64(u64::MAX), true),
        (BinOp::Same, Int(3), Int(3), true),
        (BinOp::NotSame, Int(3), Int(3), false),
    ] {
        let e = binary(op, lit(a), lit(b));
        assert!(same(&value(&e), &Lit::Bool(expected)), "{e:?}");
    }
}

/// Values at and around the ends of `num`.
fn ends(num: Num) -> Vec<Lit> {
    fn floats<T: Copy>(finite: [T; 6], odd: [T; 3]) -> Vec<T> {
        finite.into_iter().chain(odd).collect()
    }
    macro_rules! integers {
        ($lit:path, $ty:ty) => {{
            let (least, most) = (<$ty>::MIN, <$ty>::MAX);
            let near = [least, least + 1, 0, 1, 2, 7, most / 2, most - 1, most];
            // minus one and minus two, or the two largest
            let low = [1, 2].map(|n| (0 as $ty).wrapping_sub(n));
            near.into_iter().chain(low).map($lit).collect()
        }};
    }
    match num {
        Num::Int => integers!(Lit::Int, i32),
        Num::Int8 => integers!(Lit::Int8, i8),
        Num::Int16 => integers!(Lit::Int16, i16),
        Num::Int64 => integers!(Lit::Int64, i64),
        Num::UInt8 => integers!(Lit::UInt8, u8),
        Num::UInt16 => integers!(Lit::UInt16, u16),
        Num::UInt32 => integers!(Lit::UInt32, u32),
        Num::UInt64 => integers!(Lit::UInt64, u64),
        Num::Float => floats(
            [0.0, -0.0, 0.1, -1.0, f64::MAX, f64::from_bits(1)],
            [f64::INFINITY, f64::NEG_INFINITY, f64::NAN],
        )
        .into_iter()
        .map(Lit::Float)
        .collect(),
        Num::Float32 => floats(
            [0.0, -0.0, 0.1, -1.0, f32::MAX, f32::from_bits(1)],
            [f32::INFINITY, f32::NEG_INFINITY, f32::NAN],
        )
        .into_iter()
        .map(Lit::Float32)
        .collect(),
        Num::BigInt => Vec::new(),
    }
}

#[test]
fn the_optimizer_and_the_checker_compute_the_same() {
    use Arith::{Add, Div, Mul, Rem, Sub};
    use BinOp::{Eq, Ge, Gt, Le, Lt, NotEq, NotSame, Same};
    let (mut agreed, mut unfolded) = (0, Vec::new());
    for num in Num::ALL {
        let arith = [Add, Sub, Mul, Div, Rem].map(|op| BinOp::Arith(op, num));
        let compared = [Lt, Le, Gt, Ge, Eq, NotEq, Same, NotSame];
        let ends = ends(num);
        let mut each: Vec<_> = ends.iter().map(|x| neg(num, x.clone())).collect();
        for op in arith.into_iter().chain(compared) {
            let pairs = ends.iter().flat_map(|a| ends.iter().map(move |b| (a, b)));
            each.extend(pairs.map(|(a, b)| binary(op, lit(a.clone()), lit(b.clone()))));
        }
        for e in each {
            let Ok((folds, found)) = Folds::of(&e) else {
                continue;
            };
            let mut folded = e.clone();
            simplify(&mut folded, &Known::of(&[]));
            match &folded.kind {
                ExprKind::Lit(other) => {
                    assert!(same(other, &found), "{e:?}: {other:?} and {found:?}");
                    agreed += 1;
                }
                _ => unfolded.push(folds.steps[0].operator),
            }
        }
    }
    unfolded.dedup();
    // the optimizer leaves the sign of a float to the backend
    assert_eq!(unfolded, [Operator::Neg(Num::Float)]);
    assert!(agreed > 10_000, "{agreed}");
}

#[test]
fn an_operator_without_a_rule_is_not_supported() {
    let int = |n| Lit::Int(n);
    let big = || Lit::BigInt("2".into());
    let text = || Lit::String("a".into());
    for e in [
        arith(Arith::Pow, Num::Int, int(2), int(3)),
        arith(Arith::Rem, Num::Float, Lit::Float(5.5), Lit::Float(2.0)),
        arith(Arith::Pow, Num::Float, Lit::Float(2.0), Lit::Float(0.5)),
        arith(Arith::Add, Num::BigInt, big(), big()),
        neg(Num::BigInt, big()),
        binary(BinOp::Eq, lit(big()), lit(big())),
        binary(BinOp::Concat, lit(text()), lit(text())),
        binary(BinOp::Eq, lit(text()), lit(text())),
        binary(BinOp::Same, lit(Lit::Float(0.0)), lit(Lit::Float(0.0))),
        // the operator and its operands are of different types
        arith(Arith::Add, Num::Int, Lit::Int64(1), Lit::Int64(1)),
        arith(Arith::Add, Num::Float32, Lit::Float(1.0), Lit::Float(1.0)),
        arith(Arith::Add, Num::Int64, int(1), int(1)),
        neg(Num::Int8, int(1)),
        binary(BinOp::Lt, lit(int(1)), lit(Lit::Int64(1))),
        // it is known only when the program runs
        binary(
            BinOp::Arith(Arith::Mul, Num::Float),
            local("x"),
            lit(Lit::Float(0.0)),
        ),
    ] {
        let found = Folds::of(&e);
        let refused = matches!(found, Err(Undecided::Unsupported(_)));
        assert!(refused, "{e:?}: {found:?}");
    }
}

type Edit = fn(&mut Folds);

#[test]
fn each_step_of_a_certificate_is_computed_again() {
    let product = arith(Arith::Mul, Num::Int, Lit::Int(6), Lit::Int(7));
    let region = binary(
        BinOp::Arith(Arith::Sub, Num::Int),
        product,
        lit(Lit::Int(2)),
    );
    let (folds, result) = Folds::of(&region).expect("a certificate");
    let result = lit(result);
    assert_eq!(result.kind, ExprKind::Lit(Lit::Int(40)));
    assert_eq!(folds.check(&region, &result), Ok(()));
    let edits: [(&str, Edit); 7] = [
        ("policy", |f| f.policy += 1),
        ("result", |f| f.steps[0].result = Lit::Int(43)),
        ("operand", |f| f.steps[0].operands[0] = Lit::Int(7)),
        ("width", |f| {
            f.steps[0].operator = Operator::Binary(BinOp::Arith(Arith::Mul, Num::Int64));
        }),
        ("order", |f| f.steps.swap(0, 1)),
        ("missing", |f| f.steps.truncate(1)),
        ("extra", |f| f.steps.push(f.steps[1].clone())),
    ];
    for (what, edit) in edits {
        let mut folds = folds.clone();
        edit(&mut folds);
        let found = folds.check(&region, &result);
        assert!(
            matches!(found, Err(Undecided::Numbers(_))),
            "{what}: {found:?}"
        );
    }
    for other in [lit(Lit::Int(41)), lit(Lit::Int64(40)), region.clone()] {
        let found = folds.check(&region, &other);
        assert!(matches!(found, Err(Undecided::Numbers(_))), "{other:?}");
    }
}
