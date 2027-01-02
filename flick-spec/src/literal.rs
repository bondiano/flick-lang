//! Operators on literals, as the program computes them: whole numbers of a
//! fixed width wrap around, and a division by zero is zero.

use std::mem;

use flick_backend_support::consteval::{self, Const, Op};
use flick_backend_support::numeric::{Num, int_arith};
use flick_ir::{Arith, BinOp, Lit};
use fln_literals::bigint_signed_digits_value;

use crate::term::Term;

/// The result, unless no backend is certain to compute it. A backend computes as
/// the operator says, so numbers of another type than its own have none.
pub fn binary(op: BinOp, left: &Lit, right: &Lit) -> Option<Lit> {
    let typed = match op {
        BinOp::Arith(_, num) => [left, right].map(number) == [Some(num); 2],
        _ => mem::discriminant(left) == mem::discriminant(right),
    };
    if !typed {
        return None;
    }
    if let (BinOp::Arith(op, Num::Int), Lit::Int(left), Lit::Int(right)) = (op, left, right) {
        return Some(Lit::Int(int_arith(op, *left, *right)));
    }
    if matches!((left, right), (Lit::Unit, Lit::Unit)) {
        return matches!(op, BinOp::Eq).then_some(Lit::Bool(true));
    }
    consteval::binary(token(op)?, constant(left)?, constant(right)?).map(lit)
}

pub fn negative(num: Num, value: &Lit) -> Option<Lit> {
    if number(value) != Some(num) {
        return None;
    }
    match (num, value) {
        (Num::Int, Lit::Int(value)) => Some(Lit::Int(value.wrapping_neg())),
        _ => consteval::prefix(Op::Minus, constant(value)?).map(lit),
    }
}

/// The type of a number.
const fn number(lit: &Lit) -> Option<Num> {
    Some(match lit {
        Lit::Int(_) => Num::Int,
        Lit::Int8(_) => Num::Int8,
        Lit::Int16(_) => Num::Int16,
        Lit::Int64(_) => Num::Int64,
        Lit::UInt8(_) => Num::UInt8,
        Lit::UInt16(_) => Num::UInt16,
        Lit::UInt32(_) => Num::UInt32,
        Lit::UInt64(_) => Num::UInt64,
        Lit::Float(_) => Num::Float,
        Lit::Float32(_) => Num::Float32,
        Lit::BigInt(_) => Num::BigInt,
        Lit::String(_) | Lit::Bool(_) | Lit::Unit => return None,
    })
}

/// Whether a value is NaN. `==` says that it equals itself, and a pattern and
/// `===` say that it does not.
pub fn is_nan(term: &Term) -> bool {
    match term {
        Term::Lit(Lit::Float(x)) => x.is_nan(),
        Term::Lit(Lit::Float32(x)) => x.is_nan(),
        _ => false,
    }
}

/// The literal with the digits that a computed number has: `0x10n` is `16n`.
pub fn plain(lit: &Lit) -> Lit {
    match lit {
        Lit::BigInt(digits) => match bigint_signed_digits_value(digits) {
            Some(value) => Lit::BigInt(value.to_string()),
            None => lit.clone(),
        },
        other => other.clone(),
    }
}

/// A whole number without a size.
pub fn unbounded(lit: &Lit) -> Lit {
    let digits = match lit {
        Lit::Int(x) => x.to_string(),
        Lit::Int8(x) => x.to_string(),
        Lit::Int16(x) => x.to_string(),
        Lit::Int64(x) => x.to_string(),
        Lit::UInt8(x) => x.to_string(),
        Lit::UInt16(x) => x.to_string(),
        Lit::UInt32(x) => x.to_string(),
        Lit::UInt64(x) => x.to_string(),
        other => return other.clone(),
    };
    Lit::BigInt(digits)
}

/// The operator on whole numbers without a size.
pub const fn unbounded_op(op: BinOp) -> BinOp {
    match op {
        BinOp::Arith(op, num) => BinOp::Arith(op, unbounded_num(num)),
        op => op,
    }
}

pub const fn unbounded_num(num: Num) -> Num {
    match num {
        Num::Float | Num::Float32 => num,
        _ => Num::BigInt,
    }
}

/// Whether the term is a whole number that is not negative.
pub fn is_natural(term: &Term) -> bool {
    matches!(term, Term::Lit(Lit::BigInt(digits)) if !digits.starts_with('-'))
}

const fn token(op: BinOp) -> Option<Op> {
    Some(match op {
        BinOp::Or => Op::OrOr,
        BinOp::And => Op::AndAnd,
        BinOp::Eq | BinOp::Same => Op::EqEq,
        BinOp::NotEq | BinOp::NotSame => Op::NotEq,
        BinOp::Lt => Op::Lt,
        BinOp::Le => Op::Le,
        BinOp::Gt => Op::Gt,
        BinOp::Ge => Op::Ge,
        BinOp::Concat => Op::PlusPlus,
        BinOp::ListConcat => return None,
        BinOp::Arith(op, _) => match op {
            Arith::Add => Op::Plus,
            Arith::Sub => Op::Minus,
            Arith::Mul => Op::Star,
            Arith::Div => Op::Slash,
            Arith::Rem => Op::Percent,
            Arith::Pow => Op::StarStar,
        },
    })
}

fn constant(lit: &Lit) -> Option<Const> {
    Some(match lit {
        Lit::Int(x) => Const::Number(f64::from(*x)),
        Lit::Int8(x) => Const::Int8(*x),
        Lit::Int16(x) => Const::Int16(*x),
        Lit::Int64(x) => Const::Int64(*x),
        Lit::UInt8(x) => Const::UInt8(*x),
        Lit::UInt16(x) => Const::UInt16(*x),
        Lit::UInt32(x) => Const::UInt32(*x),
        Lit::UInt64(x) => Const::UInt64(*x),
        Lit::Float(x) => Const::Number(*x),
        Lit::Float32(x) => Const::Float32(*x),
        Lit::BigInt(digits) => Const::BigInt(bigint_signed_digits_value(digits)?),
        Lit::String(text) => Const::String(text.clone()),
        Lit::Bool(value) => Const::Bool(*value),
        Lit::Unit => return None,
    })
}

/// A number is a `Float` here: the results of `Int` do not come this way.
fn lit(value: Const) -> Lit {
    match value {
        Const::Number(x) => Lit::Float(x),
        Const::Float32(x) => Lit::Float32(x),
        Const::Int8(x) => Lit::Int8(x),
        Const::Int16(x) => Lit::Int16(x),
        Const::Int64(x) => Lit::Int64(x),
        Const::UInt8(x) => Lit::UInt8(x),
        Const::UInt16(x) => Lit::UInt16(x),
        Const::UInt32(x) => Lit::UInt32(x),
        Const::UInt64(x) => Lit::UInt64(x),
        Const::BigInt(x) => Lit::BigInt(x.to_string()),
        Const::String(text) => Lit::String(text),
        Const::Bool(value) => Lit::Bool(value),
    }
}
