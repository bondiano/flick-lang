//! Arithmetic and comparison on indices: exact arithmetic and comparison
//! of numbers, the equality of data, and `&&` and `||` that read their
//! right side only when the left does not decide. A number past 128 bits is
//! a resource limit, a `Nat` below 0 and a zero divisor are outside the
//! domain; `/` and `%` are Euclidean, so a remainder is never negative.

use super::{Fuel, Stop, index, is_data, is_neutral};
use crate::types::Checker;
use crate::types::ty::{Index, Op, Term, Type};

impl Checker<'_> {
    pub(super) fn index_op(
        &self,
        op: Op,
        a: &Term,
        b: &Term,
        kind: &str,
        env: &[Type],
        fuel: &mut Fuel<'_>,
    ) -> Result<Type, Stop> {
        let a = self.index_eval(a, env, fuel)?;
        let a = self.index_forced(a, fuel)?;
        if matches!(op, Op::And | Op::Or) {
            // `No && b` and `Yes || b` leave `b` alone
            return match (op, truth(&a)) {
                (Op::And, Some(false)) | (Op::Or, Some(true)) => Ok(a),
                (_, Some(_)) => self.index_eval(b, env, fuel),
                (_, None) => Err(fuel.stuck(a)),
            };
        }
        let b = self.index_eval(b, env, fuel)?;
        let b = self.index_forced(b, fuel)?;
        let answer = |yes: bool| Type::con(kind, if yes { "Yes" } else { "No" });
        if matches!(op, Op::Eq | Op::Ne) {
            let a = self.normalize_index(&a, fuel)?;
            let b = self.normalize_index(&b, fuel)?;
            if !is_data(&a) || !is_data(&b) {
                let scrutinee = first_neutral(&a)
                    .or_else(|| first_neutral(&b))
                    .unwrap_or_else(|| if is_data(&a) { b } else { a });
                return Err(fuel.stuck(scrutinee));
            }
            let equal = index_eq_accounted(&a, &b, fuel)?;
            fuel.charge_nodes(1)?;
            return Ok(answer(equal == (op == Op::Eq)));
        }
        let Some(x) = number(&a) else {
            return Err(fuel.stuck(a));
        };
        let Some(y) = number(&b) else {
            return Err(fuel.stuck(b));
        };
        let shown = || format!("{x} {} {y}", symbol(op));
        let mut exact = |value: Option<i128>| -> Result<Type, Stop> {
            let value = value.ok_or_else(|| too_large(&shown()))?;
            let value = fuel.check_int_bits(value)?;
            fuel.charge_nodes(1)?;
            Ok(index(Index::Int(value)))
        };
        Ok(match op {
            Op::Add => exact(x.checked_add(y))?,
            Op::Sub if kind == NAT && y > x => {
                return Err(Stop::Domain(format!(
                    "`{}` is below 0, and a `Nat` subtraction stays a natural number",
                    shown()
                )));
            }
            Op::Sub => exact(x.checked_sub(y))?,
            Op::Mul => exact(x.checked_mul(y))?,
            Op::Div | Op::Rem if y == 0 => {
                return Err(Stop::Domain(format!("`{x}` is divided by zero")));
            }
            Op::Div => exact(x.checked_div_euclid(y))?,
            // only `MIN % -1` overflows the computation, and it is 0
            Op::Rem => exact(x.checked_rem_euclid(y).or(Some(0)))?,
            Op::Lt => {
                fuel.charge_nodes(1)?;
                answer(x < y)
            }
            Op::Le => {
                fuel.charge_nodes(1)?;
                answer(x <= y)
            }
            Op::Gt => {
                fuel.charge_nodes(1)?;
                answer(x > y)
            }
            _ => {
                fuel.charge_nodes(1)?;
                answer(x >= y)
            }
        })
    }
}

/// Structural equality on normalized index data, accounting for deep trees and
/// long symbols against the reduction step and cancellation budget.
fn index_eq_accounted(a: &Type, b: &Type, fuel: &mut Fuel<'_>) -> Result<bool, Stop> {
    fuel.step()?;
    match (a, b) {
        (Type::Symbol(x), Type::Symbol(y)) => {
            let chunks = x.len().min(y.len()) / 64;
            for _ in 0..chunks {
                fuel.step()?;
            }
            Ok(x == y)
        }
        (Type::Tuple(xs), Type::Tuple(ys)) => {
            if xs.len() != ys.len() {
                return Ok(false);
            }
            for (x, y) in xs.iter().zip(ys) {
                if !index_eq_accounted(x, y, fuel)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Type::App { head: h1, arg: a1 }, Type::App { head: h2, arg: a2 }) => {
            Ok(index_eq_accounted(h1, h2, fuel)? && index_eq_accounted(a1, a2, fuel)?)
        }
        (Type::Index(x), Type::Index(y)) => match (&**x, &**y) {
            (Index::List(xs), Index::List(ys)) => {
                if xs.len() != ys.len() {
                    return Ok(false);
                }
                for (xi, yi) in xs.iter().zip(ys) {
                    if !index_eq_accounted(xi, yi, fuel)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Index::Cons(h1, t1), Index::Cons(h2, t2)) => {
                Ok(index_eq_accounted(h1, h2, fuel)? && index_eq_accounted(t1, t2, fuel)?)
            }
            (Index::Succ(x), Index::Succ(y)) => index_eq_accounted(x, y, fuel),
            _ => Ok(x == y),
        },
        (Type::Record(r1), Type::Record(r2)) | (Type::Row(r1), Type::Row(r2)) => {
            if r1.entries.len() != r2.entries.len() || r1.tail.is_some() != r2.tail.is_some() {
                return Ok(false);
            }
            for ((l1, t1), (l2, t2)) in r1.entries.iter().zip(&r2.entries) {
                if l1 != l2 || !index_eq_accounted(t1, t2, fuel)? {
                    return Ok(false);
                }
            }
            match (&r1.tail, &r2.tail) {
                (Some(t1), Some(t2)) => index_eq_accounted(t1, t2, fuel),
                (None, None) => Ok(true),
                _ => Ok(false),
            }
        }
        _ => Ok(a == b),
    }
}

/// What the last field of an arithmetic `Term::Op` holds when its result
/// is a `Nat`, whose subtraction has a domain.
pub(in crate::types) const NAT: &str = "Nat";

/// The stop of a number past the 128 bits an index holds.
pub(super) fn too_large(computed: &str) -> Stop {
    Stop::Limit(format!(
        "`{computed}` leaves the range of a type-level number, from -2^127 to 2^127 - 1"
    ))
}

fn symbol(op: Op) -> &'static str {
    match op {
        Op::Add => "+",
        Op::Sub => "-",
        Op::Mul => "*",
        Op::Div => "/",
        _ => "%",
    }
}

pub(super) fn succ(n: Type, fuel: &mut Fuel<'_>) -> Result<Type, Stop> {
    Ok(match n {
        Type::Index(i) if matches!(*i, Index::Int(_)) => {
            let Index::Int(n) = *i else {
                unreachable!("a number")
            };
            let next = n
                .checked_add(1)
                .ok_or_else(|| too_large(&format!("Succ {n}")))?;
            let next = fuel.check_int_bits(next)?;
            fuel.charge_nodes(1)?;
            index(Index::Int(next))
        }
        other => {
            fuel.charge_nodes(1)?;
            index(Index::Succ(Box::new(other)))
        }
    })
}

/// `Yes` or `No`, by the name of the member.
pub(super) fn truth(value: &Type) -> Option<bool> {
    match value {
        Type::Con { name, .. } if name == "Yes" => Some(true),
        Type::Con { name, .. } if name == "No" => Some(false),
        _ => None,
    }
}

fn number(value: &Type) -> Option<i128> {
    match value {
        Type::Index(i) => match **i {
            Index::Int(n) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

fn first_neutral(value: &Type) -> Option<Type> {
    let mut found = None;
    value.contains(&mut |t| {
        if found.is_none() && is_neutral(t) {
            found = Some(t.clone());
            return true;
        }
        false
    });
    found
}
