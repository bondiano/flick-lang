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
            return Ok(answer((a == b) == (op == Op::Eq)));
        }
        let Some(x) = number(&a) else {
            return Err(fuel.stuck(a));
        };
        let Some(y) = number(&b) else {
            return Err(fuel.stuck(b));
        };
        let shown = || format!("{x} {} {y}", symbol(op));
        let exact = |n: Option<i128>| {
            n.map(|n| index(Index::Int(n)))
                .ok_or_else(|| too_large(&shown()))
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
            Op::Lt => answer(x < y),
            Op::Le => answer(x <= y),
            Op::Gt => answer(x > y),
            _ => answer(x >= y),
        })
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
