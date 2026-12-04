//! Arithmetic and comparison on indices: a sum or a comparison of
//! numbers, the equality of data, and `&&` and `||` that read their right
//! side only when the left does not decide.

use super::{Fuel, Stop, index, is_data};
use crate::types::Checker;
use crate::types::ty::{Index, Op, Term, Type};

impl Checker<'_> {
    pub(super) fn index_op(
        &self,
        op: Op,
        a: &Term,
        b: &Term,
        truth_module: &str,
        env: &[Type],
        fuel: &mut Fuel,
    ) -> Result<Type, Stop> {
        let a = self.index_eval(a, env, fuel)?;
        let a = self.index_forced(a, fuel)?;
        if matches!(op, Op::And | Op::Or) {
            // `No && b` and `Yes || b` leave `b` alone
            return match (op, truth(&a)) {
                (Op::And, Some(false)) | (Op::Or, Some(true)) => Ok(a),
                (_, Some(_)) => self.index_eval(b, env, fuel),
                (_, None) => Err(Stop::Stuck),
            };
        }
        let b = self.index_eval(b, env, fuel)?;
        let b = self.index_forced(b, fuel)?;
        let answer = |yes: bool| Type::con(truth_module, if yes { "Yes" } else { "No" });
        if matches!(op, Op::Eq | Op::Ne) {
            let a = self.normalize_index(&a, fuel)?;
            let b = self.normalize_index(&b, fuel)?;
            if !is_data(&a) || !is_data(&b) {
                return Err(Stop::Stuck);
            }
            return Ok(answer((a == b) == (op == Op::Eq)));
        }
        let (Some(x), Some(y)) = (number(&a), number(&b)) else {
            return Err(Stop::Stuck);
        };
        let overflow = || {
            Stop::Domain(format!(
                "`{x} {op:?} {y}` leaves the range of a 64-bit index"
            ))
        };
        Ok(match op {
            Op::Add => index(Index::Int(x.checked_add(y).ok_or_else(overflow)?)),
            Op::Sub => index(Index::Int(x.checked_sub(y).ok_or_else(overflow)?)),
            Op::Mul => index(Index::Int(x.checked_mul(y).ok_or_else(overflow)?)),
            Op::Div | Op::Rem if y == 0 => {
                return Err(Stop::Domain(format!("`{x}` is divided by zero")));
            }
            Op::Div => index(Index::Int(x.div_euclid(y))),
            Op::Rem => index(Index::Int(x.rem_euclid(y))),
            Op::Lt => answer(x < y),
            Op::Le => answer(x <= y),
            Op::Gt => answer(x > y),
            _ => answer(x >= y),
        })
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

fn number(value: &Type) -> Option<i64> {
    match value {
        Type::Index(i) => match **i {
            Index::Int(n) => Some(n),
            _ => None,
        },
        _ => None,
    }
}
