//! Three-valued ordered pattern matching (`Matched`), neutral detection, and
//! closed-data classification for higher-order type-level reduction.

use flick_core::types::{self as fc, lang::Lang};

use super::reduce::Reducer;
use super::{Fun, Pat, Stop, prims};
use crate::translate::types::index::{GAP, INDEX};
use crate::types::Type;

/// Three-valued pattern match outcome.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Matched {
    Yes,
    /// Provably distinct head constructor, literal, or tuple arity.
    Apart,
    /// Waiting on a variable, meta, or neutral call.
    Unknown,
}

impl Reducer<'_> {
    pub(crate) fn matches(
        &self,
        pat: &Pat,
        value: &Type,
        env: &mut Vec<Type>,
    ) -> Result<Matched, Stop> {
        let (ctor, fields) = match pat {
            Pat::Any => return Ok(Matched::Yes),
            Pat::Var => {
                env.push(value.clone());
                return Ok(Matched::Yes);
            }
            Pat::Or(alternatives) => {
                let mut unknown = false;
                for alt in alternatives {
                    match self.matches(alt, value, env)? {
                        Matched::Yes => return Ok(Matched::Yes),
                        Matched::Unknown => unknown = true,
                        Matched::Apart => {}
                    }
                }
                return Ok(if unknown {
                    Matched::Unknown
                } else {
                    Matched::Apart
                });
            }
            Pat::Con(ctor, fields) => (ctor, fields),
            Pat::Zero | Pat::Succ(_) | Pat::Lit(_) | Pat::Tuple(_) => {
                return self.matches_data(pat, value, env);
            }
            Pat::Eff(fields) => return self.matches_eff(fields, value, env),
        };
        let mut head = self.force(value)?;
        let mut args = Vec::new();
        while let Type::App(h, a) = head {
            args.push((*a).clone());
            head = (self.resolve)(&h);
        }
        if is_neutral(&head) {
            return Ok(Matched::Unknown);
        }
        match head {
            Type::Con(p) if p == *ctor && args.len() == fields.len() => {}
            _ => return Ok(Matched::Apart),
        }
        let mut result = Matched::Yes;
        for (field, arg) in fields.iter().zip(args.iter().rev()) {
            match self.matches(field, arg, env)? {
                Matched::Apart => return Ok(Matched::Apart),
                Matched::Unknown => result = Matched::Unknown,
                Matched::Yes => {}
            }
        }
        Ok(result)
    }

    fn matches_eff(
        &self,
        fields: &[Pat],
        value: &Type,
        env: &mut Vec<Type>,
    ) -> Result<Matched, Stop> {
        let forced = self.force(value)?;
        if is_neutral(&forced) {
            return Ok(Matched::Unknown);
        }
        let Type::Eff(r, e, a) = forced else {
            return Ok(Matched::Apart);
        };
        let parts = [Type::Errors(r), Type::Errors(e), (*a).clone()];
        let mut result = Matched::Yes;
        for (field, part) in fields.iter().zip(&parts) {
            match self.matches(field, part, env)? {
                Matched::Apart => return Ok(Matched::Apart),
                Matched::Unknown => result = Matched::Unknown,
                Matched::Yes => {}
            }
        }
        Ok(result)
    }

    fn matches_data(&self, pat: &Pat, value: &Type, env: &mut Vec<Type>) -> Result<Matched, Stop> {
        let value = self.force(value)?;
        if is_neutral(&value) {
            return Ok(Matched::Unknown);
        }
        let succ = match &value {
            Type::App(h, n) if **h == Type::con(INDEX, "Succ") => Some((**n).clone()),
            _ => None,
        };
        let number = prims::number(&value);
        Ok(match (pat, &value) {
            (Pat::Zero, _) if number == Some(0.into()) => Matched::Yes,
            (Pat::Zero, _) if succ.is_some() => Matched::Apart,
            (Pat::Succ(inner), _) => match (number, succ) {
                (Some(n), _) if n > 0.into() => {
                    return self.matches(inner, &prims::constant(&(n - 1)), env);
                }
                (_, Some(n)) => return self.matches(inner, &n, env),
                _ => Matched::Apart,
            },
            (Pat::Lit(_), _) if succ.is_some() => Matched::Unknown,
            (Pat::Lit(lit), _) if *lit == value => Matched::Yes,
            (Pat::Tuple(fields), Type::Tuple(items)) if fields.len() == items.len() => {
                let mut result = Matched::Yes;
                for (field, item) in fields.iter().zip(items.iter()) {
                    match self.matches(field, item, env)? {
                        Matched::Apart => return Ok(Matched::Apart),
                        Matched::Unknown => result = Matched::Unknown,
                        Matched::Yes => {}
                    }
                }
                result
            }
            _ => Matched::Apart,
        })
    }
}

pub(super) fn needs_force(pat: &Pat) -> bool {
    match pat {
        Pat::Any | Pat::Var => false,
        Pat::Or(alts) => alts.iter().any(needs_force),
        _ => true,
    }
}

/// Whether `t` waits on an unknown variable, meta, or neutral call.
pub(crate) fn is_neutral(t: &Type) -> bool {
    match t {
        Type::Var(_) => true,
        Type::Con(p) => &*p.module == GAP || fc::lang::is(Lang::Field, &p.module, &p.name),
        Type::Stuck(fun, args) => match fun {
            Fun::Closure(..) | Fun::Builtin(fc::Builtin::Succ) => !args.is_empty(),
            Fun::Builtin(fc::Builtin::Cons) => args.len() >= 2,
            Fun::Builtin(fc::Builtin::Row(op)) => {
                fc::lang::primitive_arity(*op).is_none_or(|arity| args.len() >= arity)
            }
            Fun::Named(_) | Fun::Thunk(..) => true,
        },
        Type::App(h, _) => is_neutral(h),
        Type::Captured(inner, _) | Type::Bounded(inner, _) => is_neutral(inner),
        _ => false,
    }
}

/// Whether `t` is closed first-order data with no waiting calls or functions,
/// so structural equality decides `==` and `!=`.
pub(crate) fn is_data(t: &Type) -> bool {
    match t {
        Type::Con(p) => &*p.module != GAP && !fc::lang::is(Lang::Field, &p.module, &p.name),
        Type::App(h, a) => is_data(h) && is_data(a),
        Type::Tuple(items) => items.iter().all(is_data),
        Type::Record(f) => f.tail.is_none() && f.fields.values().all(is_data),
        _ => false,
    }
}
