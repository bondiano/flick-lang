//! Pattern matching on type-level indices and constructors.

use crate::types::Checker;
use crate::types::ty::{Ctor, Index, Lit, Pat, Type};

use super::{Fuel, Stop, index, is_neutral};

/// Whether a pattern matches a value.
pub(super) enum Matched {
    Yes,
    /// The value can never match it.
    Apart,
    /// The value is not known enough to tell.
    Unknown,
}

enum Taken {
    Parts(Vec<Type>),
    Apart,
    Unknown,
}

impl Checker<'_> {
    /// Binds the names of an irrefutable pattern, or waits when the value
    /// is not known enough to take apart.
    pub(super) fn index_bind(
        &self,
        pat: &Pat,
        value: Type,
        env: &mut Vec<Type>,
        fuel: &mut Fuel<'_>,
    ) -> Result<(), Stop> {
        match self.index_matches(pat, value, env, fuel)? {
            Matched::Yes => Ok(()),
            Matched::Apart => Err(Stop::Domain(
                "a pattern that matches every index did not match".to_owned(),
            )),
            Matched::Unknown => Err(Stop::Stuck),
        }
    }

    /// Whether `pat` matches `value`, binding its names in `env`.
    pub(super) fn index_matches(
        &self,
        pat: &Pat,
        value: Type,
        env: &mut Vec<Type>,
        fuel: &mut Fuel<'_>,
    ) -> Result<Matched, Stop> {
        let (ctor, fields) = match pat {
            Pat::Any => return Ok(Matched::Yes),
            Pat::Var => {
                env.push(value);
                return Ok(Matched::Yes);
            }
            Pat::Or(alternatives) => {
                let mut unknown = false;
                for alt in alternatives {
                    match self.index_matches(alt, value.clone(), env, fuel)? {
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
        };
        let mut value = self.index_forced(value, fuel)?;
        if matches!(ctor, Ctor::Type { .. }) {
            value = self.whnf(&value);
        }
        let parts = match take_apart(ctor, fields.len(), &value) {
            Taken::Parts(parts) => parts,
            Taken::Apart => return Ok(Matched::Apart),
            Taken::Unknown => {
                let _ = fuel.stuck(value);
                return Ok(Matched::Unknown);
            }
        };
        let mut result = Matched::Yes;
        for (field, part) in fields.iter().zip(parts) {
            match self.index_matches(field, part, env, fuel)? {
                Matched::Apart => return Ok(Matched::Apart),
                Matched::Unknown => result = Matched::Unknown,
                Matched::Yes => {}
            }
        }
        Ok(result)
    }
}

/// The fields of `value` if `ctor` built it.
fn take_apart(ctor: &Ctor, arity: usize, value: &Type) -> Taken {
    if is_neutral(value) {
        return Taken::Unknown;
    }
    let parts = |v: Vec<Type>| Taken::Parts(v);
    match (ctor, value) {
        (Ctor::Zero, Type::Index(i)) => match &**i {
            Index::Int(0) => parts(Vec::new()),
            _ => Taken::Apart,
        },
        (Ctor::Succ, Type::Index(i)) => match &**i {
            Index::Int(n) if *n > 0 => parts(vec![index(Index::Int(n - 1))]),
            Index::Succ(inner) => parts(vec![(**inner).clone()]),
            _ => Taken::Apart,
        },
        (Ctor::Nil, Type::Index(i)) => match &**i {
            Index::List(items) if items.is_empty() => parts(Vec::new()),
            _ => Taken::Apart,
        },
        (Ctor::Cons, Type::Index(i)) => match &**i {
            Index::List(items) if !items.is_empty() => parts(vec![
                items[0].clone(),
                index(Index::List(items[1..].to_vec())),
            ]),
            Index::Cons(head, tail) => parts(vec![(**head).clone(), (**tail).clone()]),
            _ => Taken::Apart,
        },
        (Ctor::Tuple(_), Type::Tuple(items)) if items.len() == arity => parts(items.clone()),
        (Ctor::Lit(lit), _) => match (lit, value) {
            (Lit::Symbol(s), Type::Symbol(v)) if s == v => parts(Vec::new()),
            (Lit::Int(n), Type::Index(i)) if **i == Index::Int(*n) => parts(Vec::new()),
            (Lit::Char(c), Type::Index(i)) if **i == Index::Char(*c) => parts(Vec::new()),
            _ => Taken::Apart,
        },
        (Ctor::Member { module, name } | Ctor::Type { module, name }, _) => {
            let (head, args) = value.spine();
            match head {
                Type::Con { module: m, name: n }
                    if m == module && n == name && args.len() == arity =>
                {
                    parts(args.into_iter().cloned().collect())
                }
                _ => Taken::Apart,
            }
        }
        _ => Taken::Apart,
    }
}
