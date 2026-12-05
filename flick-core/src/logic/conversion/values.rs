//! The values of the kernel's reduction: what a term gives at hand, the
//! thunk of one it computes later, the data constructors and how a pattern
//! takes a value apart. They mirror, apart from it, the checker's evaluator.

use std::sync::Arc;

use super::reduce::Stop;
use crate::types::{Builtin, Ctor, Fun, Index, Lit, Term, Type};

pub(super) fn index(index: Index) -> Type {
    Type::Index(Box::new(index))
}

pub(super) fn applied(fun: Fun) -> Type {
    index(Index::Apply {
        fun,
        args: Vec::new(),
    })
}

pub(super) fn at_hand(term: &Term, env: &[Type]) -> Option<Type> {
    let local = |i: &u32| {
        let at = env.len().checked_sub(1 + *i as usize);
        at.map_or(Type::Error, |k| env[k].clone())
    };
    Some(match term {
        Term::Var(i) => local(i),
        Term::Let { module, name } => applied(Fun::Let {
            module: module.clone(),
            name: name.clone(),
        }),
        Term::Builtin(builtin) => applied(Fun::Builtin(*builtin)),
        Term::Ty(ty, names) if names.is_empty() => ty.clone(),
        Term::Ty(ty, names) => {
            let subst: Vec<(String, Type)> =
                names.iter().map(|(n, i)| (n.clone(), local(i))).collect();
            ty.substitute(&subst)
        }
        Term::Lit(Lit::Int(n)) => index(Index::Int(*n)),
        Term::Lit(Lit::Char(c)) => index(Index::Char(*c)),
        Term::Lit(Lit::Symbol(s)) => Type::Symbol(s.clone()),
        Term::Lam(lam) => applied(Fun::Closure {
            lam: lam.clone(),
            env: env.into(),
        }),
        _ => return None,
    })
}

pub(super) fn suspend(term: &Term, env: &[Type]) -> Type {
    at_hand(term, env).unwrap_or_else(|| {
        applied(Fun::Thunk {
            term: Arc::new(term.clone()),
            env: env.into(),
        })
    })
}

pub(super) fn succ(n: Type) -> Result<Type, Stop> {
    Ok(match n {
        Type::Index(i) => match *i {
            Index::Int(n) => {
                index(Index::Int(n.checked_add(1).ok_or_else(|| {
                    Stop::Limit(format!("`Succ {n}` leaves 128 bits"))
                })?))
            }
            other => index(Index::Succ(Box::new(Type::Index(Box::new(other))))),
        },
        other => index(Index::Succ(Box::new(other))),
    })
}

pub(super) fn cons(head: Type, tail: Type) -> Type {
    match tail {
        Type::Index(i) => match *i {
            Index::List(mut items) => {
                items.insert(0, head);
                index(Index::List(items))
            }
            other => index(Index::Cons(
                Box::new(head),
                Box::new(Type::Index(Box::new(other))),
            )),
        },
        other => index(Index::Cons(Box::new(head), Box::new(other))),
    }
}

/// The fields of `value` if `ctor` built it, or none when it did not or
/// cannot be told yet.
pub(super) fn take_apart(ctor: &Ctor, arity: usize, value: &Type) -> Option<Vec<Type>> {
    if is_neutral(value) {
        return None;
    }
    match (ctor, value) {
        (Ctor::Zero, Type::Index(i)) => matches!(**i, Index::Int(0)).then(Vec::new),
        (Ctor::Succ, Type::Index(i)) => match &**i {
            Index::Int(n) if *n > 0 => Some(vec![index(Index::Int(n - 1))]),
            Index::Succ(inner) => Some(vec![(**inner).clone()]),
            _ => None,
        },
        (Ctor::Nil, Type::Index(i)) => {
            matches!(&**i, Index::List(items) if items.is_empty()).then(Vec::new)
        }
        (Ctor::Cons, Type::Index(i)) => match &**i {
            Index::List(items) if !items.is_empty() => Some(vec![
                items[0].clone(),
                index(Index::List(items[1..].to_vec())),
            ]),
            Index::Cons(h, t) => Some(vec![(**h).clone(), (**t).clone()]),
            _ => None,
        },
        (Ctor::Tuple(_), Type::Tuple(items)) if items.len() == arity => Some(items.clone()),
        (Ctor::Lit(lit), _) => match (lit, value) {
            (Lit::Symbol(s), Type::Symbol(v)) if s == v => Some(Vec::new()),
            (Lit::Int(n), Type::Index(i)) if **i == Index::Int(*n) => Some(Vec::new()),
            (Lit::Char(c), Type::Index(i)) if **i == Index::Char(*c) => Some(Vec::new()),
            _ => None,
        },
        (Ctor::Member { module, name } | Ctor::Type { module, name }, _) => match value.spine() {
            (Type::Con { module: m, name: n }, args)
                if m == module && n == name && args.len() == arity =>
            {
                Some(args.into_iter().cloned().collect())
            }
            _ => None,
        },
        _ => None,
    }
}

/// A value that waits for what is not known.
pub(super) fn is_neutral(value: &Type) -> bool {
    match value {
        Type::Var(_) | Type::Meta(_) | Type::Skolem(_) | Type::Error => true,
        Type::Index(i) => matches!(
            &**i,
            Index::Apply {
                fun: Fun::Let { .. } | Fun::Thunk { .. } | Fun::Builtin(Builtin::Row(_)),
                ..
            }
        ),
        Type::App { head, .. } => is_neutral(head),
        _ => false,
    }
}

pub(super) fn is_data(value: &Type) -> bool {
    !value.contains(&mut |t| {
        is_neutral(t) || matches!(t, Type::Index(i) if matches!(**i, Index::Apply { .. }))
    })
}

pub(super) fn truth(value: &Type) -> Option<bool> {
    match value {
        Type::Con { name, .. } if name == "Yes" => Some(true),
        Type::Con { name, .. } if name == "No" => Some(false),
        _ => None,
    }
}

pub(super) fn number(value: &Type) -> Option<i128> {
    match value {
        Type::Index(i) => match **i {
            Index::Int(n) => Some(n),
            _ => None,
        },
        _ => None,
    }
}
