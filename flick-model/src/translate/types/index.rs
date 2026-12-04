//! Type-level data and calls of flick-core in the model. A number, a
//! character or a symbol is a rigid constant of its own; a list is built by
//! the rigid `Cons` and `Nil`, and `Succ n` of an `n` that is not a number
//! yet is an application of the rigid `Succ`: flick-core folds `Cons` onto
//! a list into the list and `Succ` of a number into the number, so each
//! value has one form here too. A call of a `type let` with all its
//! arguments is `Type::Stuck`, which the checker reduces with the model's
//! body of it; one of a built-in operation on records stays `Stuck`, equal
//! only to itself. A closure, a thunk or a partial application has no form in
//! the model: it is a constant of [`GAP`], which the checker reports as a
//! translation gap wherever it compares one.

use flick_core::types as fc;

use super::Types;
use crate::syntax::Path;
use crate::types::Type;

/// The module of the constructors and constants of index data.
pub const INDEX: &str = "$index";
/// The module of a type-level value the model has no form for.
pub const GAP: &str = "$gap";

/// The index `n`.
pub fn number(n: i128) -> Type {
    Type::con(INDEX, &n.to_string())
}

/// The number an index constant stands for.
pub fn number_of(t: &Type) -> Option<i128> {
    match t {
        Type::Con(p) if &*p.module == INDEX => p.name.parse().ok(),
        _ => None,
    }
}

fn gap(what: &str) -> Type {
    Type::con(GAP, what)
}

impl Types<'_> {
    pub(super) fn index(&self, i: &fc::Index) -> Type {
        let rigid = |name| Type::con(INDEX, name);
        let cons = |head, tail| Type::app(Type::app(rigid("Cons"), head), tail);
        match i {
            fc::Index::Int(n) => number(*n),
            fc::Index::Char(c) => Self::char(*c),
            fc::Index::List(items) => {
                (items.iter().rev()).fold(rigid("Nil"), |tail, head| cons(self.ty(head), tail))
            }
            fc::Index::Cons(head, tail) => cons(self.ty(head), self.ty(tail)),
            fc::Index::Succ(n) => Type::app(rigid("Succ"), self.ty(n)),
            fc::Index::Apply {
                fun: fc::Fun::Let { module, name },
                args,
            } => {
                let path = Path::new(module, name);
                match self.lets.and_then(|lets| lets.get(&path)) {
                    Some(&arity) if args.len() >= arity => {
                        Type::Stuck(path, args.iter().map(|a| self.ty(a)).collect())
                    }
                    Some(_) => gap(&format!("the partial application of `{name}`")),
                    None => gap(&format!("a call of `{name}`, whose parameters are unknown")),
                }
            }
            // an operation of the core library on records that waits is
            // equal only to itself, as it is in flick-core
            fc::Index::Apply {
                fun: fc::Fun::Builtin(fc::Builtin::Row(op)),
                args,
            } if Some(args.len()) == fc::lang::primitive_arity(*op) => {
                let item = fc::lang::item(*op);
                let path = Path::new(&item.module, &item.name);
                Type::Stuck(path, args.iter().map(|a| self.ty(a)).collect())
            }
            fc::Index::Apply { fun, .. } => gap(match fun {
                fc::Fun::Closure { .. } => "a type-level `fun`",
                fc::Fun::Thunk { .. } => "a type-level expression not computed yet",
                fc::Fun::Builtin(_) => "a built-in type-level function before all its arguments",
                fc::Fun::Let { .. } => unreachable!("a call of a `type let` is kept"),
            }),
        }
    }

    /// A type-level symbol, a constant like a number.
    pub(crate) fn symbol(s: &str) -> Type {
        Type::con(INDEX, &format!("{s:?}"))
    }

    /// A type-level character, a constant like a number.
    pub(crate) fn char(c: char) -> Type {
        Type::con(INDEX, &format!("{c:?}"))
    }
}
