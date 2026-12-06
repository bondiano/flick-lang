//! Type-level data and higher-order calls of `flick-core` in the model.
//!
//! Numbers, characters, and symbols become rigid constants in `$index`; lists
//! become spines of rigid `Cons` and `Nil`; and `Succ n` on an unknown `n`
//! becomes an application of rigid `Succ`. Applications of `type let`s,
//! built-in constructors and row/symbol primitives (at any arity), closures,
//! and suspended thunks translate into `Type::Stuck(type_let::Fun, args)`.

use std::rc::Rc;

use flick_core::types as fc;

use super::Types;
use crate::syntax::Path;
use crate::type_let::{self, Fun};
use crate::types::Type;

/// Module of rigid index-data constructors and literal constants.
pub const INDEX: &str = "$index";
/// Module of a type-level construct with no valid model form.
pub const GAP: &str = "$gap";

/// The index constant `n`.
pub fn number(n: i128) -> Type {
    Type::con(INDEX, &n.to_string())
}

/// The integer an index constant stands for.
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
            fc::Index::Apply { fun, args } => {
                let args: Rc<[Type]> = args.iter().map(|a| self.ty(a)).collect();
                let callee = match fun {
                    fc::Fun::Let { module, name } => Fun::Named(Path::new(module, name)),
                    fc::Fun::Builtin(b) => Fun::Builtin(*b),
                    fc::Fun::Closure { lam, env } => {
                        let Some(lam) = type_let::lam(self, &lam.pat, &lam.body) else {
                            return gap("a malformed type-level `fun`");
                        };
                        let env = env.iter().map(|t| self.ty(t)).collect();
                        Fun::Closure(Rc::new(lam), env)
                    }
                    fc::Fun::Thunk { term, env } => {
                        let Some(expr) = type_let::expr(self, term) else {
                            return gap("a malformed type-level thunk");
                        };
                        let env = env.iter().map(|t| self.ty(t)).collect();
                        Fun::Thunk(Rc::new(expr), env)
                    }
                };
                Type::Stuck(callee, args)
            }
        }
    }

    /// A type-level symbol, stored as a rigid constant like a number.
    pub(crate) fn symbol(s: &str) -> Type {
        Type::con(INDEX, &format!("{s:?}"))
    }

    /// A type-level character, stored as a rigid constant like a number.
    pub(crate) fn char(c: char) -> Type {
        Type::con(INDEX, &format!("{c:?}"))
    }
}
