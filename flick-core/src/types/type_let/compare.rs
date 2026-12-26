//! Indices in unification. Index data is built by constructors, which are
//! injective: two lists unify element by element, and `3` unifies with
//! `Succ n` by `n = 2`. A call that waits for an unknown equals only a call
//! written the same.
// shortcut: a waiting call never unifies with another form; #1359 adds the
// conversion that waits for the unknown instead of failing

use crate::types::Checker;
use crate::types::ty::{Index, Type};
use crate::types::type_let::is_call;
use crate::types::unify::{Mismatch, Unified};

impl Checker<'_> {
    pub(in crate::types) fn unify_indices(
        &mut self,
        left: &Index,
        right: &Index,
        whole: (&Type, &Type),
    ) -> Unified {
        let list = |items: &[Type]| Type::Index(Box::new(Index::List(items.to_vec())));
        match (left, right) {
            _ if left == right => Ok(()),
            (Index::List(lefts), Index::List(rights)) if lefts.len() == rights.len() => lefts
                .iter()
                .zip(rights)
                .try_for_each(|(l, r)| self.unify(l, r)),
            (Index::Cons(head, tail), Index::Cons(other_head, other_tail)) => {
                self.unify(head, other_head)?;
                self.unify_rest(tail, other_tail)
            }
            (Index::Cons(head, tail), Index::List(items))
            | (Index::List(items), Index::Cons(head, tail))
                if !items.is_empty() =>
            {
                self.unify(head, &items[0])?;
                let (mut rest, mut taken) = (&**tail, 1);
                while let Type::Index(next) = rest
                    && let (Index::Cons(head, tail), Some(item)) = (&**next, items.get(taken))
                {
                    self.unify(head, item)?;
                    (rest, taken) = (tail, taken + 1);
                }
                self.unify(rest, &list(&items[taken..]))
            }
            (Index::Succ(inner), Index::Succ(other)) => self.unify_rest(inner, other),
            (Index::Succ(inner), Index::Int(n)) | (Index::Int(n), Index::Succ(inner)) if *n > 0 => {
                self.unify_rest(inner, &Type::Index(Box::new(Index::Int(n - 1))))
            }
            _ => Err(Mismatch::Types(whole.0.clone(), whole.1.clone())),
        }
    }

    /// Unifies what follows the first constructors of two normal forms. Only
    /// its end can reduce again: to do so at each constructor would take
    /// quadratic time.
    fn unify_rest(&mut self, left: &Type, right: &Type) -> Unified {
        match (left, right) {
            (Type::Index(l), Type::Index(r)) if !is_call(left) && !is_call(right) => {
                self.unify_indices(l, r, (left, right))
            }
            _ => self.unify(left, right),
        }
    }
}
