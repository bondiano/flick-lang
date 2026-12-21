//! The head of a class constraint: what decides which instance applies.

use std::borrow::Cow;

use crate::types::Checker;
use crate::types::elem::Elem;
use crate::types::ty::Type;

impl Checker<'_> {
    pub(super) fn borrowed_class_head<'a>(&'a self, t: &'a Type) -> Cow<'a, Type> {
        let head = self.borrowed_head(t);
        if matches!(&*head, Type::Bounded { .. } | Type::Captured { .. }) {
            Cow::Owned(self.class_head(&head))
        } else {
            head
        }
    }

    /// Head reduction for class constraints: expands aliases and erases
    /// whole-value `Type::Bounded` bounds (and empty or hold-nothing
    /// qualifiers), while preserving non-empty hidden capture qualifiers
    /// (`Type::Captured`) so contravariant instances and givens cannot drop
    /// captures (`SafeUse`).
    pub(super) fn class_head(&self, t: &Type) -> Type {
        let mut cur = self.bound_head(t);
        for _ in 0..64 {
            match cur {
                Type::Bounded { ty, .. } => cur = self.bound_head(&ty),
                Type::Captured {
                    ty,
                    captures,
                    value,
                    elided,
                } => {
                    let keeps = (!value && (self.is_callable(&ty) || self.stores_hidden(&ty)))
                        || self.has_computed_head(&ty);
                    let norm = self.store.normalize(&self.expanded(&captures));
                    // storage only its owner may use is what a bare head admits too
                    let holds_nothing = norm.tails.is_empty()
                        && (norm.entries.iter()).all(|(label, _)| *label == Elem::Owner);
                    if holds_nothing || !keeps {
                        cur = self.bound_head(&ty);
                    } else {
                        return Type::Captured {
                            ty,
                            captures: Box::new(norm.into_type()),
                            value,
                            elided,
                        };
                    }
                }
                other => return other,
            }
        }
        cur
    }
}
