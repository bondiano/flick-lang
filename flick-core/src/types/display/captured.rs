//! A qualified type as source writes it: `T^{s, t}`, `T^c`, or `T` when its
//! qualifier admits only storage that has no spelling.

use super::tokens::TypeSink;
use super::{Prec, Printer};
use crate::types::Elem;
use crate::types::ty::Type;

impl Printer<'_, '_> {
    /// `T^{s}`, `T^c`, `T^(c + d)`; a qualifier still being inferred tells
    /// nothing yet and is left out.
    pub(super) fn print_captured<S: TypeSink>(
        &self,
        ty: &Type,
        captures: &Type,
        prec: Prec,
        out: &mut S,
    ) {
        // storage only its owner may use has no spelling: a bare type admits it
        let owned;
        let captures = match captures {
            Type::Row(row) if row.entries.iter().any(|(l, _)| *l == Elem::Owner) => {
                let mut row = row.clone();
                row.entries.retain(|(l, _)| *l != Elem::Owner);
                if row.entries.is_empty() && row.tail.is_none() {
                    self.print(ty, prec, out);
                    return;
                }
                owned = Type::Row(row);
                &owned
            }
            other => other,
        };
        let norm = self.store.normalize(captures);
        if norm.entries.is_empty() && norm.tails.iter().all(|t| matches!(t, Type::Meta(_))) {
            self.print(ty, prec, out);
            return;
        }
        self.print(ty, Prec::Arg, out);
        out.push_char('^');
        match captures {
            Type::Row(row)
                if row.entries.is_empty()
                    && let Some(tail) = &row.tail =>
            {
                self.print(tail, Prec::Arg, out);
            }
            Type::Row(_) => {
                out.push_char('{');
                self.print_row_items(captures, out);
                out.push_char('}');
            }
            other => self.print(other, Prec::Arg, out),
        }
    }
}
