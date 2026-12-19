use crate::types::ty::{Norm, Row, Type, capture_label};
use crate::types::{Atom, Checker, Elem};

impl Checker<'_> {
    /// Resolve capture atoms whose inferred payload became structural before
    /// publishing a scheme. Other row terms retain their quantifier/exclusion shape.
    pub(super) fn exported_capture_bound(&self, captures: &Type) -> Type {
        match captures {
            Type::Row(row) => {
                let mut entries = Vec::new();
                let mut tail = row
                    .tail
                    .as_deref()
                    .map(|tail| self.exported_capture_bound(tail));
                for (label, payload) in &row.entries {
                    if matches!(label, Elem::Capture(Atom::Meta(_)))
                        && capture_label(payload).is_none()
                        && !matches!(payload, Type::Error)
                    {
                        let singleton =
                            Type::Row(Row::closed(vec![(label.clone(), payload.clone())]));
                        let mut resolved = Norm::default();
                        self.capture_row(&singleton, &mut resolved);
                        entries.extend(resolved.entries);
                        for extra in resolved.tails {
                            tail = Some(match tail {
                                Some(previous) => Type::Union(Box::new(previous), Box::new(extra)),
                                None => extra,
                            });
                        }
                    } else {
                        entries.push((label.clone(), payload.clone()));
                    }
                }
                Row::sort_entries(&mut entries);
                entries.dedup();
                Type::Row(Row {
                    entries,
                    tail: tail.map(Box::new),
                    optional: None,
                    written: row.written.clone(),
                })
            }
            Type::Union(left, right) => Type::Union(
                Box::new(self.exported_capture_bound(left)),
                Box::new(self.exported_capture_bound(right)),
            ),
            Type::Without { row, gone } => Type::Without {
                row: Box::new(self.exported_capture_bound(row)),
                gone: gone.clone(),
            },
            other => other.clone(),
        }
    }
}
