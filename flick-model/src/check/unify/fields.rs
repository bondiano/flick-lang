//! Exact record-row unification and refinement of shared omitted tails.

use std::collections::BTreeSet;

use super::{Check, Checker, error};
use crate::syntax::Name;
use crate::types::{Fields, Type, Var};

impl Checker<'_> {
    pub(super) fn unify_fields(&mut self, a: &Fields, b: &Fields) -> Check<()> {
        let (a, b) = (self.zonk_fields(a), self.zonk_fields(b));
        for (l, t) in &a.fields {
            if let Some(u) = b.fields.get(l) {
                self.unify(t, u)?;
            }
        }
        let only = |x: &Fields, y: &Fields| Fields {
            excluded: BTreeSet::new(),
            fields: x
                .fields
                .iter()
                .filter(|(l, _)| !y.fields.contains_key(*l))
                .map(|(l, t)| (l.clone(), t.clone()))
                .collect(),
            tail: None,
        };
        let (a_only, b_only) = (only(&a, &b), only(&b, &a));
        if self.refine_shared_field_tail(&a, &b, &a_only, &b_only)? {
            return Ok(());
        }
        for (missing, opposite) in [(&a_only, &b), (&b_only, &a)] {
            if let Some(label) = missing
                .fields
                .keys()
                .find(|label| opposite.excluded.contains(*label))
            {
                return error(
                    "Rec",
                    format!("field `{label}` is removed from the other record's tail"),
                );
            }
        }
        if a.tail.is_some() && b.tail.is_some() {
            let visible =
                |label: &&Name| !a.fields.contains_key(*label) && !b.fields.contains_key(*label);
            let a_removed: BTreeSet<_> = a.excluded.iter().filter(visible).collect();
            let b_removed: BTreeSet<_> = b.excluded.iter().filter(visible).collect();
            if a_removed != b_removed {
                return self.mismatch(&Type::Record(a), &Type::Record(b));
            }
        }
        let missing = |f: &Fields| f.fields.keys().next().cloned();
        match (&a.tail, &b.tail) {
            (Some(Var::Meta(m)), Some(Var::Meta(n))) if m == n => {
                match missing(&a_only).or(missing(&b_only)) {
                    None => Ok(()),
                    Some(l) => error("Rec", format!("field `{l}` is in one record only")),
                }
            }
            (Some(Var::Meta(m)), Some(Var::Meta(n))) => {
                let tail = Var::Meta(self.meta());
                self.bind_fields(
                    *m,
                    Fields {
                        excluded: b.excluded.clone(),
                        tail: Some(tail.clone()),
                        ..b_only
                    },
                )?;
                self.bind_fields(
                    *n,
                    Fields {
                        excluded: a.excluded.clone(),
                        tail: Some(tail),
                        ..a_only
                    },
                )
            }
            (Some(Var::Meta(m)), tail) if a_only.fields.is_empty() => self.bind_fields(
                *m,
                Fields {
                    excluded: b.excluded.clone(),
                    tail: tail.clone(),
                    ..b_only
                },
            ),
            (tail, Some(Var::Meta(n))) if b_only.fields.is_empty() => self.bind_fields(
                *n,
                Fields {
                    excluded: a.excluded.clone(),
                    tail: tail.clone(),
                    ..a_only
                },
            ),
            (x, y) if x == y => match missing(&a_only).or(missing(&b_only)) {
                None => Ok(()),
                Some(l) => error(
                    "Rec",
                    format!("field `{l}` is in one record only: records are exact"),
                ),
            },
            _ => self.mismatch(&Type::Record(a.clone()), &Type::Record(b.clone())),
        }
    }

    /// `fields + (r - gone) = r` admits the added fields and a fresh remainder.
    fn refine_shared_field_tail(
        &mut self,
        a: &Fields,
        b: &Fields,
        a_only: &Fields,
        b_only: &Fields,
    ) -> Check<bool> {
        let (Some(Var::Meta(m)), Some(Var::Meta(n))) = (&a.tail, &b.tail) else {
            return Ok(false);
        };
        if m != n {
            return Ok(false);
        }
        for (removed, plain, added, unmatched) in [(a, b, a_only, b_only), (b, a, b_only, a_only)] {
            if !removed.excluded.is_empty()
                && plain.excluded.is_empty()
                && unmatched.fields.is_empty()
                && added
                    .fields
                    .keys()
                    .all(|label| removed.excluded.contains(label))
            {
                let tail = Var::Meta(self.meta());
                self.bind_fields(
                    *m,
                    Fields {
                        fields: added.fields.clone(),
                        tail: Some(tail),
                        excluded: removed.excluded.clone(),
                    },
                )?;
                return Ok(true);
            }
        }
        Ok(false)
    }
}
