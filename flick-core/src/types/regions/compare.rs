//! Capture-qualified type equality and value subsumption.

use crate::types::Elided;
use crate::types::{Atom, Elem};
use std::mem;

use super::owner::BARE_FUNCTION;
use super::{Hold, Visible, capture_mismatch, owner_entry};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::types::Checker;
use crate::types::ty::{Norm, Row, Type, capture_label};
use crate::types::unify::{Mismatch, Unified};

impl Checker<'_> {
    /// Unifies types of which at least one has a capture qualifier: the
    /// qualifiers are equal, as in mutable storage.
    pub fn unify_captured(
        &mut self,
        (a, ca): (Type, Option<Type>),
        (b, cb): (Type, Option<Type>),
    ) -> Unified {
        let captured = |t: &Type, c: &Option<Type>| match c {
            Some(c) => Type::Captured {
                ty: Box::new(t.clone()),
                captures: Box::new(c.clone()),
                value: false,
                elided: Elided::default(),
            },
            None => t.clone(),
        };
        match (&a, &b) {
            (Type::Error, _) | (_, Type::Error) => Ok(()),
            (Type::Meta(meta), _) if ca.is_none() && meta.inference_type_root().is_some() => {
                self.bind_occurrence(meta, &captured(&b, &cb))
            }
            (_, Type::Meta(meta)) if cb.is_none() && meta.inference_type_root().is_some() => {
                self.bind_occurrence(meta, &captured(&a, &ca))
            }
            _ => {
                // the types first: what they solve decides what a qualifier holds
                self.unify(&a, &b)?;
                // A bare type adds no hidden region; its own fields and rows
                // are compared by the types themselves.
                match (ca, cb) {
                    (Some(left), Some(right)) => self.unify_qualifiers(&left, &right),
                    (Some(qualifier), None) | (None, Some(qualifier)) => {
                        self.unify_bare_qualifier(&a, &qualifier)
                    }
                    (None, None) => Ok(()),
                }
            }
        }
    }

    /// Unifies a qualifier with the one the bare type `ty` has: no region,
    /// while what its functions capture may be storage only its owner may
    /// use, of which a bare type says nothing. A qualifier not inferred yet
    /// becomes that one.
    fn unify_bare_qualifier(&mut self, ty: &Type, captures: &Type) -> Unified {
        // a variable stands for what it is instantiated with, and a type
        // known to reach no such storage holds none (stripping `Elem::Owner`
        // that `admit_owner` attached to a written qualifier on `ty`)
        if self.reach_definitely_holds(ty, false) {
            let mut row = self.store.normalize(&self.expanded(captures));
            row.entries.retain(|(label, _)| *label != Elem::Owner);
            return self.unify_qualifiers(&row.into_type(), &Type::empty_row());
        }
        let row = self.store.normalize(&self.expanded(captures));
        let mut rest = Norm {
            entries: row.entries,
            tails: Vec::new(),
        };
        // as a bare callable's value does, it admits the capture rows that
        // may stand for such storage
        let callable = self.is_callable(ty);
        rest.entries.retain(|(label, atom)| {
            *label != Elem::Owner && !(callable && self.is_capture_row_var(label, atom))
        });
        for tail in row.tails {
            if self.bounds_owner_hold(&tail) {
                if callable && !self.is_bare_closure(&tail) {
                    self.cx.regions.bare_closures.push(tail);
                }
                continue;
            }
            if matches!(&tail, Type::Meta(meta) if meta.inference_type_root().is_some()) {
                self.unify(&tail, &Type::Row(Row::closed(vec![owner_entry()])))?;
            } else {
                rest.tails.push(tail);
            }
        }
        self.unify_qualifiers(&rest.into_type(), &Type::empty_row())
    }

    /// Unifies two capture qualifiers; inside a subsumption, ones that differ
    /// only by the captures of a type not inferred yet are compared when it is.
    pub fn unify_qualifiers(&mut self, left: &Type, right: &Type) -> Unified {
        let (left, right) = (self.expanded(left), self.expanded(right));
        match self.unify(&left, &right) {
            Err(mismatch) if self.unknown_captures(&mismatch) => {
                let span = self.cx.regions.deferring.expect("checked");
                self.cx.regions.deferred.push((left, right, span));
                Ok(())
            }
            other => other,
        }
    }

    /// Whether qualifiers differ only by the captures of a type not inferred
    /// yet, inside a subsumption that can compare them once it is.
    fn unknown_captures(&self, mismatch: &Mismatch) -> bool {
        let Mismatch::Label { label, .. } = mismatch.reason() else {
            return false;
        };
        self.cx.regions.deferring.is_some() && self.uninferred(label)
    }

    /// Whether `label` is the captures `^?m` of a type not inferred yet.
    fn uninferred(&self, label: &Elem) -> bool {
        let meta = match label {
            Elem::Capture(Atom::Meta(meta)) if meta.inference_type_root().is_some() => Some(meta),
            _ => None,
        };
        meta.is_some_and(|meta| {
            !self.store.is_capture_row(meta.root())
                && matches!(self.store.resolve(&Type::Meta(meta.clone())), Type::Meta(_))
        })
    }

    /// A capture row whose entries are what they hold now: the entry of a
    /// type variable since solved to a type is that type's captures.
    pub fn expanded(&self, row: &Type) -> Type {
        let norm = self.store.normalize(row);
        let atom = |t: &Type| capture_label(&self.store.resolve(t)).is_some();
        if norm
            .entries
            .iter()
            .all(|(label, t)| !matches!(label, Elem::Capture(_)) || atom(t))
        {
            return row.clone();
        }
        let mut out = Norm::default();
        for (label, t) in norm.entries {
            if !matches!(label, Elem::Capture(_)) || atom(&t) {
                out.entries.push((label, t));
                continue;
            }
            match self.store.resolve(&t) {
                row @ (Type::Row(_) | Type::Union(..)) => {
                    self.capture_row_filtered(&row, &mut out, false, &mut Vec::new());
                }
                other => self.collect_captures(&other, &mut out),
            }
        }
        out.sort();
        out.entries.dedup_by(|a, b| a.0 == b.0);
        out.tails.extend(norm.tails);
        out.into_type()
    }

    /// A deferred qualifier at the end of a declaration: a type it never
    /// inferred holds nothing, as no value of it was made (`None`, `[]`).
    fn inferred(&self, row: &Type) -> Type {
        let mut norm = self.store.normalize(&self.expanded(row));
        norm.entries.retain(|(label, _)| !self.uninferred(label));
        norm.into_type()
    }

    /// Whether a region diagnostic already covers `span`.
    fn hold_reported(&self, span: Span) -> bool {
        self.diagnostics.iter().any(|d| {
            [codes::G001, codes::G002].contains(&d.code)
                && d.span
                    .is_some_and(|s| s.start <= span.start && span.end <= s.end)
        })
    }

    /// Compares the qualifiers deferred until their types were inferred, and
    /// reports the captures no hold named.
    pub fn compare_deferred(&mut self) {
        for (left, right, span) in mem::take(&mut self.cx.regions.deferred) {
            let (left, right) = (self.inferred(&left), self.inferred(&right));
            if let Err(mismatch) = self.unify(&left, &right)
                && !self.hold_reported(span)
            {
                self.mismatch(&mismatch, &left, &right, span);
            }
        }
        for (mismatch, actual, expected, span) in mem::take(&mut self.cx.regions.held) {
            if !self.hold_reported(span) {
                self.mismatch(&mismatch, &actual, &expected, span);
            }
        }
    }

    /// Subsumption where a qualifier is involved: a value fits a position
    /// whose qualifier covers what it holds; a bare position takes no
    /// capture its type does not show.
    pub fn subsume_captured(
        &mut self,
        (actual, (a, ca)): (&Type, (Type, Option<Type>)),
        (expected, (e, ce)): (&Type, (Type, Option<Type>)),
        span: Span,
    ) -> Unified {
        match (&a, &e) {
            (Type::Error, _) | (_, Type::Error) => return Ok(()),
            (_, Type::Meta(_)) if ce.is_none() => {
                return self
                    .bind_subsumed_meta(actual, expected, false)
                    .unwrap_or_else(|| self.unify(actual, expected));
            }
            (Type::Meta(_), _) if ca.is_none() => {
                return self.unify(actual, expected);
            }
            _ => {}
        }
        let (a, e) = (
            self.with_actual_live(actual, a),
            self.with_live(e, ce.as_ref()),
        );
        let callable = self.is_callable(&a);
        // what the type of a function or a task position shows is no more
        // than its reach, as the core compares arrows (`LeLive.arrow`): a
        // callback over `forall v. a^v` holds `v` where its type shows it
        let visible = if ce.is_some() && !callable {
            Visible::Now(Vec::new())
        } else {
            Visible::Late(e.clone())
        };
        // only what the source writes restricts: an elided row says nothing
        let qualified = ce.is_some()
            && !matches!(self.whnf(expected), Type::Captured { elided, .. } if elided.0);
        let bound = ce.unwrap_or_else(|| self.bare_bound(&e, actual));
        let written = !self.is_open_bound(&bound);
        let mark = self.cx.regions.holds.len();
        // a bare function type admits storage only its owner may use (E1):
        // its value fits a qualifier only if that one admits it too (or grows
        // an open `Send`-constrained capture row so `Send` can reject it).
        // Data shows such storage by its type, which no qualifier bounds.
        if ca.is_none() && callable && qualified {
            self.hold(Hold {
                held: vec![(None, self.zonk(actual))],
                visible: Visible::Owner,
                bound: bound.clone(),
                expected: Some(expected.clone()),
                written,
                what: BARE_FUNCTION,
                span,
            });
        }
        // a function or a task, pure ones too, fits only where the reach of
        // the position covers what it holds (`LeLive.arrow` keeps `reach`)
        self.hold(Hold {
            held: vec![(
                None,
                self.without_bare_function_rows(&e, &self.zonk(actual)),
            )],
            visible,
            bound,
            expected: Some(expected.clone()),
            written,
            what: "value",
            span,
        });
        let a = match ca {
            Some(_) => self.bounded_callable(a, &self.captures_of(actual).into_type()),
            None => a,
        };
        let fits = self.subsume(&a, &e, span);
        self.held_fits(fits, mark, actual, expected, span)
    }

    /// `actual` without the capture rows its functions hold where `expected`
    /// has a function type with no qualifier: unifying the two admits them
    /// there, as such a type admits what may stand for storage only its
    /// owner may use.
    pub(super) fn without_bare_function_rows(&self, expected: &Type, actual: &Type) -> Type {
        let expected = self.whnf(expected);
        match (&expected, actual) {
            (
                _,
                Type::Captured {
                    ty,
                    captures,
                    value,
                    elided,
                },
            ) => {
                let mut row = self.store.normalize(captures);
                if matches!(expected, Type::Fun { .. }) && matches!(**ty, Type::Fun { .. }) {
                    row.entries
                        .retain(|(label, atom)| !self.is_capture_row_var(label, atom));
                }
                Type::Captured {
                    ty: Box::new(self.without_bare_function_rows(&expected, ty)),
                    captures: Box::new(row.into_type()),
                    value: *value,
                    elided: *elided,
                }
            }
            (_, Type::Bounded { ty, captures }) => Type::Bounded {
                ty: Box::new(self.without_bare_function_rows(&expected, ty)),
                captures: captures.clone(),
            },
            (Type::Record(want), Type::Record(row)) => {
                let mut row = row.clone();
                for (label, field) in &mut row.entries {
                    if let Some((_, want)) = want.entries.iter().find(|(l, _)| l == label) {
                        *field = self.without_bare_function_rows(want, field);
                    }
                }
                Type::Record(row)
            }
            (Type::Tuple(want), Type::Tuple(items)) if want.len() == items.len() => Type::Tuple(
                (want.iter().zip(items))
                    .map(|(want, item)| self.without_bare_function_rows(want, item))
                    .collect(),
            ),
            (
                Type::App {
                    head: want,
                    arg: wanted,
                },
                Type::App { head, arg },
            ) => Type::App {
                head: Box::new(self.without_bare_function_rows(want, head)),
                arg: Box::new(self.without_bare_function_rows(wanted, arg)),
            },
            _ => actual.clone(),
        }
    }

    /// What a bare `expected` type admits of what `actual` holds. It says
    /// nothing of storage only its owner may use, so that storage fits
    /// wherever the type can hold it; a function's type then is not `Send`.
    /// A bare function type admits the capture rows that may stand for such
    /// storage too, while bare data adds no hidden row.
    pub(super) fn bare_bound(&self, expected: &Type, actual: &Type) -> Type {
        let callable = self.is_callable(expected);
        if !callable && !self.shows_owner(expected) {
            return Type::empty_row();
        }
        let mut held = self.captures_of(actual);
        held.entries.retain(|(label, _)| *label == Elem::Owner);
        held.tails.clear();
        held.into_type()
    }

    /// The outcome of subsuming a value its holds since `mark` are about.
    pub fn held_fits(
        &mut self,
        fits: Unified,
        mark: usize,
        actual: &Type,
        expected: &Type,
        span: Span,
    ) -> Unified {
        match fits {
            // what a value holds beyond its position is the hold's to name
            Err(mismatch) if capture_mismatch(&mismatch) => {
                let held = (mismatch, actual.clone(), expected.clone(), span);
                self.cx.regions.held.push(held);
                Ok(())
            }
            // a value whose type does not fit is reported once, by the type
            Err(mismatch) => {
                self.cx.regions.holds.truncate(mark);
                Err(mismatch)
            }
            Ok(()) => Ok(()),
        }
    }
}
