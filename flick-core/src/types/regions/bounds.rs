//! Subsumption of whole-value `Type::Bounded` capture bounds.

use super::{Hold, Visible};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::types::Checker;
use crate::types::elem::Elem;
use crate::types::gadt::row_facts::RowKind;
use crate::types::kinds::Kind;
use crate::types::ty::{Norm, Type};
use crate::types::unify::{Mismatch, Unified};

impl Checker<'_> {
    /// A bound refines a complete generic type; unlike a nominal qualifier,
    /// it cannot replace that type's own hidden captures on instantiation.
    pub fn subsume_bound(&mut self, actual: &Type, expected: &Type, span: Span) -> Option<Unified> {
        let mark = self.cx.regions.holds.len();
        let fits = self.subsume_bound_at(actual, expected, span)?;
        Some(self.held_fits(fits, mark, actual, expected, span))
    }

    fn inferred_bound_capture(&self, allowed: &Norm, captures: &Type) -> bool {
        let held = self.store.normalize(captures);
        let open = |ty: &Type| matches!(self.store.resolve(ty), Type::Meta(_));
        !allowed.tails.is_empty()
            && allowed.tails.iter().all(open)
            && held.entries.iter().all(|(_, ty)| open(ty))
            && held.tails.iter().all(open)
    }

    fn subsume_bound_at(&mut self, actual: &Type, expected: &Type, span: Span) -> Option<Unified> {
        let a = self.bound_head(actual);
        let e = self.bound_head(expected);
        if matches!(e, Type::Bounded { .. }) {
            return Some(self.subsume_bounded_expected(actual, expected, &a, e, span));
        }
        // a position not known yet takes a value bounded by a region with its
        // bound: what it turns out to be may store the region's resource, and
        // a lease holds its region whatever its type
        if let Type::Bounded { ty, captures } = &a
            && let Some(m) = e.inference_meta_root()
            && !self.store.is_capture_row(m)
            && !self.store.is_numeric(m)
            && self.bounds_a_region(captures)
            && (self.bounds_a_lease(captures)
                || self.hidden_fields(ty, &mut Vec::new())
                || !self.captures_of(ty).entries.is_empty())
        {
            return Some(
                self.bind_subsumed_meta(actual, expected, false)
                    .unwrap_or_else(|| self.unify(expected, actual)),
            );
        }
        if let Type::Bounded { ty, captures } = &a
            && !matches!(e, Type::Captured { .. })
        {
            let identity = self.capture_identity(ty);
            // what a function, task or lazy hides it may hold: its use is in its
            // row (`with_live_bound` carries live regions/capture rows onto runtime stages)
            let callable = self.is_callable(expected);
            // a region bound holds whatever the variable under it is, and a
            // lease whatever its type
            let variable = matches!(
                self.bound_head(ty).spine().0,
                Type::Var(_) | Type::Meta(_) | Type::Skolem(_)
            );
            if self.bounds_a_region(captures) && (variable || self.bounds_a_lease(captures)) {
                self.hold(Hold {
                    held: vec![(None, actual.clone())],
                    visible: Visible::Refined(expected.clone()),
                    bound: Type::empty_row(),
                    expected: Some(expected.clone()),
                    written: true,
                    what: "value",
                    span,
                });
            } else if self.hidden_fields(expected, &mut Vec::new())
                && (!callable || self.holds_reader(&[(None, actual.clone())]))
            {
                // the hidden row of data is no region another argument shows
                let visible = if self.stores_hidden(expected) {
                    Visible::Now(Vec::new())
                } else {
                    Visible::Refined(expected.clone())
                };
                self.hold(Hold {
                    held: vec![(None, actual.clone())],
                    visible,
                    bound: self.bare_bound(expected, actual),
                    expected: Some(expected.clone()),
                    written: true,
                    what: "value",
                    span,
                });
            }
            let identity = if callable {
                self.with_live_bound(identity, captures)
            } else {
                identity
            };
            let callable = self.bounded_callable(identity, &self.result_bound(captures, expected));
            return Some(self.subsume(&callable, expected, span));
        }
        None
    }

    fn subsume_bounded_expected(
        &mut self,
        actual: &Type,
        expected: &Type,
        a: &Type,
        mut base: Type,
        span: Span,
    ) -> Unified {
        let mut allowed = Norm::default();
        let mut bound_depth = 0usize;
        while let Type::Bounded { ty, captures } = base {
            bound_depth += 1;
            self.capture_row(&captures, &mut allowed);
            let held = self.without_bare_function_rows(&ty, &self.zonk(actual));
            self.hold(Hold {
                held: vec![(None, held)],
                visible: self.bounded_visible(&ty),
                bound: *captures.clone(),
                expected: Some(expected.clone()),
                written: !self.is_open_bound(&captures),
                what: "value",
                span,
            });
            base = self.bound_head(&ty);
        }
        // a value qualifier the bound already allows says nothing more:
        // the variable takes the data without it; a closure's stored
        // qualifier stays part of its type. Under a value bound, which
        // alone gives what the value reaches (§2.1), a qualifier not
        // inferred yet says nothing either when the bound expected is
        // not inferred yet: the holds above grow it by the value (`docs/formal/regions.md#a-cell-created-empty-accepts-a-resource-of-its-scope`)
        let mut inner = self.qualified_head(actual);
        while let Type::Bounded { ty, .. } = inner {
            inner = self.qualified_head(&ty);
        }
        let identity = match (self.qualified_head(actual), inner) {
            (
                Type::Captured {
                    ty,
                    captures,
                    value: true,
                    ..
                },
                _,
            ) if !self.is_callable(&ty)
                && !self.stores_hidden(&ty)
                && !self.has_computed_head(&ty)
                && self.within(&captures, &allowed) =>
            {
                self.capture_identity(&ty)
            }
            (
                _,
                Type::Captured {
                    ty,
                    captures,
                    value: true,
                    ..
                },
            ) if !self.is_callable(&ty)
                && !self.stores_hidden(&ty)
                && !self.has_computed_head(&ty)
                && matches!(self.qualified_head(actual), Type::Bounded { .. })
                && self.inferred_bound_capture(&allowed, &captures) =>
            {
                self.capture_identity(&ty)
            }
            _ => self.capture_identity(a),
        };
        // data a region bounds keeps its bound where it may store the region's
        // resource; a lease keeps it also where its type is still unknown,
        // as a constructor's field holds it whatever it turns out to be
        if bound_depth == 1
            && let Some(captures) = self.bound_captures(a)
            && self.bounds_a_region(&captures)
            && if matches!(base, Type::Meta(_)) {
                self.bounds_a_lease(&captures)
            } else {
                !self.is_callable(&identity) && self.stores_hidden(&identity)
            }
        {
            return self.subsume(a, &base, span);
        }
        let identity = match self.bound_captures(a) {
            Some(captures) if self.is_callable(&identity) => {
                self.with_live_bound(identity, &captures)
            }
            _ => identity,
        };
        let fits = self.callable_bound_fits(&identity, &base, span);
        fits.unwrap_or_else(|| self.unify(&identity, &base))
    }

    /// Whether a value of `t` can hold nothing, so a qualifier on it says
    /// nothing: a scalar, or data without hidden storage whose type shows
    /// no captures.
    pub(super) fn holds_nothing(&self, t: &Type) -> bool {
        if self.scalar(t) {
            return true;
        }
        let head = self.borrowed_whnf(t);
        if matches!(
            head.spine().0,
            Type::Var(_) | Type::Meta(_) | Type::Skolem(_)
        ) || self.has_computed_head(&head)
        {
            return false;
        }
        // storage only an owner may use is the type's own, whatever bounds
        // it: the type says it, so a qualifier around it has nothing to hold
        let captures = self.captures_of(t);
        captures
            .entries
            .iter()
            .all(|(label, _)| *label == Elem::Owner)
            && captures.tails.is_empty()
            && !self.hidden_fields(t, &mut Vec::new())
    }

    /// Whether every capture of the row `captures` is one `allowed` names.
    fn within(&self, captures: &Type, allowed: &Norm) -> bool {
        if !self.store.row_equalities.is_empty()
            && self.row_implied(captures, &allowed.clone().into_type(), RowKind::Captures)
        {
            return true;
        }
        let mut held = Norm::default();
        self.capture_row(captures, &mut held);
        held.tails.is_empty()
            && held
                .entries
                .iter()
                .all(|(label, _)| allowed.get(label).is_some())
    }

    /// A function stage whose expected type was not known yet takes
    /// `closure`, its type; the function has the type returned from that
    /// stage on. A value bound that names no region says nothing about the
    /// type, as `α^{≤C}` is `α`, so the stage takes the type without it
    /// when it does not fit, as a known position does. A number literal's
    /// variable stands for a number only; a loan's region is reported here;
    /// a mismatch of what the closure holds is `close_over`'s.
    pub(in crate::types) fn take_unknown_stage(
        &mut self,
        stage: &Type,
        closure: Type,
        span: Span,
    ) -> Type {
        // When `expected` already carried a qualifier around `stage`
        // (`stage^q`), `close_over` wrapped the stage in that qualifier
        // (`elided: false`); unify `stage` with the bare arrow so inner
        // `forall` variables in `q` do not escape into `stage`.
        if let Type::Captured {
            ty,
            captures,
            value: false,
            elided: super::Elided(false),
        } = closure
        {
            let inner = self.take_unknown_stage(stage, *ty, span);
            return Type::Captured {
                ty: Box::new(inner),
                captures,
                value: false,
                elided: super::Elided(false),
            };
        }
        let numeric = (self.store.resolve(stage).inference_meta_root())
            .is_some_and(|m| self.store.is_numeric(m));
        let Err(mismatch) = self.unify(stage, &closure) else {
            return closure;
        };
        let zonked = self.store.zonk(&closure);
        let bare = self.without_value_bounds(&zonked);
        if bare != zonked && self.unifies(stage, &bare) {
            return bare;
        }
        if self.closure_loan_escape(&mismatch, span) {
            return closure;
        }
        if numeric {
            let shown = self.show(stage);
            let message = format!("expected `{shown}`, found a function");
            self.error(codes::T003, span, message);
        } else if !super::capture_mismatch(&mismatch) {
            self.mismatch(&mismatch, &closure, stage, span);
        }
        closure
    }

    /// The unknown type `meta` takes `actual` under subsumption. Where a value
    /// bound of `actual` names a variable `meta` cannot take, it takes the type
    /// without the bound, as `take_unknown_stage` does.
    pub(in crate::types) fn take_unknown(&mut self, actual: &Type, meta: &Type) -> Unified {
        let fits = (self.bind_subsumed_meta(actual, meta, false))
            .unwrap_or_else(|| self.unify(actual, meta));
        if (fits.as_ref()).is_err_and(|m| matches!(m.reason(), Mismatch::Escape(_))) {
            let zonked = self.store.zonk(actual);
            let bare = self.without_value_bounds(&zonked);
            if bare != zonked && self.unifies(meta, &bare) {
                return Ok(());
            }
        }
        fits
    }

    fn without_value_bounds(&self, ty: &Type) -> Type {
        match ty {
            Type::Bounded { ty, captures } if !self.bounds_a_region(captures) => {
                self.without_value_bounds(ty)
            }
            other => other.map_children(&mut |t| self.without_value_bounds(t)),
        }
    }

    /// Records as leases the regions among a higher-rank parameter's
    /// `skolems` that bound the parameter of its function `body`, as
    /// `ScopedRef.use` lends its value; a region that bounds what a task
    /// gives back is an acquisition's.
    pub(in crate::types) fn note_leases(&mut self, skolems: &[(String, Type)], body: &Type) {
        let Type::Fun { param, .. } = self.qualified_head(body) else {
            return;
        };
        let Type::Bounded { captures, .. } = self.bound_head(&param) else {
            return;
        };
        let mut norm = Norm::default();
        self.capture_row(&captures, &mut norm);
        for (_, skolem) in skolems {
            if let Type::Skolem(id) = skolem
                && matches!(self.atom_kind(skolem, &[]), Some(Kind::Region))
                && norm.entries.iter().any(|(_, atom)| atom == skolem)
            {
                self.cx.regions.leases.push(*id);
            }
        }
    }

    /// The leases among the atoms of `captures`: a value they bound holds
    /// them whatever its type holds, unless it is a copy.
    pub(super) fn lease_atoms(&self, captures: &Type, out: &mut Norm) {
        let mut norm = Norm::default();
        self.capture_row(captures, &mut norm);
        for (label, atom) in norm.entries {
            if self.is_lease(&atom) && !out.entries.iter().any(|(l, _)| *l == label) {
                out.entries.push((label, atom));
            }
        }
    }

    /// What a bounded callable's result keeps of `captures` where it fits
    /// `expected`: a result of a rigid type variable keeps no region but a
    /// lease, as the function returns there only what fits the variable,
    /// which a region bound does not.
    fn result_bound(&self, captures: &Type, expected: &Type) -> Type {
        let Type::Fun { result, .. } = self.whnf(expected) else {
            return captures.clone();
        };
        if !matches!(self.whnf(&result), Type::Var(_) | Type::Skolem(_)) {
            return captures.clone();
        }
        let mut norm = self.store.normalize(captures);
        norm.entries.retain(|(_, atom)| {
            self.is_lease(atom) || !matches!(self.atom_kind(atom, &[]), Some(Kind::Region))
        });
        norm.into_type()
    }

    fn bounds_a_lease(&self, captures: &Type) -> bool {
        let mut norm = Norm::default();
        self.capture_row(captures, &mut norm);
        norm.entries.iter().any(|(_, atom)| self.is_lease(atom))
    }

    pub(in crate::types) fn is_lease(&self, atom: &Type) -> bool {
        matches!(self.store.resolve(atom), Type::Skolem(s) if self.cx.regions.leases.contains(&s))
    }

    /// Whether a bound names a region, not only variables of generic code.
    fn bounds_a_region(&self, captures: &Type) -> bool {
        let mut norm = Norm::default();
        self.capture_row(captures, &mut norm);
        norm.entries
            .iter()
            .any(|(_, atom)| matches!(self.atom_kind(atom, &[]), Some(Kind::Region)))
    }
}

#[cfg(test)]
#[path = "bounds_tests.rs"]
mod tests;
