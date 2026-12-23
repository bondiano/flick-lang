//! Storage only its owner may use: values whose type is not `Send` stay with
//! the owner that made them. Code that captures one holds an element of its
//! capture row that has no spelling, the owner element. A bare function type
//! and every written qualifier but `^{}` admit it.

use super::{AliasKey, Held, Hold, Visible};
use crate::source::Span;
use crate::syntax::fields::FieldMode;
use crate::types::kinds::Kind;
use crate::types::lang::Lang;
use crate::types::local_storage::slot_parts;
use crate::types::ty::{Norm, Row, Type};
use crate::types::{Checker, Elem, Elided};

/// What a value of a function type with no qualifier is to a hold: its type
/// admits storage only its owner may use, which a written `^{}` rules out.
pub(super) const BARE_FUNCTION: &str = "value of a function type with no qualifier";

/// What to do about such a value where `^{}` is expected.
pub(super) const BARE_FUNCTION_ADVICE: &str = "a function type with no qualifier may stand for code that captures storage only its owner may use: write `^{}` on the type this value comes from";

impl Checker<'_> {
    /// Whether `bound` is a qualifier still being inferred: an unknown row,
    /// beside the storage only its owner may use that a written qualifier
    /// other than `^{}` admits.
    pub(super) fn is_open_bound(&self, bound: &Type) -> bool {
        match self.store.resolve(bound) {
            Type::Meta(_) => true,
            Type::Row(row) => {
                row.entries.iter().all(|(label, _)| *label == Elem::Owner)
                    && row
                        .tail
                        .as_deref()
                        .is_some_and(|tail| self.is_open_bound(tail))
            }
            _ => false,
        }
    }
    /// The type `ty` of a closure that holds `held`, as storage only its
    /// owner may use: its qualifier names that storage, or nothing. A bare
    /// expected type says nothing of it, and the closure takes that type.
    pub(super) fn close_over_owner(
        &mut self,
        ty: Type,
        held: Held,
        expected: Option<Type>,
        what: &'static str,
        span: Span,
    ) -> Type {
        let expected = expected.filter(|e| held.is_empty() || !self.is_open_field(e));
        let (bound, elided) = match expected.as_ref().map(|e| self.whnf_captured(e)) {
            Some((_, Some(captures))) => (captures, Elided::default()),
            Some((bare, None)) if !matches!(bare, Type::Meta(_)) => return ty,
            _ if held.is_empty() => (Type::empty_row(), Elided(true)),
            _ => {
                // with no type around it, what a capture row it holds stands
                // for is storage only its owner may use: the row's regions
                // are checked by use (`live.rs`)
                let fresh = self.store.fresh_capture_row();
                self.cx.regions.bare_closures.push(fresh.clone());
                (fresh, Elided(true))
            }
        };
        let written = !matches!(self.store.resolve(&bound), Type::Meta(_))
            && self.store.normalize(&bound).tails.is_empty();
        self.hold(Hold {
            held,
            visible: Visible::Owner,
            bound: bound.clone(),
            expected,
            written,
            what,
            span,
        });
        Type::Captured {
            ty: Box::new(ty),
            captures: Box::new(bound),
            value: false,
            elided,
        }
    }
    /// Whether `expected` is that of a constructor's field with nothing known:
    /// its bound to infer says as little as the type to infer under it.
    fn is_open_field(&self, expected: &Type) -> bool {
        let unknown = |ty: &Type| matches!(self.store.resolve(ty), Type::Meta(_));
        matches!(expected, Type::Bounded { ty, captures } if unknown(ty) && unknown(captures))
    }
    /// Whether the qualifier tail `tail` is still that of a closure whose
    /// capture rows count as storage only its owner may use.
    pub(super) fn is_bare_closure(&self, tail: &Type) -> bool {
        (self.cx.regions.bare_closures.iter())
            .any(|mark| self.store.normalize(mark).tails.contains(tail))
    }
    /// Whether the qualifier `bound` of a closure is, or grew from, one whose
    /// capture rows count as storage only its owner may use: the marks stay
    /// along the chain of tails it was solved through, also once it closed.
    pub(super) fn bare_bound_of(&self, bound: &Type) -> bool {
        let mut cur = bound.clone();
        for _ in 0..64 {
            if self.cx.regions.bare_closures.contains(&cur) {
                return true;
            }
            match self.store.resolve(&cur) {
                Type::Row(row) => match row.tail {
                    Some(tail) => cur = *tail,
                    None => return false,
                },
                _ => return false,
            }
        }
        false
    }
    /// Whether the qualifier `tail`, not inferred yet, is the one a closure
    /// has for the storage it holds: solving gives it.
    pub(super) fn bounds_owner_hold(&self, tail: &Type) -> bool {
        self.cx.regions.holds.iter().any(|h| {
            matches!(h.hold.visible, Visible::Owner)
                && self.store.normalize(&h.hold.bound).tails.contains(tail)
        })
    }
    /// Whether the closure whose qualifier is the row `tail` already holds
    /// storage only its owner may use.
    pub(super) fn owner_held_by(&self, tail: &Type) -> bool {
        let Some(root) = tail.inference_meta_root() else {
            return false;
        };
        (self.cx.regions.holds.iter())
            .filter(|hold| matches!(hold.visible, Visible::Owner))
            .filter(|hold| {
                (self.store.normalize(&hold.bound).tails.iter())
                    .any(|t| t.inference_meta_root() == Some(root))
            })
            .any(|hold| {
                hold.held
                    .iter()
                    .any(|(_, ty)| self.holds_owner_through(ty, &hold.givens))
            })
    }
    /// Whether `ty` has a type not inferred yet deeper than `level`. Rows and
    /// qualifiers say what is captured, which the hold reads itself.
    pub(super) fn waits_on_type(&self, ty: &Type, level: Option<u32>) -> bool {
        match ty {
            Type::Meta(meta) => meta.inference_type_root().is_some_and(|m| {
                !self.store.is_numeric(m)
                    && (self.store.meta_level(m))
                        .is_some_and(|l| level.is_none_or(|level| l > level))
            }),
            Type::Row(_) => false,
            Type::Captured { ty, captures, .. } | Type::Bounded { ty, captures } => {
                let closed_empty_callable = self.is_callable(ty) && {
                    let row = self.store.normalize(captures);
                    row.entries.is_empty() && row.tails.is_empty()
                };
                !closed_empty_callable && self.waits_on_type(ty, level)
            }
            _ => {
                let mut found = false;
                ty.for_each_child(&mut |t| found = found || self.waits_on_type(t, level));
                found
            }
        }
    }
    /// Whether a value of `expected` shows by its type that it holds storage
    /// only its owner may use: data that reaches it, its code bounded by a
    /// qualifier around it, or not when none is written.
    pub(super) fn shows_owner(&self, expected: &Type) -> bool {
        // a qualifier the signature left out is no bound on code (E1)
        let written = !matches!(
            &*self.borrowed_head(expected),
            Type::Captured {
                elided: Elided(true),
                ..
            }
        );
        let (base, captures) = self.whnf_captured(expected);
        let base = unqualified_head(&base);
        !self.is_callable(base) && !self.reach_holds(base, written && captures.is_some())
    }
    /// Whether `atom`, held under `label`, is a capture-row variable fixed by
    /// now, which may stand for storage only its owner may use.
    pub(super) fn is_capture_row_var(&self, label: &Elem, atom: &Type) -> bool {
        matches!(label, Elem::Capture(_))
            && matches!(self.store.resolve(atom), Type::Var(_) | Type::Skolem(_))
            && self.atom_kind(atom, &[]) == Some(Kind::CaptureRow)
    }
    /// Whether holding a value of `ty` may keep its holder with an owner: it
    /// is not `Send` while its type variables stand for any type. A capture
    /// row or a region counts where it occurs, as the bound names it.
    pub(super) fn holds_owner_through(&self, ty: &Type, givens: &[Type]) -> bool {
        let ty = self.without_bounded_code(&self.zonk(ty));
        let mut counted = Vec::new();
        ty.visit(&mut |t| {
            if matches!(t, Type::Var(_) | Type::Skolem(_))
                && matches!(
                    self.atom_kind(t, &[]),
                    Some(Kind::Region | Kind::CaptureRow)
                )
                && !counted.contains(t)
            {
                counted.push(t.clone());
            }
        });
        !self.sends_counting(&ty, counted, givens)
    }
    /// `ty` without the code whose qualifier says what it captures, which the
    /// hold reads. A qualifier around data or a variable says nothing of the
    /// storage its own type shows, as no `Send` follows from one.
    fn without_bounded_code(&self, ty: &Type) -> Type {
        match ty {
            Type::Captured { ty: inner, .. } | Type::Bounded { ty: inner, .. }
                if self.is_callable(inner) =>
            {
                Type::Tuple(Vec::new())
            }
            _ => ty.map_children(&mut |t| self.without_bounded_code(t)),
        }
    }
    /// Whether `atom` is the hidden row of a parameter's data.
    pub(crate) fn is_hidden_row(&self, atom: &Type) -> bool {
        match self.store.resolve(atom) {
            Type::Skolem(s) => self
                .store
                .skolem_name(s)
                .starts_with(super::hidden_rows::FRESH),
            Type::Var(name) => name.starts_with(super::hidden_rows::FRESH),
            _ => false,
        }
    }
    /// The fields of a record: a mutable slot, or an atomic one whose
    /// payload is not `Share`, lets other bindings see a write, so only its
    /// owner may use it. In the payload of an `Owned` (`owned`) a mutable
    /// slot moves with its owner.
    pub(super) fn record_captures(
        &self,
        row: &Row,
        out: &mut Norm,
        bounded: bool,
        path: &mut Vec<AliasKey>,
        owned: bool,
    ) {
        for (_, slot) in &row.entries {
            let (mode, field) = slot_parts(slot);
            if !owned && self.slot_reaches_owner(mode, field) {
                push_owner(out);
            }
            self.collect_bounded_captures(field, out, bounded, path);
        }
    }
    pub(super) fn slot_reaches_owner(&self, mode: FieldMode, field: &Type) -> bool {
        match mode {
            FieldMode::Plain => false,
            FieldMode::Mutable => true,
            FieldMode::Atomic => !self.shares_slot(field),
        }
    }
    /// What storage the application `t` reaches when it is a slot, an
    /// exclusive owner or another named type that is not `Send`; `Some`
    /// when the slot or the owner was the whole of it.
    pub(super) fn storage_captures(
        &self,
        t: &Type,
        out: &mut Norm,
        bounded: bool,
        path: &mut Vec<AliasKey>,
    ) -> Option<()> {
        let (head, args) = t.spine();
        let Type::Con { .. } = head else {
            return None;
        };
        if let [arg] = args.as_slice() {
            let (mode, field) = slot_parts(t);
            if mode != FieldMode::Plain {
                if self.slot_reaches_owner(mode, field) {
                    push_owner(out);
                }
                self.collect_bounded_captures(field, out, bounded, path);
                return Some(());
            }
            if head.is_lang(Lang::OwnedStorage) {
                if !has_owner(out) && self.reaches_owner(t, bounded) {
                    push_owner(out);
                }
                match self.whnf(arg) {
                    Type::Record(row) => self.record_captures(&row, out, bounded, path, true),
                    _ => self.collect_bounded_captures(arg, out, bounded, path),
                }
                return Some(());
            }
        }
        if !has_owner(out) && self.reaches_owner(t, bounded) {
            push_owner(out);
        }
        None
    }
    /// What the qualifier `captures` of a value of `ty` holds. Storage only
    /// its owner may use is held only where `ty` can hold such storage: on
    /// plain data or a `Send` type the qualifier says nothing of it.
    pub(super) fn qualifier_captures(
        &self,
        ty: &Type,
        captures: &Type,
        out: &mut Norm,
        bounded: bool,
        path: &mut Vec<AliasKey>,
    ) {
        let owned = has_owner(out);
        self.capture_row_filtered(captures, out, bounded, path);
        if !owned && has_owner(out) && self.reach_holds(ty, false) {
            out.entries.retain(|(label, _)| *label != Elem::Owner);
        }
    }

    /// Like `Type::Fun` under a qualifier, a qualified `Eff`'s result keeps
    /// its regions without marking the task's own captures as owner-local.
    pub(super) fn bounded_eff_result_captures(
        &self,
        args: &[&Type],
        out: &mut Norm,
        path: &mut Vec<AliasKey>,
    ) {
        let had_owner = out.entries.iter().any(|(label, _)| *label == Elem::Owner);
        if let Some(result) = args.last() {
            self.collect_bounded_captures(result, out, true, path);
        }
        if !had_owner {
            out.entries.retain(|(label, _)| *label != Elem::Owner);
        }
    }
}

/// The element of a capture row for storage that only its owner may use.
/// It names no type: its entry holds the unit type.
pub fn owner_entry() -> (Elem, Type) {
    (Elem::Owner, Type::Tuple(Vec::new()))
}

/// A written qualifier: any but `^{}` admits storage that only its owner may
/// use, as a bare type does, so only `^{}` bounds code that may be sent.
pub fn admit_owner(captures: Type) -> Type {
    match captures {
        Type::Row(row) if row.entries.is_empty() && row.tail.is_none() => Type::Row(row),
        Type::Row(mut row) => {
            if !row.entries.iter().any(|(label, _)| *label == Elem::Owner) {
                row.entries.push(owner_entry());
            }
            Type::Row(row)
        }
        Type::Error => Type::Error,
        tail => Type::Row(Row {
            entries: vec![owner_entry()],
            tail: Some(Box::new(tail)),
            ..Row::default()
        }),
    }
}

/// Whether the owner element is in `out` already: what else reaches such
/// storage adds nothing, and finding out takes a walk over the type.
pub(super) fn has_owner(out: &Norm) -> bool {
    out.entries.iter().any(|(label, _)| *label == Elem::Owner)
}

pub(super) fn push_owner(out: &mut Norm) {
    out.entries.push(owner_entry());
}

/// Whether `atom`, the entry of a capture row, is the owner element's.
pub(super) fn is_owner_atom(atom: &Type) -> bool {
    matches!(atom, Type::Tuple(items) if items.is_empty())
}

/// `ty` inside the qualifiers around it.
pub(super) fn unqualified_head(ty: &Type) -> &Type {
    match ty {
        Type::Captured { ty, .. } | Type::Bounded { ty, .. } => unqualified_head(ty),
        _ => ty,
    }
}
