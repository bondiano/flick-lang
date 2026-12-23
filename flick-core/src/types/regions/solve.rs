//! Solving capture constraints: a qualifier not inferred yet grows by what
//! the values it bounds hold, the least solution, as effect rows do. A
//! qualifier that cannot take a region, because it is written out or because
//! the region's scope ends before the qualified value does, reports what it
//! lacks.

use crate::types::{Elem, MetaOccurrence};
use std::{collections::HashSet, mem};

use super::{DeferredHold, Hold, Visible, has_owner, is_owner_atom, owner_entry};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::types::Checker;
use crate::types::env::Form;
use crate::types::gadt::row_facts::RowKind;
use crate::types::kinds::Kind;
use crate::types::ty::{Norm, Row, Type};

impl Checker<'_> {
    fn visible_of(&self, hold: &Hold) -> Vec<Elem> {
        match &hold.visible {
            Visible::Now(labels) => labels.clone(),
            Visible::Regions | Visible::Owner => Vec::new(),
            Visible::Late(ty) | Visible::Refined(ty) => {
                let mut labels = self.shown_by(ty);
                // A qualified callable's qualifier bounds what it captures,
                // including owner-local storage; only regions/variables in its
                // type remain visible.
                if hold.expected.as_ref().is_some_and(|e| {
                    let (base, captures) = self.whnf_captured(e);
                    captures.is_some() && self.is_callable(&base)
                }) {
                    labels.retain(|l| *l != Elem::Owner);
                }
                labels
            }
        }
    }

    /// What `hold` holds beyond what its type shows.
    fn hidden(&self, hold: &DeferredHold, visible: &[Elem]) -> Norm {
        let mut out = Norm::default();
        for (_, ty) in &hold.held {
            let captures = self.captures_of(ty);
            out.entries.extend(captures.entries);
            out.tails.extend(captures.tails);
        }
        Row::sort_entries(&mut out.entries);
        out.entries.dedup_by(|a, b| a.0 == b.0);
        out.entries.retain(|(label, _)| !visible.contains(label));
        // data whose own type is not `Send` shows that storage: a qualifier
        // around it bounds only what its code captures
        if has_owner(&out) && hold.expected.as_ref().is_some_and(|e| self.shows_owner(e)) {
            out.entries.retain(|(label, _)| *label != Elem::Owner);
        }
        if matches!(hold.visible, Visible::Owner) {
            // a variable fixed by now may stand for such storage unless
            // assumptions in scope prove `Send`; one not inferred yet is read
            // again once it is
            let mut rigid = hold
                .held
                .iter()
                .any(|(_, ty)| self.holds_owner_through(ty, &hold.givens));
            // a capture row fixed by now may stand for such storage too, so
            // the qualifier must name it, unless a function type without a
            // qualifier took the closure: there it is that storage
            let bare = self.bare_bound_of(&hold.bound);
            // a qualifier that admits that storage covers such a row as well
            let admits = self.bound_of(hold).get(&Elem::Owner).is_some();
            out.entries.retain(|(label, atom)| {
                let row = self.is_capture_row_var(label, atom);
                rigid |= row && bare;
                *label == Elem::Owner || (row && !bare && !admits)
            });
            if rigid && !has_owner(&out) {
                out.entries.push(owner_entry());
            }
            out.tails.clear();
        }
        if matches!(hold.visible, Visible::Refined(_) | Visible::Regions) {
            out.entries
                .retain(|(_, atom)| self.atom_kind(atom, &[]) == Some(Kind::Region));
            out.tails.clear();
        }
        out
    }

    fn bound_of(&self, hold: &Hold) -> Norm {
        let mut out = Norm::default();
        self.capture_row(&hold.bound, &mut out);
        // the hidden row of a parameter's data stands for what its argument
        // holds, which may be storage only its owner may use: it admits that
        // storage, as every qualifier but `^{}` does
        if out.entries.iter().any(|(_, atom)| self.is_hidden_row(atom)) {
            out.entries.push(owner_entry());
        }
        Row::sort_entries(&mut out.entries);
        out.entries.dedup_by(|a, b| a.0 == b.0);
        out
    }

    /// Each hold as solving reads it, until a qualifier is bound.
    fn summaries(&mut self) -> Vec<Summary> {
        (0..self.cx.regions.holds.len())
            .map(|i| self.summary_at(i))
            .collect()
    }

    /// The summary of the hold at `i`, under what its place assumes.
    fn summary_at(&mut self, i: usize) -> Summary {
        let hold = &self.cx.regions.holds[i];
        if hold.givens.is_empty() {
            self.summary(hold)
        } else {
            let hold = hold.clone();
            self.under(&hold.givens, |this| this.summary(&hold))
        }
    }

    pub(super) fn summary(&self, hold: &DeferredHold) -> Summary {
        let bound = self.bound_of(hold);
        let visible = self.visible_of(hold);
        let mut hidden = self.hidden(hold, &visible);
        if !self.store.row_equalities.is_empty()
            && self.row_implied(
                &hidden.clone().into_type(),
                &bound.clone().into_type(),
                RowKind::Captures,
            )
        {
            hidden = Norm::default();
        }
        Summary {
            visible,
            bound,
            hidden,
        }
    }

    /// The variables open in what the summary of `hold` reads: binding
    /// another one leaves it as it is.
    fn open_in(&self, hold: &Hold) -> HashSet<u32> {
        let mut open = HashSet::new();
        let mut read = |t: &Type| {
            self.store.zonk(t).visit(&mut |x| {
                if let Some(m) = x.inference_meta_root() {
                    open.insert(m);
                }
            });
        };
        hold.held.iter().for_each(|(_, ty)| read(ty));
        read(&hold.bound);
        if let Visible::Late(ty) | Visible::Refined(ty) = &hold.visible {
            read(ty);
        }
        open
    }

    /// Adds to qualifiers not inferred yet what their values hold; `true`
    /// when one grew.
    pub fn grow_holds(&mut self) -> bool {
        let open_bound = |hold: &DeferredHold| {
            let bound = self.bound_of(hold);
            bound.tails.iter().any(|t| matches!(t, Type::Meta(_)))
                || self.lone_open_region(&bound).is_some()
        };
        let open: Vec<usize> = (self.cx.regions.holds.iter().enumerate())
            .filter_map(|(i, hold)| open_bound(hold).then_some(i))
            .collect();
        // the other holds only choose which qualifier grows, once one does:
        // most calls find none that has to
        let grows = open.into_iter().any(|i| {
            let Summary { bound, hidden, .. } = self.summary_at(i);
            (hidden.entries.iter()).any(|(label, _)| bound.get(label).is_none())
        });
        if !grows {
            return false;
        }
        let mut changed = false;
        let mut summaries = self.summaries();
        let mut open: Vec<_> = self
            .cx
            .regions
            .holds
            .iter()
            .map(|h| self.open_in(h))
            .collect();
        for i in 0..summaries.len() {
            let Summary { bound, hidden, .. } = &summaries[i];
            let region = self.lone_open_region(bound);
            if region.is_none() && !bound.tails.iter().any(|t| matches!(t, Type::Meta(_))) {
                continue;
            }
            let (bound, actual) = (bound.clone(), hidden.entries.clone());
            for (label, atom) in actual {
                if bound.get(&label).is_some() {
                    continue;
                }
                let mut grew = None;
                // the region a written row leaves open, `{?r}`, is the one its
                // value holds, as instantiating the signature there would give
                if let Some(r) = region.as_ref()
                    && self.atom_kind(&atom, &[]) == Some(Kind::Region)
                    && self.bind_occurrence(r, &atom).is_ok()
                {
                    changed = true;
                    grew = Some(r.root());
                }
                let blocked = blocked_capture_rows(&summaries, &label);
                let metas = bound.tails.iter().filter_map(|t| match t {
                    Type::Meta(meta) if meta.inference_type_root().is_some() => Some(meta.clone()),
                    _ => None,
                });
                // blocking only chooses among the rows: with every one
                // blocked, the first still grows, and its bound reports
                let (unblocked, shut): (Vec<_>, Vec<_>) =
                    metas.partition(|meta| !blocked.contains(&meta.root()));
                for meta in unblocked
                    .into_iter()
                    .chain(shut)
                    .take_while(|_| grew.is_none())
                {
                    let variable = Type::Meta(meta.clone());
                    let Some(rest) = self.store.fresh_beside_occurrence(&variable) else {
                        continue;
                    };
                    let row = Type::Row(Row {
                        entries: vec![(label.clone(), atom.clone())],
                        tail: Some(Box::new(rest)),
                        ..Row::default()
                    });
                    if self.bind_occurrence(&meta, &row).is_ok() {
                        changed = true;
                        grew = Some(meta.root());
                        break;
                    }
                }
                if let Some(m) = grew {
                    // only the holds that read it change: all of them at each
                    // growth would take time quadratic in the holds of a module
                    for (j, hold) in self.cx.regions.holds.iter().enumerate() {
                        if open[j].contains(&m) {
                            summaries[j] = self.summary(hold);
                            open[j] = self.open_in(hold);
                        }
                    }
                    debug_assert_eq!(summaries, self.summaries());
                    break;
                }
            }
        }
        changed
    }

    /// The one region of a written capture row not known yet, `{?r}`.
    fn lone_open_region(&self, bound: &Norm) -> Option<MetaOccurrence> {
        let mut open = (bound.entries.iter()).filter_map(|(label, atom)| {
            match (label, self.store.resolve(atom)) {
                (Elem::Capture(_), Type::Meta(meta)) if meta.inference_type_root().is_some() => {
                    Some(meta)
                }
                _ => None,
            }
        });
        let region = open.next()?;
        open.next().is_none().then_some(region)
    }

    /// Makes the qualifiers left unknown hold nothing; with `level`, only
    /// those deeper than it. `generalizes` when a generalization comes next.
    pub fn close_holds(&mut self, level: Option<u32>, generalizes: bool) {
        let mut open = Vec::new();
        for hold in &self.cx.regions.holds {
            // a closure that captures a value of a type not inferred yet
            // holds storage only its owner may use once that type is a
            // variable: generalization, when it comes next, makes it one
            let owner = generalizes
                && matches!(hold.visible, Visible::Owner)
                && (hold.held.iter()).any(|(_, ty)| self.waits_on_type(&self.zonk(ty), level));
            for t in self.store.normalize(&hold.bound).tails {
                if let Some(m) = t.inference_meta_root() {
                    open.push((m, owner));
                }
            }
        }
        for (m, owner) in open {
            if self
                .store
                .meta_level(m)
                .is_some_and(|l| level.is_none_or(|level| l > level))
            {
                let row = if owner {
                    Type::Row(Row::closed(vec![owner_entry()]))
                } else {
                    Type::empty_row()
                };
                self.store.set(m, row);
            }
        }
    }

    /// Reports every value that holds more than its qualifier allows, every
    /// child that may outlive what it holds, and every error that would
    /// carry a region.
    pub fn report_regions(&mut self) {
        let mut holds = mem::take(&mut self.cx.regions.holds);
        // a written bound names the failure exactly; reporting it first lets
        // it cover an inferred one at the same span
        holds.sort_by_key(|hold| !hold.written);
        self.cx.closures.clear();
        for hold in holds {
            self.under(&hold.givens, |this| this.report_one_hold(&hold));
            // a constraint on what a closure captures is reported after this
            if matches!(hold.visible, Visible::Owner) {
                self.cx.closures.push((hold.hold.span, hold.hold.held));
            }
        }
        // after the holds: what a qualifier holds too much is theirs to name
        self.compare_deferred();
        for o in mem::take(&mut self.cx.regions.outlives) {
            self.under(&o.givens, |this| this.check_outlives(&o));
        }
        self.settle_late_provided();
        for (errors, span) in mem::take(&mut self.cx.regions.raised) {
            self.check_raised(&errors, span);
        }
        for (needs, allowed, span) in mem::take(&mut self.cx.regions.tail_calls) {
            self.check_tail_call(&needs, &allowed, span);
        }
        for (element, span) in mem::take(&mut self.cx.regions.error_elements) {
            let element = self.zonk(&element);
            if !self.may_be_error(&element) {
                let shown = self.show_exact(&element);
                self.error(
                    codes::T002,
                    span,
                    format!("`{shown}` is not an error: an error row holds types declared with `type error`"),
                );
            }
        }
    }

    /// Whether `t` is, or may still become, an error type: a variable
    /// passes, as its callers are checked where they name it, and so does an
    /// error of a module not imported here, which a set from another module
    /// may hold: it was checked there.
    pub fn may_be_error(&self, t: &Type) -> bool {
        match t.spine().0 {
            Type::Con { module, name } => {
                (self.env.type_def(module, name)).is_none_or(|d| matches!(d.form, Form::Error))
            }
            _ => true,
        }
    }

    /// The region `atom` as a diagnostic names it, and the scope it ends with.
    pub(super) fn describe(&self, atom: &Type) -> (String, Option<Span>) {
        match atom {
            _ if is_owner_atom(atom) => ("storage that only its owner may use".to_owned(), None),
            Type::Skolem(s) if self.cx.regions.lent.contains(s) => {
                ("the reader of a lazy `for`".to_owned(), None)
            }
            Type::Skolem(s) => {
                let name = self.store.skolem_name(*s);
                if name.starts_with(super::hidden_rows::FRESH) {
                    return ("the hidden row of a parameter's data".to_owned(), None);
                }
                match self.scope_of(*s) {
                    Some(scope) => (format!("region `{name}`"), Some(scope.span)),
                    None => (format!("`{name}`"), None),
                }
            }
            other => (format!("`{}`", self.show_exact(other)), None),
        }
    }
}

pub(super) const OWNER_ADVICE: &str = "storage that is not `Send`, such as a `Ref` or a mutable record, keeps a value with its owner: leave the qualifier out to let it hold such storage, or build the value without it";

impl Checker<'_> {}

/// What a hold shows, may hold and holds beyond what it shows.
#[derive(Debug, PartialEq)]
pub(super) struct Summary {
    pub(super) visible: Vec<Elem>,
    pub(super) bound: Norm,
    pub(super) hidden: Norm,
}

/// Upper bounds decide which side of an inferred union may retain an atom.
fn blocked_capture_rows(summaries: &[Summary], label: &Elem) -> HashSet<u32> {
    let mut blocked = HashSet::new();
    loop {
        let mut changed = false;
        for summary in summaries {
            if summary.visible.iter().any(|l| l == label)
                || summary.bound.get(label).is_some()
                || summary.bound.tails.iter().any(|t| {
                    t.inference_meta_root()
                        .is_some_and(|m| !blocked.contains(&m))
                        || matches!(t, Type::Error)
                })
            {
                continue;
            }
            for tail in &summary.hidden.tails {
                if let Some(m) = tail.inference_meta_root() {
                    changed |= blocked.insert(m);
                }
            }
        }
        if !changed {
            return blocked;
        }
    }
}
