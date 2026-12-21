//! Rows under the live discipline (`live.rs`): what a row needs live is
//! checked within its bound, discharged at the end of a `scope` and kept
//! by an owner. Within a bound, `Scope ϱ` keeps `ϱ` live as `Live {ϱ}`
//! does: they are the same row atoms (`formal/Formal/Live/Mode.lean`,
//! `TypingMode.use`; `Row.scope s = Row.ofCaps s.reach`). Not the other
//! way: `Live ϱ` gives no owner to acquire into. The `Scope` of work an
//! owner keeps is the owner's own, so it adds nothing to what must outlive
//! the owner (`keep_live`).

use super::live::{add_live, merge};
use super::{Outlives, owner_entry};
use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::types::Checker;
use crate::types::Elem;
use crate::types::effects::Site;
use crate::types::kinds::Kind;
use crate::types::ty::{Norm, Row, Type};
use crate::types::unify::Unified;

impl Checker<'_> {
    /// The regions the services of the bound `services` keep live: `Scope
    /// ϱ`, and every other service a region indexes, as `Setup ϱ` (in the
    /// core `Row.err E U` has the atoms of `U`, `formal/Formal/RuleRows.lean`).
    /// A handler of such a service needs its region live where it is
    /// installed (`live_install`), so the body may take it for live.
    pub(in crate::types) fn scope_live(&self, services: &Norm) -> Norm {
        let mut out = Norm::default();
        for (label, entry) in &services.entries {
            if label == super::scope() {
                if let [region] = entry.spine().1[..] {
                    merge(&mut out, self.live_atoms(region, &[]));
                }
            } else if !matches!(label, Elem::Live) {
                merge(&mut out, self.indexed_live(entry));
            }
        }
        out
    }

    /// The regions that index the row entry `entry`, `E ϱ`.
    fn indexed_live(&self, entry: &Type) -> Norm {
        let entry = self.zonk(entry);
        let mut out = Norm::default();
        for arg in entry.spine().1 {
            if self.atom_kind(&self.store.resolve(arg), &[]) == Some(Kind::Region) {
                merge(&mut out, self.live_atoms(arg, &[]));
            }
        }
        out
    }

    /// A handler of `entries` installed at `span` needs the regions that
    /// index them live there: its body takes them for live (`scope_live`).
    pub(in crate::types) fn live_install<'t>(
        &mut self,
        entries: impl IntoIterator<Item = &'t Type>,
        span: Span,
    ) {
        let mut atoms = Norm::default();
        for entry in entries {
            merge(&mut atoms, self.indexed_live(entry));
        }
        if !atoms.entries.is_empty() {
            let row = add_live(&Type::empty_row(), atoms);
            self.perform(&row, &Type::empty_row(), span);
        }
    }

    /// `services` extended with `Live` for every region indexing a service in
    /// `entries`, enforcing the same check as [`Self::live_install`] on a
    /// first-class `Layer.run` call (including partial application).
    pub(in crate::types) fn with_live_install<'t>(
        &self,
        services: &Type,
        entries: impl IntoIterator<Item = &'t Type>,
    ) -> Type {
        let mut atoms = Norm::default();
        for entry in entries {
            merge(&mut atoms, self.indexed_live(entry));
        }
        let existing = self.live_in(&self.store.normalize(services));
        atoms
            .entries
            .retain(|(label, _)| existing.get(label).is_none());
        atoms.tails.retain(|tail| !existing.tails.contains(tail));
        if atoms.entries.is_empty() && atoms.tails.is_empty() {
            services.clone()
        } else {
            add_live(services, atoms)
        }
    }

    /// Unification of service rows: `Live` that one side has and the other,
    /// a closed row, lacks, is left out while it needs no region known yet,
    /// as of a cell's capacity a generic signature names. Its capture rows
    /// not inferred yet are then empty: a region they gained later would be
    /// a use the other row does not keep live, as `Some (fun () -> …)`
    /// stored in a cell of `Option (Unit ->{} String)`.
    pub(in crate::types) fn unify_live(&mut self, left: &mut Norm, right: &mut Norm) -> Unified {
        let lacks = |n: &Norm| {
            n.get(&Elem::Live).is_none() && !n.tails.iter().any(|t| matches!(t, Type::Meta(_)))
        };
        if lacks(right) {
            self.leave_out_live(left)?;
        }
        if lacks(left) {
            self.leave_out_live(right)?;
        }
        Ok(())
    }

    /// Under row subsumption `actual ⊆ {}` into a strictly closed empty row:
    /// any uninferred `Live ?c` capture meta and any bare inference tail in
    /// `actual` must be empty (so uses inside a closure report `FLICK-G002` at
    /// the use site, matching `unify_live`).
    pub(in crate::types) fn tighten_closed_subsumed(&mut self, actual: &Type, declared: &Type) {
        if !self.store.row_equalities.is_empty() {
            return;
        }
        let declared = self.store.normalize(declared);
        if !declared.entries.is_empty() || !declared.tails.is_empty() {
            return;
        }
        let mut actual_norm = self.store.normalize(actual);
        let _ = self.leave_out_live(&mut actual_norm);
        for tail in &actual_norm.tails {
            if tail.inference_meta_root().is_some() {
                let _ = self.bind_inference(tail, &Type::empty_row());
            }
        }
    }

    /// `row` without its `Live` that needs no region known yet, whose capture
    /// rows not inferred yet are empty. Unification merged it into one entry.
    fn leave_out_live(&mut self, row: &mut Norm) -> Unified {
        let Some(at) = (row.entries.iter()).position(|(l, _)| matches!(l, Elem::Live)) else {
            return Ok(());
        };
        let atoms = self.live_atoms(&row.entries[at].1, &[]);
        if !(atoms.entries.iter()).all(|(_, a)| matches!(self.store.resolve(a), Type::Meta(_))) {
            return Ok(());
        }
        row.entries.remove(at);
        for tail in &atoms.tails {
            // a closure that already holds storage only its owner may use
            // keeps it, which no scope ends
            let row = if self.owner_held_by(tail) {
                Type::Row(Row::closed(vec![owner_entry()]))
            } else {
                Type::empty_row()
            };
            self.unify(tail, &row)?;
        }
        Ok(())
    }

    /// The end of `scope` of `region`: its region is live no further.
    pub(in crate::types) fn discharge_live(&self, actual: &mut Norm, region: &Type) {
        if !actual.entries.iter().any(|(l, _)| matches!(l, Elem::Live)) {
            return;
        }
        let region = self.store.resolve(region);
        let mut live = self.live_in(actual);
        actual.entries.retain(|(l, _)| !matches!(l, Elem::Live));
        live.entries
            .retain(|(_, a)| self.store.resolve(a) != region);
        if !live.entries.is_empty() || !live.tails.is_empty() {
            let at = actual.entries.partition_point(|(l, _)| *l < Elem::Live);
            actual.entries.insert(at, (Elem::Live, live.into_type()));
        }
    }

    /// The regions `actual` needs live that `declared` does not.
    fn live_missing(&self, actual: &Norm, declared: &Norm) -> Vec<(Elem, Type)> {
        let (mine, mut theirs) = (self.live_in(actual), self.live_in(declared));
        merge(&mut theirs, self.scope_live(declared));
        mine.entries
            .into_iter()
            .filter(|(label, _)| theirs.get(label).is_none())
            .collect()
    }

    /// Grows what `declared` needs live by what `actual` needs and it lacks:
    /// a qualifier not inferred yet in its `Live`, else its open row `open`.
    pub(in crate::types) fn grow_live(
        &mut self,
        actual: &Norm,
        declared: &Norm,
        open: Option<&Type>,
    ) -> bool {
        let mut missing = self.live_missing(actual, declared);
        missing.retain(|(_, a)| !matches!(self.store.resolve(a), Type::Meta(_)));
        if missing.is_empty() {
            return false;
        }
        let inner: Vec<Type> = (declared.entries.iter())
            .filter(|(l, _)| matches!(l, Elem::Live))
            .flat_map(|(_, t)| self.store.normalize(t).tails)
            .filter(|ty| ty.inference_meta_root().is_some())
            .collect();
        // one that cannot take the region, as the qualifier of a function
        // made before the region's `scope`, leaves the next — or an open
        // service row tail made inside the scope — to grow
        if inner.iter().any(|variable| {
            let Some(rest) = self.store.fresh_beside_occurrence(variable) else {
                return false;
            };
            let row = Row {
                entries: missing.clone(),
                tail: Some(Box::new(rest)),
                ..Row::default()
            };
            self.bind_inference(variable, &Type::Row(row)).is_ok()
        }) {
            return true;
        }
        let (variable, grown) = match open {
            Some(variable) => {
                let Some(rest) = self.store.fresh_beside_occurrence(variable) else {
                    return false;
                };
                let live = Type::Row(Row::closed(missing));
                let row = Row {
                    entries: vec![(Elem::Live, live)],
                    tail: Some(Box::new(rest)),
                    ..Row::default()
                };
                (variable.clone(), Type::Row(row))
            }
            None => return false,
        };
        self.bind_inference(&variable, &grown).is_ok()
    }

    /// Once rows are solved: a region `actual` needs live and `declared`, the
    /// bound of the stage at `site`, does not keep live (`FLICK-G002`).
    pub(in crate::types) fn report_live(
        &mut self,
        actual: &Norm,
        declared: &Norm,
        site: usize,
        span: Span,
    ) {
        if declared.tails.contains(&Type::Error) {
            return;
        }
        let missing = self.live_missing(actual, declared);
        let Some(atom) = (missing.iter())
            .map(|(_, a)| self.store.resolve(a))
            .find(|a| !matches!(a, Type::Meta(_)))
        else {
            return;
        };
        let reported = |d: &Diagnostic| d.code == codes::G002 && d.span == Some(span);
        if self.diagnostics.iter().any(reported) {
            return;
        }
        let (region, scope) = self.describe(&atom);
        let bound = match self.sites.get(site) {
            Some(Site::Signature(name, _)) => format!("the signature of `{name}`"),
            Some(Site::Expected(ty, _)) => format!("the expected type `{}`", self.show(ty)),
            Some(Site::Inferred) => "the type of this function".to_owned(),
            Some(Site::ModuleInit) | None => "module initialization".to_owned(),
            Some(Site::Pure {
                name: Some(name), ..
            }) => format!("the pure function `{name}`"),
            Some(Site::Pure { name: None, .. }) => "this pure function".to_owned(),
            Some(Site::DeferCleanup { is_errdefer, .. }) => {
                if *is_errdefer {
                    "this `errdefer` cleanup block".to_owned()
                } else {
                    "this `defer` cleanup block".to_owned()
                }
            }
        };
        let mut diagnostic = Diagnostic::error(
            codes::G002,
            format!(
                "this uses {region}, which {bound} does not keep live: a function or a task uses a region only while the region is live"
            ),
            span,
        );
        if let Some(scope) = scope {
            diagnostic = diagnostic.with_related(scope, "the region's scope ends here");
        }
        self.diagnostics.push(diagnostic.with_fix(|| {
            (
                "use the value inside the region's `scope`, or name the region in a parameter of the signature",
                Vec::new(),
            )
        }));
    }

    /// `Live` of the row of work an owner keeps (`Fiber.Provided`): each
    /// region it needs outlives the owner (`Outlives`, `FLICK-G003`).
    pub(in crate::types) fn keep_live(
        &mut self,
        live: &Type,
        owner: &Type,
        givens: &[Type],
        span: Span,
        owner_related: Option<Span>,
        last: bool,
    ) {
        let o = Outlives {
            captures: live.clone(),
            owner: owner.clone(),
            givens: givens.to_vec(),
            span,
            owner_related,
        };
        if !last {
            self.cx.regions.outlives.push(o);
        } else if !(self.diagnostics.iter()).any(|d| d.code == codes::G003 && d.span == Some(span))
        {
            self.check_outlives(&o);
        }
    }
}
