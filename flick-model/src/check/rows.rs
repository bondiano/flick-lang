//! Stages and subtypes (`docs/formal/core.md` §2.1, §2.2): `φ ⊑ φ'` is
//! `ρ ⊆ ρ'` on both rows, `≤` lets a stage and rows of an arrow or `Eff`
//! grow and the parameter shrink, data its arguments by their signs
//! and a record or tuple its fields. A row that is still a meta when an
//! inclusion needs it waits; once nothing more is known each waiting meta
//! is the least row, `none`: the least solution of §2.1.

use std::mem;
use std::rc::Rc;
use std::slice;

use super::regions::{arg_caps, live_arg};
use super::{Check, Checker, TypeError, error, live_service};
use crate::syntax::Path;
use crate::types::unified::SealedEffect;
use crate::types::{PROVIDED, Row, Stage, Type, Var};

impl Checker<'_> {
    /// `ρ ⊆ ρ'`. An element or a rigid variable `ρ'` lacks goes into its
    /// meta, if it has one; a meta of `ρ` waits.
    pub(super) fn within(&mut self, a: &Row, b: &Row) -> Check<()> {
        self.within_deferred(a, b, true)
    }

    pub(super) fn within_final(&mut self, a: &Row, b: &Row) -> Check<()> {
        self.within_deferred(a, b, false)
    }

    fn within_deferred(&mut self, a: &Row, b: &Row, defer: bool) -> Check<()> {
        let (mut a, b) = (self.zonk_row(a), self.zonk_row(b));
        // failing needs no service: the errors are checked on their own
        a.elems.remove(&super::expr::fails());
        if self.row_implied(&a, &b) {
            return Ok(());
        }
        let mut extra = Row::none();
        let scoped = self.scope_live(&b);
        let b_sealed = b.sealed_level();
        for (name, args) in &a.elems {
            if let Some(lvl) = SealedEffect::from_path(name)
                && b_sealed.is_some_and(|hi| lvl <= hi)
            {
                continue;
            }
            match b.elems.get(name) {
                // `{Live C} ⊆ {Live C'}` is `C ⊆ C'`, which may grow `C'`;
                // `Scope ϱ` of `ρ'` keeps `ϱ` live too
                Some(theirs) if *name == live_service() => {
                    let allowed = arg_caps(&theirs[0]).union(&scoped);
                    self.hold(slice::from_ref(&args[0]), &[], &allowed, "Live");
                }
                // against a closed row, `Live C` needs `C` to hold no region
                // or variable but those its `Scope` keeps live, once known:
                // what is unknown now may be none
                None if *name == live_service()
                    && !b.vars.iter().any(|v| matches!(v, Var::Meta(_))) =>
                {
                    self.hold(slice::from_ref(&args[0]), &[], &scoped, "Live");
                }
                Some(theirs) if theirs.len() == args.len() => {
                    for (x, y) in args.iter().zip(theirs.iter()) {
                        self.unify(x, y)?;
                    }
                }
                Some(_) => return error("⊆", format!("`{name}` with other arguments")),
                None => {
                    extra.elems.insert(name.clone(), args.clone());
                }
            }
        }
        for v in &a.vars {
            let held = b.vars.contains(v);
            match v {
                // what `ρ'` takes out of `ρ` it has to name itself (sealed effects cannot be masked)
                Var::Named(_) if held => {
                    for n in a.owed(v, &b) {
                        if SealedEffect::from_path(n).is_none() {
                            extra.elems.insert(n.clone(), Rc::from([]));
                        }
                    }
                }
                Var::Named(_) => extra.add_var(v, &a.less_of(v).cloned().collect()),
                Var::Meta(_) if held && a.owed(v, &b).next().is_none() => {}
                Var::Meta(_) => self
                    .pending
                    .push((a.only(v), b.clone(), self.branch_givens())),
            }
        }
        // Common service arguments above can solve the owner of a pending
        // Provided obligation (for example Scope ?s against Scope s). Only
        // now can an existing, same-owner given discharge that obligation.
        let mut b = b;
        if defer {
            // a given over the row `ρ'` grows into, as the build of
            // `Layer.from_build` has over its inputs, names the services
            // `ρ'` grows by here once they are in it: they go in first
            let mut obligations = Row::none();
            extra.elems.retain(|name, args| {
                let obligation = &*name.module == PROVIDED;
                if obligation {
                    obligations.elems.insert(name.clone(), args.clone());
                }
                !obligation
            });
            let open = b.vars.iter().any(|v| matches!(v, Var::Meta(_)));
            if open && !obligations.is_none() && !extra.is_none() {
                self.grow(mem::take(&mut extra), &b)?;
                b = self.zonk_row(&b);
            }
            extra.elems.append(&mut obligations.elems);
            self.settle_given(&mut extra);
            self.defer_provided(&mut extra, &b);
        }
        if extra.is_none() {
            return Ok(());
        }
        self.grow(extra, &b)
    }

    /// `ρ'` with what `ρ ⊆ ρ'` found it lacks, `extra`: in its meta, unless
    /// it was taken without one of them.
    fn grow(&mut self, extra: Row, b: &Row) -> Check<()> {
        let tail = b.vars.iter().find_map(|v| match v {
            Var::Meta(m) => Some(*m),
            Var::Named(_) => None,
        });
        // a row taken without `S` does not grow by `S`, nor by a variable
        // that may hold it
        let closed = |m: u32| {
            let m = Var::Meta(m);
            b.less_of(&m).any(|n| {
                extra.elems.contains_key(n)
                    || (extra.vars.iter()).any(|v| !extra.less.contains(&(v.clone(), n.clone())))
            })
        };
        match tail.filter(|m| !closed(*m)) {
            Some(m) => {
                let mut grown = extra;
                grown.vars.insert(Var::Meta(self.meta()));
                self.bind_row(m, grown)
            }
            None if self.infer_row_upper(&extra, b) => Ok(()),
            None => error("⊆", format!("the row `{b}` does not allow `{extra}`")),
        }
    }

    /// Advances waiting row inclusions whose left-hand side has already grown,
    /// without closing remaining unsolved row metas.
    pub(super) fn grow_pending(&mut self) -> Check<()> {
        loop {
            let pending = mem::take(&mut self.pending);
            if pending.is_empty() {
                break;
            }
            let mut waiting = Vec::new();
            let mut progressed = false;
            for (a, b, facts) in pending {
                let z = self.zonk_row(&a);
                let unsolved =
                    z.elems.is_empty() && z.vars.iter().all(|v| matches!(v, Var::Meta(_)));
                if unsolved && z == a {
                    waiting.push((a, b, facts));
                } else {
                    progressed = true;
                    self.under_givens(&facts, |c| c.within(&z, &b))?;
                }
            }
            self.pending.extend(waiting);
            if !progressed {
                break;
            }
        }
        Ok(())
    }

    /// Solves the waiting inclusions; a meta nothing put a row into is
    /// `none`.
    pub(super) fn settle(&mut self) -> Check<()> {
        loop {
            self.grow_pending()?;
            if self.pending.is_empty() {
                break;
            }
            // a deferred `Live` of a stage already runtime goes in first
            self.settle_deferred_live()?;
            self.grow_pending()?;
            for (a, _, _) in self.pending.clone() {
                for v in &self.zonk_row(&a).vars {
                    if let Var::Meta(m) = v {
                        self.bind_row(*m, Row::none())?;
                    }
                }
            }
        }
        Ok(())
    }

    /// `ρ + ρ'`, with the arguments of an element in both made equal.
    pub(super) fn sum(&mut self, a: &Row, b: &Row) -> Check<Row> {
        let (a, b) = (self.zonk_row(a), self.zonk_row(b));
        let mut out = a.clone();
        for (name, args) in &b.elems {
            match a.elems.get(name) {
                Some(mine) if *name == live_service() => {
                    let both = arg_caps(&mine[0]).union(&arg_caps(&args[0]));
                    out.elems.insert(name.clone(), Rc::from([live_arg(both)]));
                }
                Some(mine) if &*name.module == PROVIDED => {
                    let owner = self.both_owners(&mine[0], &args[0])?;
                    out.elems.insert(name.clone(), Rc::from([owner]));
                }
                Some(mine) if mine.len() == args.len() => {
                    for (x, y) in mine.iter().zip(args.iter()) {
                        self.unify(x, y)?;
                    }
                }
                Some(_) => return error("+", format!("`{name}` twice with other arguments")),
                None => {
                    out.elems.insert(name.clone(), args.clone());
                }
            }
        }
        for v in &b.vars {
            out.add_var(v, &b.less_of(v).cloned().collect());
        }
        Ok(out.normalize_unified())
    }

    /// `φ ⊔ φ'` into the stage of the expression being checked.
    pub(super) fn perform(&mut self, s: &Stage) -> Check<()> {
        self.perform_step(s, false)
    }

    /// [`Self::perform`] for a load of a mutable field.
    pub(super) fn perform_load(&mut self, s: &Stage) -> Check<()> {
        self.perform_step(s, true)
    }

    fn perform_step(&mut self, s: &Stage, load: bool) -> Check<()> {
        let residual = self.discharge_storage(s, load)?;
        let s = &match residual.as_ref().unwrap_or(s) {
            Stage::Runtime(r, e) => Stage::Runtime(self.split_provided(r)?, e.clone()),
            Stage::Pure => Stage::Pure,
        };
        if let Stage::Runtime(row, _) = s
            && !row.elems.contains_key(&super::expr::fails())
            && let Some(block) = self.local_blocks.last_mut()
        {
            block.2 = true;
        }
        self.raised(s);
        self.lexical_owner(s)?;
        self.stage = match (self.stage.clone(), s) {
            (Stage::Pure, s) => self.zonk_stage(s),
            (current, Stage::Pure) => current,
            (Stage::Runtime(r, e), Stage::Runtime(r2, e2)) => {
                Stage::Runtime(self.sum(&r, r2)?, self.sum(&e, e2)?)
            }
        };
        self.stage = self.settle_fails(&self.stage.clone());
        Ok(())
    }

    /// A stage that only fails, with no error left, is pure.
    pub(super) fn settle_fails(&self, s: &Stage) -> Stage {
        match s {
            Stage::Runtime(r, e) => {
                let (r, e) = (self.zonk_row(r), self.zonk_row(e));
                // `->{}` is a runtime step: only the marker makes one pure
                let only_fails = r.vars.is_empty()
                    && r.elems.len() == 1
                    && r.elems.contains_key(&super::expr::fails());
                if only_fails && e.is_none() {
                    Stage::Pure
                } else {
                    s.clone()
                }
            }
            Stage::Pure => Stage::Pure,
        }
    }

    /// `φ ⊑ φ'`: under `#2279`, `R⟨none; none⟩ ≡ P`, so an empty runtime row
    /// fits `Pure` while non-empty rows (`Alloc`/`State`/`IO`/services/errors) fail.
    pub(super) fn stage_within(&mut self, a: &Stage, b: &Stage) -> Check<()> {
        match (&self.settle_fails(a), b) {
            (Stage::Pure, _) => Ok(()),
            (Stage::Runtime(r, e), Stage::Pure) => {
                let mut r = self.split_provided(r)?;
                self.settle_given(&mut r);
                self.within(&r, &Row::none())
                    .and_then(|()| self.within(e, &Row::none()))
                    .map_err(|_| TypeError {
                        rule: "⊑",
                        message: format!("expected a pure stage, found `{a}`"),
                    })
            }
            (Stage::Runtime(r, e), Stage::Runtime(r2, e2)) => {
                let mut r = self.split_provided(r)?;
                self.settle_given(&mut r);
                self.call_rows.extend([r2.clone(), e2.clone()]);
                self.within(&r, r2)?;
                self.within(e, e2)
            }
        }
    }

    /// `T ū` as `T` and `ū`, metas at the heads followed.
    pub(super) fn data_args(&self, t: &Type) -> Option<(Path, Vec<Type>)> {
        let mut args = Vec::new();
        let mut head = self.heads(t);
        while let Type::App(h, x) = head {
            args.push((*x).clone());
            head = self.heads(&h);
        }
        args.reverse();
        match head {
            Type::Con(p) => Some((p, args)),
            _ => None,
        }
    }

    /// `ρ` without what `of` has: the services `provide` leaves its
    /// surroundings to give. A variable of `ρ` is left without the names of
    /// `of`, which it may hold.
    pub(super) fn minus(&mut self, r: &Row, of: &Row) -> Check<Row> {
        let (r, of) = (self.zonk_row(r), self.zonk_row(of));
        let mut out = Row::none();
        for (name, args) in &r.elems {
            match of.elems.get(name) {
                Some(theirs) => {
                    for (x, y) in args.iter().zip(theirs.iter()) {
                        self.unify(x, y)?;
                    }
                }
                None => {
                    out.elems.insert(name.clone(), args.clone());
                }
            }
        }
        let named =
            (of.elems.iter()).filter(|(name, args)| args.is_empty() || r.elems.contains_key(*name));
        let gone: Vec<&Path> = named.map(|(n, _)| n).collect();
        // An explicit instance fixes the name's arguments throughout this
        // well-formed row. Without one, a variable may hold another instance
        // and handling this one must not silently subtract that other one.
        for v in r.vars.difference(&of.vars) {
            let instance = (of.elems.iter()).find(|(n, args)| {
                !args.is_empty() && !r.elems.contains_key(*n) && !r.less_of(v).any(|l| l == *n)
            });
            if let Some((n, _)) = instance {
                return error(
                    "provide",
                    format!("`{v:?}` may hold `{n}` at other arguments"),
                );
            }
        }
        for v in r.vars.difference(&of.vars) {
            out.add_var(
                v,
                &r.less_of(v).chain(gone.iter().copied()).cloned().collect(),
            );
        }
        Ok(out)
    }
}
