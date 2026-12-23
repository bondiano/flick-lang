//! The end of a declaration (`docs/formal/regions.md` §2.6): capture rows
//! grow to the least sets their obligations need, then each obligation,
//! `Outlives` (§2.4) and (Err-Raise) (§2.5) is decided.

use std::collections::BTreeSet;
use std::mem;

use super::super::{Check, Checker, Solved, error};
use super::Hold;
use super::live::is_hidden_row;
use super::owner::CAPTURE_OWNER;
use crate::syntax::Name;
use crate::types::{Caps, Type, Var};

impl Checker<'_> {
    /// At the end of a declaration: the least capture rows, then each
    /// obligation, `Outlives` and (Err-Raise).
    pub(in crate::check) fn solve_regions(&mut self) -> Check<()> {
        loop {
            let mut grown = false;
            for i in 0..self.regions.holds.len() {
                let h = self.regions.holds[i].clone();
                let (missing, room) = self.excess(&h);
                if missing.is_empty() {
                    continue;
                }
                if self.take_open_region(&h, &missing) {
                    grown = true;
                    continue;
                }
                if let Some(m) = room {
                    let level = self.slots[m as usize].level;
                    let tail = self.meta();
                    self.slots[tail as usize].level = level;
                    let mut grow = missing;
                    grow.vars.insert(Var::Meta(tail));
                    self.bind_caps(m, grow)?;
                    grown = true;
                }
            }
            if grown {
                continue;
            }
            // nothing more grows: what still waits is the least, `∅`
            let mut closed = false;
            for h in self.regions.holds.clone() {
                let mut all = Caps::default();
                for t in h.held.iter().chain(&h.within) {
                    all = all.union(&self.reach(t));
                }
                all = all.union(&self.zonk_caps(&h.allowed));
                for v in all.vars {
                    if let Var::Meta(m) = v
                        && self.slots[m as usize].solved.is_none()
                    {
                        self.bind_caps(m, Caps::default())?;
                        closed = true;
                    }
                }
            }
            if !closed {
                break;
            }
        }
        for m in mem::take(&mut self.inferred_caps) {
            for v in self.zonk_caps(&Caps::var(Var::Meta(m))).vars {
                if let Var::Meta(m) = v
                    && self.slots[m as usize].solved.is_none()
                {
                    self.bind_caps(m, Caps::default())?;
                }
            }
        }
        for h in self.regions.holds.clone() {
            let (missing, _) = self.excess(&h);
            if !missing.is_empty() {
                return error(
                    h.rule,
                    format!(
                        "this value holds {missing}, which `{}` does not allow (`FLICK-G001`)",
                        h.within
                            .iter()
                            .map(|t| self.zonk(t).to_string())
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                );
            }
        }
        self.finish_provided()?;
        for (c, r, facts) in self.regions.needs.clone() {
            self.outlives(&c, &r, &facts)?;
        }
        for (e, open) in self.regions.raised.clone() {
            for args in self.zonk_row(&e).elems.values() {
                for a in args.iter() {
                    if let Some(s) = self.reach(a).atoms.iter().find_map(|v| match v {
                        Var::Named(n) if open.contains(n) => Some(n.clone()),
                        _ => None,
                    }) {
                        return error(
                            "Err-Raise",
                            format!("an error carries region `{s}` (`FLICK-E005`)"),
                        );
                    }
                }
            }
        }
        Ok(())
    }

    /// Grows the capture rows the obligations so far need, closing none.
    pub(in crate::check) fn grow_holds(&mut self) -> Check<()> {
        loop {
            let mut grown = false;
            for i in 0..self.regions.holds.len() {
                let h = self.regions.holds[i].clone();
                let (missing, room) = self.excess(&h);
                if missing.is_empty() {
                    continue;
                }
                if self.take_open_region(&h, &missing) {
                    grown = true;
                    continue;
                }
                if let Some(m) = room {
                    let level = self.slots[m as usize].level;
                    let tail = self.meta();
                    self.slots[tail as usize].level = level;
                    let mut grow = missing;
                    grow.vars.insert(Var::Meta(tail));
                    self.bind_caps(m, grow)?;
                    grown = true;
                }
            }
            if !grown {
                return Ok(());
            }
        }
    }

    /// The one region a written qualifier `h` is within leaves open, `{?r}`,
    /// becomes a region it lacks, as instantiating the signature there would
    /// give; `true` when it did.
    fn take_open_region(&mut self, h: &Hold, missing: &Caps) -> bool {
        let mut open = BTreeSet::new();
        let mut collect = |c: Caps| {
            for v in c.atoms {
                if let Var::Meta(m) = v
                    && self.is_region(&v)
                    && self.slots[m as usize].solved.is_none()
                {
                    open.insert(m);
                }
            }
        };
        for t in &h.within {
            for c in self.qualifiers(t) {
                collect(c);
            }
        }
        collect(self.zonk_caps(&h.allowed));
        let ([r], Some(region)) = (
            &open.into_iter().collect::<Vec<_>>()[..],
            missing.atoms.iter().find(|v| self.is_region(v)),
        ) else {
            return false;
        };
        let region = Type::Var(region.clone());
        self.bind(*r, Solved::Type(region.clone()), &region).is_ok()
    }

    /// What `h` holds beyond what it allows, and the capture row that may
    /// grow to allow it. A type never inferred holds nothing (`docs/formal/regions.md#bounded-qualifiers-are-compared-after-the-type-is-inferred`).
    fn excess(&self, h: &Hold) -> (Caps, Option<u32>) {
        if h.givens.types.is_empty()
            && h.givens.rows.is_empty()
            && h.givens.caps.is_empty()
            && self.equalities.is_empty()
            && self.row_equalities.is_empty()
            && self.cap_equalities.is_empty()
        {
            return self.excess_under(h);
        }
        let mut under = self.clone();
        under.equalities.clone_from(&h.givens.types);
        under.row_equalities.clone_from(&h.givens.rows);
        under.cap_equalities.clone_from(&h.givens.caps);
        under.excess_under(h)
    }

    /// [`Self::excess`] of code that captures `h.held`, which reach `held`:
    /// storage only its owner may use.
    fn excess_owner(&self, h: &Hold, held: Caps, allowed: &Caps) -> (Caps, Option<u32>) {
        // the hidden row of a parameter's data stands for what its
        // argument holds, which may be such storage
        if allowed.owner || allowed.vars.iter().any(is_hidden_row) {
            return (Caps::default(), None);
        }
        // a capture row of a signature may stand for it too
        let mut rows = held.vars;
        rows.retain(|v| matches!(v, Var::Named(_)) && !allowed.vars.contains(v));
        let owner = held.owner
            || (h.bare && !rows.is_empty())
            || (h.held.iter()).any(|t| !self.sends_captured(t, &h.premises));
        if h.bare {
            rows.clear();
        }
        let held = Caps {
            owner,
            vars: rows,
            ..Caps::default()
        };
        if held.is_empty() {
            return (held, None);
        }
        let room = self.capture_room(allowed, &held, h.rule);
        (held, room)
    }

    fn excess_under(&self, h: &Hold) -> (Caps, Option<u32>) {
        let mut held = Caps::default();
        let mut bounded = Vec::new();
        for t in &h.held {
            let (c, b) = if h.rule == "Inst" {
                self.reach_instance(t)
            } else {
                self.reach_bounded(t)
            };
            held = held.union(&c);
            bounded.extend(b);
        }
        let mut allowed = self.zonk_caps(&h.allowed);
        for t in &h.within {
            let (c, b) = self.reach_position(t);
            allowed = allowed.union(&c);
            allowed.atoms.extend(b.into_iter().map(|(a, _)| a));
        }
        // code that captures storage only its owner may use holds it
        if h.rule == CAPTURE_OWNER {
            return self.excess_owner(h, held, &allowed);
        }
        // a bound on a value is on the regions it holds: storage only its
        // owner may use shows by the type, which what captures it asks
        if h.rule == "Inst" {
            held.owner = false;
        }
        // `α^{≤C}` reaches `α`, and is within what allows `C` (§2.1, `docs/formal/regions.md#a-bounded-variable-reaches-what-the-variable-reaches`)
        for (a, c) in bounded {
            // A generic value is opaque: using it is no inspection of the
            // regions its bound permits. Zonking a concrete type exposes
            // any region that a real use must keep live.
            if h.rule == "Live" && !self.is_region(&a) {
                continue;
            }
            if !allowed.atoms.contains(&a) {
                held = held.union(&self.zonk_caps(&c));
            }
        }
        // Facts of the signed declaration apply to its rigid variables.
        // Use one direct fact, without chaining facts through another atom.
        // Obligations retain the facts from their generation site even after
        // leaving a nested forall; they never acquire facts from a later one.
        let atoms = mem::take(&mut held.atoms);
        for atom in atoms {
            if allowed.atoms.contains(&atom) {
                held.atoms.insert(atom);
                continue;
            }
            let bounds: Vec<_> = h
                .bounds
                .iter()
                .filter(|(variable, _)| *variable == atom)
                .map(|(_, bound)| self.zonk_caps(bound))
                .collect();
            let fitting = bounds.iter().find(|bound| {
                bound.atoms.is_subset(&allowed.atoms) && bound.vars.is_subset(&allowed.vars)
            });
            if let Some(bound) = fitting.or_else(|| bounds.first()) {
                held = held.union(bound);
                let open = allowed
                    .vars
                    .iter()
                    .any(|v| matches!(v, Var::Meta(m) if self.slots[*m as usize].solved.is_none()));
                if fitting.is_none() && !open {
                    // An upper bound discharges its atom only when it fits
                    // the allowance, or can grow an open allowed row. A
                    // residual rigid capture-row variable is no such proof.
                    held.atoms.insert(atom);
                }
            } else {
                held.atoms.insert(atom);
            }
        }
        // Live is a use obligation, not a storage bound. An opaque type
        // atom cannot be inspected. Filter after zonking, since a capture
        // meta may have learned either such an atom or an actual region.
        if h.rule == "Live" {
            held.atoms.retain(|v| self.is_region(v));
            held.owner = false;
        }
        // data shows storage only its owner may use by its own type, which
        // a qualifier around it does not bound: only code is bounded there
        let unwrapped = |t: &Type| {
            let mut t = self.resolve(t);
            while let Type::Captured(x, _) | Type::Bounded(x, _) = t {
                t = self.resolve(&x);
            }
            t
        };
        if !h.within.is_empty() && !h.within.iter().any(|t| self.is_callable(&unwrapped(t))) {
            held.owner = false;
        }
        // an atom is a region or a type variable; a meta of a type never
        // inferred holds nothing (`docs/formal/regions.md#bounded-qualifiers-are-compared-after-the-type-is-inferred`). A capture variable of a signature
        // grows a row, for `Outlives`
        if self.caps_implied(&held, &allowed) {
            return (Caps::default(), None);
        }
        let mut missing = Caps {
            owner: held.owner && !allowed.owner,
            ..Caps::default()
        };
        for a in &held.atoms {
            if !allowed.atoms.contains(a) && (self.is_region(a) || matches!(a, Var::Named(_))) {
                missing.atoms.insert(a.clone());
            }
        }
        for v in &held.vars {
            if !allowed.vars.contains(v) && matches!(v, Var::Named(_)) {
                missing.vars.insert(v.clone());
            }
        }
        if missing.owner {
            allowed = (h.within.iter()).fold(self.zonk_caps(&h.allowed), |all, t| {
                all.union(&self.stored_rows(t))
            });
        }
        let room = self.capture_room(&allowed, &missing, h.rule);
        (missing, room)
    }

    /// A `Live` row can combine a callable's qualifier from outside a scope
    /// with a variable instantiated inside it. Prefer the first row that can
    /// name the region. If none can, binding the first still reports G002.
    fn capture_room(&self, allowed: &Caps, missing: &Caps, rule: &str) -> Option<u32> {
        let mut open = allowed.vars.iter().filter_map(|v| match v {
            Var::Meta(m) if self.slots[*m as usize].solved.is_none() => Some(*m),
            _ => None,
        });
        let first = open.next()?;
        if rule == "Live" && allowed.vars.len() > 1 && !missing.atoms.is_empty() {
            let needed = Type::Caps(missing.clone());
            let fits = |&m: &u32| self.escapes(&needed, self.slots[m as usize].level).is_ok();
            if !fits(&first) {
                return open.find(fits).or(Some(first));
            }
        }
        Some(first)
    }

    /// `Θ ⊢ Outlives C ϱ` (§2.4).
    fn outlives(&self, c: &Caps, r: &Type, facts: &[(Caps, Type)]) -> Check<()> {
        let c = self.zonk_caps(c);
        let Type::Var(r) = self.zonk(r) else {
            return error("Outlives", format!("`{}` is no region", self.zonk(r)));
        };
        for k in &c.atoms {
            let unknown = matches!(k, Var::Meta(m) if self.slots[*m as usize].solved.is_none())
                && !self.is_region(k);
            if !unknown && !self.longer(k, &r, facts, 0) {
                return error(
                    "Outlives",
                    format!("`{k}` may end before region `{r}` (`FLICK-G003`)"),
                );
            }
        }
        // a capture row nothing grew is the least, `∅`; what a signature
        // names outlives every `scope` opened inside its body, after it,
        // not one already open where a local signature is written
        let body_scope = match &r {
            Var::Named(n) if self.regions.scopes.contains_key(n) => Some(n),
            _ => None,
        };
        for v in c.vars.iter().filter(|v| matches!(v, Var::Named(_))) {
            let given = body_scope.is_some_and(|scope| self.regions.older_than(v, scope))
                || facts.iter().any(|(fc, fr)| {
                    let fc = self.zonk_caps(fc);
                    matches!(self.zonk(fr), Type::Var(fr) if fc.vars.contains(v) && self.longer(&fr, &r, facts, 0))
                });
            if !given {
                return error(
                    "Outlives",
                    format!("the captures `{v}` are not known to outlive `{r}` (`FLICK-G003`)"),
                );
            }
        }
        Ok(())
    }

    /// `Θ ⊢ k ≥ ϱ`.
    fn longer(&self, k: &Var, r: &Var, facts: &[(Caps, Type)], depth: usize) -> bool {
        if k == r {
            return true;
        }
        let scope = |v: &Var| match v {
            Var::Named(n) => self.regions.scopes.get(n).map(|_| n.clone()),
            Var::Meta(_) => None,
        };
        if let Some(inner) = scope(r) {
            match scope(k) {
                // a region or type variable of a signature outlives every
                // `scope` opened inside its body, after it; not one already
                // open where a local signature is written
                None => {
                    if !self.regions.signature.contains_key(k) || self.regions.older_than(k, &inner)
                    {
                        return true;
                    }
                }
                Some(outer) => {
                    let mut at = Some(inner);
                    while let Some(s) = at {
                        if s == outer {
                            return true;
                        }
                        at = self.regions.scopes.get(&s).and_then(|(_, p)| p.clone());
                    }
                }
            }
        }
        depth < 8
            && facts.iter().any(|(fc, fr)| {
                matches!(self.zonk(fr), Type::Var(fr) if self.zonk_caps(fc).atoms.contains(k) && self.longer(&fr, r, facts, depth + 1))
            })
    }
}

impl super::Regions {
    /// Registers a `scope`, `provide`, or local-storage region and records its
    /// opening order if it has not been registered before.
    pub(super) fn add_scope(&mut self, name: Name, level: u32, parent: Option<Name>) {
        if self.scopes.insert(name.clone(), (level, parent)).is_none() {
            let born = self.next_order;
            self.next_order += 1;
            self.scope_order.insert(name, born);
        }
    }

    /// Records the allocation order of a rigid variable introduced by a
    /// signature.
    pub(in crate::check) fn note_signature_var(&mut self, var: Var) {
        let born = self.next_order;
        self.next_order += 1;
        self.signature.insert(var, born);
    }

    /// Whether a signature variable `var` existed before `scope` opened.
    pub(super) fn older_than(&self, var: &Var, scope: &Name) -> bool {
        match (self.signature.get(var), self.scope_order.get(scope)) {
            (Some(&born), Some(&opened)) => born < opened,
            _ => false,
        }
    }
}
