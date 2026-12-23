//! Instances of schemes (`docs/formal/core.md` §2.3 (Var), (Let-Sig)):
//! `τ[ᾱ := τ̄]` with fresh metas or with the rigid variables of a
//! signature, and `Gen` (§2.5) by levels: a meta made inside the right
//! side of a `let` and not reachable from `Γ` is quantified.

mod substitution;

pub(crate) use substitution::{in_regions, substitute};
pub(super) use substitution::{names, params, substitute_all, substitute_caps};

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::{iter, mem};

use super::capabilities::all_capabilities;
use super::expr::state;
use super::regions::regions_of;
use super::{Checker, Solved};
use crate::syntax::Name;
use crate::types::{Caps, Fields, Kind, Premise, Row, Scheme, Stage, Type, Var};

/// What a variable of a scheme becomes.
#[derive(Clone, Debug)]
pub(crate) enum Inst {
    Type(Type),
    Row(Row),
    Tail(Var),
    Caps(Caps),
}

/// `s` with its regions and capture rows the rigid variables `rigid` its
/// body is checked at, by the order of `vars`: a recursive use of a signed
/// function goes through the regions of its signature, not fresh ones.
pub(super) fn own_regions(s: &Scheme, vars: &[(Name, Kind)], rigid: &[Name]) -> Scheme {
    let own = |k: &Kind| matches!(k, Kind::Region | Kind::Captures);
    let map: HashMap<Name, Inst> = (vars.iter().zip(rigid))
        .filter(|((_, k), _)| own(k))
        .map(|((n, k), r)| (n.clone(), rigid_inst(r, k)))
        .collect();
    Scheme {
        premises: s.map_premises(|t| substitute(t, &map)),
        vars: s
            .vars
            .iter()
            .filter(|(n, _)| !map.contains_key(n))
            .cloned()
            .collect(),
        body: substitute(&s.body, &map),
        outlives: (s.outlives.iter())
            .map(|(c, r)| (substitute_caps(c, &map), substitute(r, &map)))
            .collect(),
    }
}

/// What a variable of kind `k` becomes as the rigid variable `name`.
pub(super) fn rigid_inst(name: &str, k: &Kind) -> Inst {
    let v = Var::Named(name.into());
    match k {
        Kind::Services | Kind::Errors => Inst::Row(Row::var(v)),
        Kind::Fields => Inst::Tail(v),
        Kind::Captures => Inst::Caps(Caps::var(v)),
        _ => Inst::Type(Type::Var(v)),
    }
}

impl Checker<'_> {
    pub(super) fn fresh_inst(&mut self, k: &Kind) -> Inst {
        let v = Var::Meta(self.meta());
        if *k == Kind::Region {
            self.regions.kinds.insert(v.clone());
        }
        match k {
            Kind::Services | Kind::Errors => Inst::Row(Row::var(v)),
            Kind::Fields => Inst::Tail(v),
            Kind::Captures => Inst::Caps(Caps::var(v)),
            _ => Inst::Type(Type::Var(v)),
        }
    }

    /// `τ[ᾱ := τ̄]` with fresh metas: the instance (Var) takes, with the
    /// premises of (Inst) on it (`regions.md` §2.3).
    pub(super) fn instantiate(&mut self, s: &Scheme) -> Type {
        let insts: Vec<Inst> = s.vars.iter().map(|(_, k)| self.fresh_inst(k)).collect();
        let map = names(&s.vars, &insts);
        self.instance_premises(s, &map);
        substitute(&s.body, &map)
    }

    /// [`Self::instantiate`], and what each variable became.
    pub(super) fn instantiate_with(&mut self, s: &Scheme) -> (Type, Vec<Inst>) {
        let insts: Vec<Inst> = s.vars.iter().map(|(_, k)| self.fresh_inst(k)).collect();
        let map = names(&s.vars, &insts);
        self.instance_premises(s, &map);
        (substitute(&s.body, &map), insts)
    }

    /// Eliminate a constructor that already established its instance
    /// premises. Bounds on its payload stay in the field types; Outlives
    /// premises become facts of the matching arm, not new obligations.
    pub(super) fn instantiate_pattern(&mut self, s: &Scheme) -> (Type, Vec<Inst>) {
        let insts: Vec<Inst> = s.vars.iter().map(|(_, k)| self.fresh_inst(k)).collect();
        let map = names(&s.vars, &insts);
        self.premise_givens
            .extend(s.map_premises(|t| substitute(t, &map)));
        for (c, r) in &s.outlives {
            self.regions
                .facts
                .push((substitute_caps(c, &map), substitute(r, &map)));
        }
        let body = substitute(&s.body, &map);
        self.remember_row_instances(&body);
        (body, insts)
    }

    /// The body of `s` with its variables rigid and the stages of its
    /// signature holding their parameters: what (Let-Sig) checks, with the
    /// names of the rigid variables. Its facts `Θ` are given from here on.
    /// When `bind_tyvars` is true, its binders enter scope for local
    /// signatures inside its body.
    pub(super) fn skolemize(&mut self, s: &Scheme, bind_tyvars: bool) -> (Type, Vec<Name>) {
        let mut rigid = Vec::new();
        let insts: Vec<Inst> = s
            .vars
            .iter()
            .map(|(n, k)| {
                self.rigid += 1;
                let name = format!("{n}'{}", self.rigid);
                let var = Var::Named(name.as_str().into());
                if *k == Kind::Region {
                    self.regions.kinds.insert(var.clone());
                }
                self.regions.note_signature_var(var);
                rigid.push(Name::from(name.as_str()));
                rigid_inst(&name, k)
            })
            .collect();
        if bind_tyvars {
            for ((n, _), inst) in s.vars.iter().zip(&insts) {
                self.tyvars.push((n.clone(), inst.clone()));
            }
        }
        let map = names(&s.vars, &insts);
        self.give_bounds(s, &map);
        self.premise_givens
            .extend(s.map_premises(|t| substitute(t, &map)));
        for (c, r) in &s.outlives {
            let fact = (substitute_caps(c, &map), substitute(r, &map));
            self.regions.facts.push(fact);
        }
        let body = self.elide(
            &s.body,
            &Caps::default(),
            &regions_of(&s.vars, &BTreeSet::new()),
        );
        let body = substitute(&body, &map);
        self.remember_row_instances(&body);
        self.give_provided(&body);
        (body, rigid)
    }

    /// `s` with free variables from enclosing signatures and `scope`s replaced
    /// by their active rigid variables, respecting shadowing by `s.vars`.
    pub(super) fn in_enclosing(&self, s: &Scheme) -> Scheme {
        if self.tyvars.is_empty() {
            return s.clone();
        }
        let mut map = HashMap::new();
        for (n, inst) in &self.tyvars {
            if !s.vars.iter().any(|(v, _)| v == n) {
                map.insert(n.clone(), inst.clone());
            }
        }
        if map.is_empty() {
            return s.clone();
        }
        Scheme {
            premises: s.map_premises(|t| substitute(t, &map)),
            vars: s.vars.clone(),
            body: substitute(&s.body, &map),
            outlives: s
                .outlives
                .iter()
                .map(|(c, r)| (substitute_caps(c, &map), substitute(r, &map)))
                .collect(),
        }
    }

    /// `Gen(Γ, τ)`: the type metas of `t` deeper than the current level.
    /// Rows are not quantified: they are settled to the least (`docs/formal/core.md#unknown-call-rows-in-a-generalized-binding-close-to-none`).
    pub(super) fn generalize(&mut self, t: &Type) -> Scheme {
        let mut ms = BTreeSet::new();
        self.metas(t, &mut ms);
        let mut carried = BTreeSet::new();
        loop {
            let before = ms.len();
            for (index, need) in self.premises.iter().enumerate() {
                let mut own = BTreeSet::new();
                for part in need.premise.types() {
                    self.metas(part, &mut own);
                }
                if own
                    .iter()
                    .any(|m| ms.contains(m) && self.slots[*m as usize].level > self.level)
                {
                    carried.insert(index);
                    // a variable only a capability names stays to be inferred
                    if matches!(need.premise, Premise::Overlay(_)) {
                        ms.extend(own);
                    }
                }
            }
            if ms.len() == before {
                break;
            }
        }
        let related = self.zonk(&Type::Tuple(
            iter::once(t.clone())
                .chain(
                    carried
                        .iter()
                        .flat_map(|i| self.premises[*i].premise.types().iter().cloned()),
                )
                .collect(),
        ));
        self.generalized_captures(&ms);
        let region_metas = self.open_region_metas();
        // a scheme carries no inclusion: a meta one still waits on stays
        // monomorphic, and the inclusion settles it later
        let mut waiting = BTreeSet::new();
        for (a, b, _) in &self.pending {
            self.metas(&Type::Errors(a.clone()), &mut waiting);
            self.metas(&Type::Errors(b.clone()), &mut waiting);
        }
        for row in &self.call_rows {
            self.metas(&Type::Errors(row.clone()), &mut waiting);
        }
        for (src, elem, _) in &self.iterables {
            self.metas(src, &mut waiting);
            self.metas(elem, &mut waiting);
        }
        for (_, dict, _) in &self.row_primitives {
            self.metas(dict, &mut waiting);
        }
        for m in region_metas.into_iter().chain(waiting) {
            self.slots[m as usize].level = self.slots[m as usize].level.min(self.level);
        }
        // Widened row tails local to this pure binding have finished gathering
        // constraints; close them before generalizing so distinct uses widen
        // independently.
        let widened = self.widened_rows.clone();
        for row in widened {
            for v in self.zonk_row(&row).vars {
                if let Var::Meta(m) = v
                    && self.slots[m as usize].level > self.level
                    && self.slots[m as usize].solved.is_none()
                {
                    self.slots[m as usize].solved = Some(Solved::Row(Row::none()));
                }
            }
        }
        let inferred_caps = self.inferred_caps.clone();
        for m in inferred_caps {
            for v in self.zonk_caps(&Caps::var(Var::Meta(m))).vars {
                if let Var::Meta(m) = v
                    && self.slots[m as usize].level > self.level
                    && self.slots[m as usize].solved.is_none()
                {
                    self.slots[m as usize].solved = Some(Solved::Caps(Caps::default()));
                }
            }
        }
        let mut vars = Vec::new();
        for m in ms {
            let slot = &self.slots[m as usize];
            if slot.level <= self.level || slot.solved.is_some() {
                continue;
            }
            vars.extend(self.quantify(m, &related));
        }
        let premises = self.carry_premises(&carried, &vars);
        Scheme {
            premises,
            vars,
            body: self.zonk(t),
            outlives: Vec::new(),
        }
    }

    /// Takes the needs `carried` into the scheme over `vars`, as its
    /// premises.
    fn carry_premises(&mut self, carried: &BTreeSet<usize>, vars: &[(Name, Kind)]) -> Vec<Premise> {
        let pending = mem::take(&mut self.premises);
        let mut premises = Vec::new();
        for (index, need) in pending.into_iter().enumerate() {
            if carried.contains(&index) {
                let premise = need.premise.map(|part| self.zonk(part));
                if !premises.contains(&premise) {
                    premises.push(premise);
                }
                // what fails whatever the variables stand for fails here
                if !matches!(need.premise, Premise::Overlay(_)) {
                    let mut need = need;
                    for (name, _) in vars {
                        need.givens.extend(all_capabilities(name));
                    }
                    self.premises.push(need);
                }
            } else {
                self.premises.push(need);
            }
        }
        premises
    }

    /// Quantifies the meta `m` by where it is in `related`, as the variable
    /// it returns: a type, a row a type takes, a region of local state or
    /// the tail of a record. A row only of a stage stays a meta.
    fn quantify(&mut self, m: u32, related: &Type) -> Option<(Name, Kind)> {
        let name: Name = format!("g{m}").into();
        let named = Var::Named(name.clone());
        let (solved, kind) = if self.is_type_meta(m, related) {
            (Solved::Type(Type::Var(named)), Kind::Type)
        } else if in_errors(&Var::Meta(m), related) {
            // a row a type takes, as `Errors e`; a row only of a stage
            // is closed instead (`core.md` §2.5, item 5)
            (Solved::Row(Row::var(named)), Kind::Errors)
        } else if in_state(&Var::Meta(m), related) {
            // the region of local state of an arrow that no type shows:
            // each call of a helper without a signature supplies its own
            (Solved::Type(Type::Var(named)), Kind::Region)
        } else if in_tail(&Var::Meta(m), related) {
            // the other fields of a record, as `{value : a | r}`
            let tail = Fields {
                excluded: BTreeSet::new(),
                fields: BTreeMap::new(),
                tail: Some(named),
            };
            (Solved::Fields(tail), Kind::Fields)
        } else {
            return None;
        };
        self.slots[m as usize].solved = Some(solved);
        Some((name, kind))
    }

    /// Whether meta `m` stands for a type in `t`, not for a row.
    fn is_type_meta(&self, m: u32, t: &Type) -> bool {
        self.mentions(&Var::Meta(m), t)
    }

    /// Whether the variable `v` stands for a type in `t`, not for a row.
    pub(super) fn mentions(&self, v: &Var, t: &Type) -> bool {
        match self.zonk(t) {
            Type::Var(x) => x == *v,
            Type::App(h, a) => self.mentions(v, &h) || self.mentions(v, &a),
            Type::Fun(p, _, r) => self.mentions(v, &p) || self.mentions(v, &r),
            Type::Eff(_, _, t) | Type::Ref(t) | Type::Captured(t, _) | Type::Bounded(t, _) => {
                self.mentions(v, &t)
            }
            Type::Record(f) => f.fields.values().any(|t| self.mentions(v, t)),
            Type::Tuple(ts) | Type::Dict(_, ts) => ts.iter().any(|t| self.mentions(v, t)),
            Type::Stuck(f, ts) => f.env().iter().chain(ts.iter()).any(|t| self.mentions(v, t)),
            Type::Forall(s) => {
                self.mentions(v, &s.body) || s.premise_types().any(|t| self.mentions(v, t))
            }
            Type::Exists(_, _, b) | Type::OpenedExists(_, _, b) => self.mentions(v, &b),
            _ => false,
        }
    }
}

/// Whether the row variable `v` is in a row a type of `t` takes, `Errors ρ`.
fn in_errors(v: &Var, t: &Type) -> bool {
    let any = |ts: &[Type]| ts.iter().any(|t| in_errors(v, t));
    match t {
        Type::Errors(r) => r.vars.contains(v) || r.elems.values().any(|a| any(a)),
        Type::App(h, a) | Type::Fun(h, _, a) => in_errors(v, h) || in_errors(v, a),
        Type::Eff(_, _, t) | Type::Ref(t) | Type::Captured(t, _) | Type::Bounded(t, _) => {
            in_errors(v, t)
        }
        Type::Record(f) => f.fields.values().any(|t| in_errors(v, t)),
        Type::Tuple(ts) | Type::Dict(_, ts) => any(ts),
        Type::Stuck(f, ts) => any(f.env()) || any(ts),
        Type::Forall(s) => in_errors(v, &s.body) || s.premise_types().any(|t| in_errors(v, t)),
        Type::Exists(_, _, b) | Type::OpenedExists(_, _, b) => in_errors(v, b),
        _ => false,
    }
}

/// Whether the variable `v` is the region of a `mut` element of a stage in
/// `t`.
fn in_state(v: &Var, t: &Type) -> bool {
    let any = |ts: &[Type]| ts.iter().any(|t| in_state(v, t));
    let region = Type::Var(v.clone());
    let stage = |s: &Stage| match s {
        Stage::Runtime(r, _) => r.elems.get(&state()).is_some_and(|a| a.contains(&region)),
        Stage::Pure => false,
    };
    match t {
        Type::Fun(p, s, r) => stage(s) || in_state(v, p) || in_state(v, r),
        Type::App(h, a) => in_state(v, h) || in_state(v, a),
        Type::Eff(_, _, t) | Type::Ref(t) | Type::Captured(t, _) | Type::Bounded(t, _) => {
            in_state(v, t)
        }
        Type::Record(f) => f.fields.values().any(|t| in_state(v, t)),
        Type::Tuple(ts) | Type::Dict(_, ts) => any(ts),
        Type::Forall(s) => in_state(v, &s.body),
        _ => false,
    }
}

/// Whether the variable `v` is the tail of a record in `t`.
fn in_tail(v: &Var, t: &Type) -> bool {
    let any = |ts: &[Type]| ts.iter().any(|t| in_tail(v, t));
    let row = |r: &Row| r.elems.values().any(|a| any(a));
    match t {
        Type::Record(f) => f.tail.as_ref() == Some(v) || f.fields.values().any(|t| in_tail(v, t)),
        Type::App(h, a) => in_tail(v, h) || in_tail(v, a),
        Type::Fun(p, s, r) => {
            in_tail(v, p) || in_tail(v, r) || matches!(s, Stage::Runtime(a, b) if row(a) || row(b))
        }
        Type::Eff(r, e, t) => row(r) || row(e) || in_tail(v, t),
        Type::Ref(t) | Type::Captured(t, _) | Type::Bounded(t, _) => in_tail(v, t),
        Type::Errors(r) => row(r),
        Type::Tuple(ts) | Type::Dict(_, ts) => any(ts),
        Type::Stuck(f, ts) => any(f.env()) || any(ts),
        Type::Forall(s) => in_tail(v, &s.body) || s.premise_types().any(|t| in_tail(v, t)),
        Type::Exists(_, _, b) | Type::OpenedExists(_, _, b) => in_tail(v, b),
        _ => false,
    }
}
