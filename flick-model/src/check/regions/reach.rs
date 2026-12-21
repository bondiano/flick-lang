//! Capture reachability `⌈τ⌉` (`docs/formal/regions.md` §2.1): what regions,
//! type variables, capture rows, and owner-only storage a value of type `τ`
//! may reach.

use std::rc::Rc;

use flick_core::types::lang::{self, Lang};

use super::super::Checker;
use super::{SCALARS, arg_caps, live_service};
use crate::types::{Caps, Kind, Row, Scheme, Stage, Type, Var};

impl Checker<'_> {
    /// `⌈τ⌉` (§2.1): the atoms a value of `t` may reach, an atom `α^{≤C}`
    /// as `C`.
    pub(in crate::check) fn reach(&self, t: &Type) -> Caps {
        let (mut out, bounded) = self.reach_bounded(t);
        for (_, c) in bounded {
            out = out.union(&c);
        }
        out
    }

    /// `⌈τ⌉` with each atom `α^{≤C}` apart (`docs/formal/regions.md#a-bounded-variable-reaches-what-the-variable-reaches`): a type variable under a
    /// bound reaches what `α` does, no more than `C`.
    pub(in crate::check) fn reach_bounded(&self, t: &Type) -> (Caps, Vec<(Var, Caps)>) {
        let mut out = Caps::default();
        let mut bounded = Vec::new();
        self.reach_into(&self.zonk(t), &mut out, &mut bounded, false);
        (out, bounded)
    }

    /// What a position admits: a bound on a complete value permits its C;
    /// a bounded variable admits only that same variable (regions.md §2.1).
    pub(in crate::check) fn reach_position(&self, t: &Type) -> (Caps, Vec<(Var, Caps)>) {
        let mut out = Caps::default();
        let mut bounded = Vec::new();
        self.reach_into(&self.zonk(t), &mut out, &mut bounded, true);
        (out, bounded)
    }

    fn reach_into(&self, t: &Type, out: &mut Caps, bounded: &mut Vec<(Var, Caps)>, position: bool) {
        let mut go = |t: &Type, out: &mut Caps| self.reach_into(t, out, bounded, position);
        match t {
            Type::Var(v) => {
                out.atoms.insert(v.clone());
            }
            Type::App(..) => {
                let mut args = Vec::new();
                let mut head = t;
                while let Type::App(h, a) = head {
                    args.push(&**a);
                    head = h;
                }
                if let Type::Con(p) = head
                    && [Lang::Schema, Lang::Url, Lang::Form]
                        .into_iter()
                        .any(|l| lang::is(l, &p.module, &p.name))
                {
                    return;
                }
                let params = match head {
                    Type::Con(p) => self.decls.params.get(p),
                    _ => None,
                };
                go(head, out);
                // an argument of kind SRow reaches nothing (§2.1)
                for (i, a) in args.iter().rev().enumerate() {
                    if params.and_then(|k| k.get(i)) != Some(&Kind::Services) {
                        go(a, out);
                    }
                }
            }
            // a function or task type with no qualifier says nothing of
            // what its code captures, which may be storage only its owner
            // may use (E1)
            Type::Fun(..) | Type::Eff(..) => {
                self.reach_code(t, out, bounded, position, false);
                out.owner = true;
            }
            // a cell other bindings can alias stays with its owner
            Type::Ref(a) => {
                out.owner = true;
                go(a, out);
            }
            Type::Record(f) => {
                f.fields.values().for_each(|t| go(t, out));
                // The unknown fields may retain storage; a whole-record bound
                // constrains this atom just as it constrains an abstract field.
                out.atoms.extend(f.tail.iter().cloned());
            }
            // a call reaches what its captured environment and arguments do
            Type::Tuple(ts) => ts.iter().for_each(|t| go(t, out)),
            Type::Stuck(f, ts) => f.env().iter().chain(ts.iter()).for_each(|t| go(t, out)),
            Type::Forall(s) => self.reach_forall(s, out, bounded, position),
            Type::Captured(t, c) => {
                if self.hidden(t, &mut Vec::new()) {
                    // the qualifier says what code holds, not its bare type
                    self.reach_qualified(&self.follow(t), out, bounded, position);
                    *out = out.union(c);
                } else {
                    self.reach_into(&Type::Bounded(t.clone(), c.clone()), out, bounded, position);
                }
            }
            Type::Bounded(t, c) => {
                // a bound that names a region is no bound of generic code:
                // `α ∈ X` does not discharge it on a variable, which holds it
                // and a position of which admits it; over another bound it
                // only narrows that one, which decides. A bound by a
                // callback's own region is a lease, held whatever the type
                // unless it holds nothing, as no release changes such a copy
                let direct = matches!(self.follow(t), Type::Var(_));
                let lease = !position && self.names_lease(c) && !self.holds_nothing(t);
                if self.names_region(c) && (direct || lease) {
                    *out = out.union(&self.zonk_caps(c));
                }
                match self.resolve(t) {
                    Type::Var(v @ Var::Named(_)) if !self.is_region(&v) => {
                        bounded.push((v, c.clone()));
                    }
                    _ if self.holds_nothing(t) => {}
                    _ => {
                        let mut inner = Caps::default();
                        // the qualifier says what code holds, not its bare type
                        self.reach_qualified(t, &mut inner, bounded, position);
                        if position {
                            // The position admits what its complete type shows
                            // (a of List a), as well as its written bound.
                            *out = out.union(&inner).union(c);
                            return;
                        }
                        // Refining a complete field type never creates hidden
                        // storage in it. Keep its declared storage and regions;
                        // the bound constrains its remaining abstract atoms.
                        for atom in &inner.atoms {
                            if !self.is_region(atom) {
                                bounded.push((atom.clone(), c.clone()));
                            }
                        }
                        inner.atoms.retain(|v| self.is_region(v));
                        *out = out.union(&inner);
                    }
                }
            }
            // `Errors {E ῡ} ≡ E ῡ` (`core.md` §1.5) reaches what its errors
            // do, and a variable of the row what the errors it stands for do
            // (`docs/formal/regions.md#errors-reaches-its-payloads`)
            Type::Caps(c) => *out = out.union(c),
            Type::Errors(r) => {
                for args in r.elems.values() {
                    args.iter().for_each(|a| go(a, out));
                }
                out.atoms.extend(r.vars.iter().cloned());
            }
            Type::Exists(_, _, b) | Type::OpenedExists(_, _, b) => go(b, out),
            // a row is no capture; `Layer`, implementations, tags, modules and
            // dictionaries hold nothing (§2.1)
            Type::Con(_)
            | Type::EffOf(..)
            | Type::Layer(..)
            | Type::Impl(..)
            | Type::Tag(_)
            | Type::Dict(..)
            | Type::Module(_)
            | Type::OpenedModule(..)
            | Type::Env(_) => {}
        }
    }

    /// What `t` under a qualifier reaches beside it: a function or a task
    /// its parts, the qualifier standing for what its code holds.
    fn reach_qualified(
        &self,
        t: &Type,
        out: &mut Caps,
        bounded: &mut Vec<(Var, Caps)>,
        position: bool,
    ) {
        match self.follow(t) {
            Type::Forall(s) => {
                let body = Type::Bounded(Rc::new(s.body.clone()), Caps::default());
                let s = Scheme {
                    body,
                    ..(*s).clone()
                };
                self.reach_forall(&s, out, bounded, position);
            }
            t => self.reach_code(&t, out, bounded, position, true),
        }
    }

    /// What a function or a task reaches by its parameter, result and
    /// stage, its qualifier aside. Under a qualifier (`qualified`), a
    /// function's parameter and result types are not held in its closure
    /// environment, so they do not contribute the owner element.
    fn reach_code(
        &self,
        t: &Type,
        out: &mut Caps,
        bounded: &mut Vec<(Var, Caps)>,
        position: bool,
        qualified: bool,
    ) {
        let mut go = |t: &Type, out: &mut Caps| self.reach_into(t, out, bounded, position);
        match t {
            Type::Fun(a, s, b) => {
                let saved_owner = out.owner;
                go(a, out);
                go(b, out);
                if qualified {
                    out.owner = saved_owner;
                }
                if let Stage::Runtime(r, _) = s {
                    *out = out.union(&row_live(r));
                }
            }
            Type::Eff(r, _, a) => {
                go(a, out);
                *out = out.union(&row_live(r));
            }
            t => go(t, out),
        }
    }

    // The variables a `∀` binds are no captures: each use instantiates them.
    fn reach_forall(
        &self,
        scheme: &Scheme,
        out: &mut Caps,
        bounded: &mut Vec<(Var, Caps)>,
        position: bool,
    ) {
        let mut inner = Caps::default();
        let mut under = Vec::new();
        self.reach_into(&scheme.body, &mut inner, &mut under, position);
        let bound = |v: &Var| matches!(v, Var::Named(n) if scheme.vars.iter().any(|(b, _)| b == n));
        for (a, c) in under {
            if bound(&a) {
                inner = inner.union(&c);
            } else {
                bounded.push((a, c));
            }
        }
        inner.atoms.retain(|v| !bound(v));
        inner.vars.retain(|v| !bound(v));
        *out = out.union(&inner);
    }

    fn scalar(&self, t: &Type) -> bool {
        matches!(self.resolve(t), Type::Con(p) if p.module.as_ref() == "Prelude" && SCALARS.contains(&p.name.as_ref()))
    }

    /// A qualifier on a value that can hold nothing adds nothing (`docs/formal/regions.md#a-value-bound-survives-an-unknown-type-position`).
    pub(in crate::check) fn holds_nothing(&self, t: &Type) -> bool {
        match self.resolve(t) {
            Type::Bounded(x, _) => self.holds_nothing(&x),
            Type::Var(_) | Type::Module(_) | Type::OpenedModule(..) => false,
            // storage only its owner may use is the type's own: no bound
            // around it holds it
            _ => {
                let (reach, bounded) = self.reach_bounded(t);
                self.scalar(t)
                    || (Caps {
                        owner: false,
                        ..reach
                    }
                    .is_empty()
                        && bounded.is_empty()
                        && !self.hidden(t, &mut Vec::new()))
            }
        }
    }
}

/// What `{Live C}` of `r` needs alive: `C`, or nothing.
fn row_live(r: &Row) -> Caps {
    r.elems
        .get(&live_service())
        .map_or_default(|a| arg_caps(&a[0]))
}
