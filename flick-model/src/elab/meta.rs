//! Local metavariable unification, rigid equality matching, and FD-only
//! premise variable binding for the B1/K1' elaboration model.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::matching::{Dir, TriMatch, VarBounds, collect_match};
use super::quantified::QuantGiven;
use super::{Constraint, ContextConstraint, SubstVal, TypeSubst};
use crate::decls::Decls;
use crate::syntax::Name;
use crate::types::{Kind, Type, Var};

/// Local metavariable substitution environment for transactional FD improvement
/// in the reference model.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MetaEnv {
    pub bindings: HashMap<u32, Type>,
    pub next_meta: u32,
}

impl MetaEnv {
    /// Initializes a `MetaEnv` with `next_meta` strictly above every `Var::Meta`
    /// occurring in `givens` and `query`.
    #[must_use]
    pub fn for_problem(givens: &[(Name, ContextConstraint)], query: &ContextConstraint) -> Self {
        let mut max_id = 0u32;
        let mut has_any = false;
        let mut scan_c = |c: &Constraint| {
            for a in &c.args {
                scan_metas(a, &mut max_id, &mut has_any);
            }
        };
        let mut scan_ctx = |ctx: &ContextConstraint| match ctx {
            ContextConstraint::Atomic(c) => scan_c(c),
            ContextConstraint::Quant(q) => {
                for p in &q.premises {
                    scan_c(p);
                }
                scan_c(&q.head);
            }
        };
        for (_, g) in givens {
            scan_ctx(g);
        }
        scan_ctx(query);
        Self {
            bindings: HashMap::new(),
            next_meta: if has_any { max_id.saturating_add(1) } else { 0 },
        }
    }

    pub fn fresh(&mut self) -> Type {
        let id = self.next_meta;
        self.next_meta = self.next_meta.saturating_add(1);
        Type::Var(Var::Meta(id))
    }

    #[must_use]
    pub fn resolve(&self, ty: &Type) -> Type {
        match ty {
            Type::Var(Var::Meta(id)) => match self.bindings.get(id) {
                Some(bound) => self.resolve(bound),
                None => ty.clone(),
            },
            Type::App(h, a) => Type::app(self.resolve(h), self.resolve(a)),
            Type::Fun(p, s, r) => Type::fun(self.resolve(p), s.clone(), self.resolve(r)),
            Type::Eff(r, e, a) => Type::Eff(r.clone(), e.clone(), Rc::new(self.resolve(a))),
            Type::Ref(x) => Type::Ref(Rc::new(self.resolve(x))),
            Type::Captured(x, c) => Type::Captured(Rc::new(self.resolve(x)), c.clone()),
            Type::Bounded(x, c) => Type::Bounded(Rc::new(self.resolve(x)), c.clone()),
            Type::Tuple(ts) => Type::Tuple(ts.iter().map(|t| self.resolve(t)).collect()),
            Type::Dict(p, ts) => {
                Type::Dict(p.clone(), ts.iter().map(|t| self.resolve(t)).collect())
            }
            Type::Record(f) => {
                let mut next = f.clone();
                for ty in next.fields.values_mut() {
                    *ty = self.resolve(ty);
                }
                Type::Record(next)
            }
            _ => ty.clone(),
        }
    }

    #[must_use]
    pub fn resolve_constraint(&self, c: &Constraint) -> Constraint {
        Constraint {
            class: c.class.clone(),
            args: c.args.iter().map(|a| self.resolve(a)).collect(),
        }
    }

    pub fn unify(&mut self, a: &Type, b: &Type) -> bool {
        let a = self.resolve(a);
        let b = self.resolve(b);
        if a == b {
            return true;
        }
        match (&a, &b) {
            (Type::Var(Var::Meta(id)), other) | (other, Type::Var(Var::Meta(id))) => {
                if occurs_meta(*id, other) {
                    return false;
                }
                self.bindings.insert(*id, other.clone());
                true
            }
            (Type::App(h1, a1), Type::App(h2, a2)) => self.unify(h1, h2) && self.unify(a1, a2),
            (Type::Fun(p1, s1, r1), Type::Fun(p2, s2, r2)) if s1 == s2 => {
                self.unify(p1, p2) && self.unify(r1, r2)
            }
            (Type::Tuple(xs), Type::Tuple(ys)) if xs.len() == ys.len() => {
                xs.iter().zip(ys.iter()).all(|(x, y)| self.unify(x, y))
            }
            (Type::Dict(c1, xs), Type::Dict(c2, ys)) if c1 == c2 && xs.len() == ys.len() => {
                xs.iter().zip(ys.iter()).all(|(x, y)| self.unify(x, y))
            }
            (Type::Record(f), Type::Record(g))
                if f.tail == g.tail && f.fields.keys().eq(g.fields.keys()) =>
            {
                f.fields
                    .values()
                    .zip(g.fields.values())
                    .all(|(x, y)| self.unify(x, y))
            }
            (Type::Ref(x), Type::Ref(y)) => self.unify(x, y),
            (Type::Captured(x, c1), Type::Captured(y, c2)) if c1 == c2 => self.unify(x, y),
            (Type::Bounded(x, c1), Type::Bounded(y, c2)) if c1 == c2 => self.unify(x, y),
            _ => false,
        }
    }
}

fn scan_metas(t: &Type, max_id: &mut u32, has_any: &mut bool) {
    match t {
        Type::Var(Var::Meta(id)) => {
            *has_any = true;
            *max_id = (*max_id).max(*id);
        }
        Type::App(h, a) | Type::Fun(h, _, a) => {
            scan_metas(h, max_id, has_any);
            scan_metas(a, max_id, has_any);
        }
        Type::Eff(_, _, x)
        | Type::Ref(x)
        | Type::Captured(x, _)
        | Type::Bounded(x, _)
        | Type::Exists(_, _, x)
        | Type::OpenedExists(_, _, x) => scan_metas(x, max_id, has_any),
        Type::Tuple(ts) | Type::Dict(_, ts) => {
            for ty in ts.iter() {
                scan_metas(ty, max_id, has_any);
            }
        }
        Type::Record(f) => {
            if let Some(Var::Meta(id)) = f.tail {
                *has_any = true;
                *max_id = (*max_id).max(id);
            }
            for ty in f.fields.values() {
                scan_metas(ty, max_id, has_any);
            }
        }
        Type::Forall(s) => scan_metas(&s.body, max_id, has_any),
        _ => {}
    }
}

fn occurs_meta(target: u32, t: &Type) -> bool {
    match t {
        Type::Var(Var::Meta(id)) => *id == target,
        Type::App(h, a) | Type::Fun(h, _, a) => occurs_meta(target, h) || occurs_meta(target, a),
        Type::Eff(_, _, x)
        | Type::Ref(x)
        | Type::Captured(x, _)
        | Type::Bounded(x, _)
        | Type::Exists(_, _, x)
        | Type::OpenedExists(_, _, x) => occurs_meta(target, x),
        Type::Tuple(ts) | Type::Dict(_, ts) => ts.iter().any(|x| occurs_meta(target, x)),
        Type::Record(f) => {
            matches!(f.tail, Some(Var::Meta(id)) if id == target)
                || f.fields.values().any(|x| occurs_meta(target, x))
        }
        Type::Forall(s) => occurs_meta(target, &s.body),
        _ => false,
    }
}

pub(super) fn rigid_eq(decls: &Decls, a: &Type, b: &Type) -> TriMatch {
    let empty = HashSet::new();
    let mut bounds = VarBounds::default();
    collect_match(decls, &empty, a, b, Dir::Eq, &mut bounds)
}

pub(super) fn match_rigid_slice(
    decls: &Decls,
    a: &[Type],
    b: &[Type],
    positions: &[usize],
) -> TriMatch {
    let mut status = TriMatch::Yes;
    for &i in positions {
        let step = match (a.get(i), b.get(i)) {
            (Some(x), Some(y)) => rigid_eq(decls, x, y),
            _ => TriMatch::No,
        };
        status = status.and(|| step);
        if status == TriMatch::No {
            return TriMatch::No;
        }
    }
    status
}

pub(super) fn match_fd_from(
    decls: &Decls,
    vars: &[(Name, Kind)],
    head: &Constraint,
    query: &Constraint,
    from: &[usize],
) -> (TriMatch, TypeSubst) {
    if head.class != query.class || head.args.len() != query.args.len() {
        return (TriMatch::No, TypeSubst::new());
    }
    let head_vars: HashSet<Name> = vars.iter().map(|(v, _)| v.clone()).collect();
    let mut bounds = VarBounds::default();
    let mut status = TriMatch::Yes;
    for &i in from {
        let step = match (head.args.get(i), query.args.get(i)) {
            (Some(p), Some(t)) => collect_match(decls, &head_vars, p, t, Dir::Eq, &mut bounds),
            _ => TriMatch::No,
        };
        status = status.and(|| step);
        if status == TriMatch::No {
            return (TriMatch::No, TypeSubst::new());
        }
    }
    if status != TriMatch::Yes {
        return (status, TypeSubst::new());
    }
    let mut sigma = TypeSubst::new();
    for (v, k) in vars {
        match k {
            Kind::Services | Kind::Errors => {
                if let Some(r) = bounds.rows.get(v) {
                    sigma.insert(v.clone(), SubstVal::Row(r.clone()));
                }
            }
            Kind::Captures => {
                if let Some(c) = bounds.caps.get(v) {
                    sigma.insert(v.clone(), SubstVal::Caps(c.clone()));
                }
            }
            _ => {
                if let Some(t) = bounds.exact.get(v) {
                    sigma.insert(v.clone(), SubstVal::Type(t.clone()));
                }
            }
        }
    }
    (TriMatch::Yes, sigma)
}

pub(super) fn collect_named_vars(t: &Type, out: &mut Vec<Name>) {
    match t {
        Type::Var(Var::Named(n)) => out.push(n.clone()),
        Type::App(h, a) | Type::Fun(h, _, a) => {
            collect_named_vars(h, out);
            collect_named_vars(a, out);
        }
        Type::Eff(_, _, x)
        | Type::Ref(x)
        | Type::Captured(x, _)
        | Type::Bounded(x, _)
        | Type::Exists(_, _, x)
        | Type::OpenedExists(_, _, x) => collect_named_vars(x, out),
        Type::Tuple(ts) | Type::Dict(_, ts) => {
            for ty in ts.iter() {
                collect_named_vars(ty, out);
            }
        }
        Type::Record(f) => {
            for ty in f.fields.values() {
                collect_named_vars(ty, out);
            }
        }
        Type::Forall(s) => collect_named_vars(&s.body, out),
        _ => {}
    }
}

/// Checks whether every unbound variable in a quantified rule's premises is
/// FD-determined from the variables already bound by its head, instantiating
/// such FD-only premise variables with fresh metas.
pub(super) fn bind_fd_premise_vars(
    decls: &Decls,
    q: &QuantGiven,
    sigma: &mut TypeSubst,
    metas: &mut MetaEnv,
) -> bool {
    let mut premise_vars = Vec::new();
    for p in &q.premises {
        for a in &p.args {
            collect_named_vars(a, &mut premise_vars);
        }
    }
    let mut unbound: Vec<&Name> = Vec::new();
    for (v, _) in &q.vars {
        if premise_vars.contains(v) && !sigma.contains_key(v) {
            unbound.push(v);
        }
    }
    if unbound.is_empty() {
        return true;
    }
    let mut covered: HashSet<Name> = sigma.keys().cloned().collect();
    let rules = coverage_rules(decls, &q.premises);
    loop {
        let mut changed = false;
        for (from, to) in &rules {
            if from.iter().all(|v| covered.contains(v)) {
                for v in to {
                    if covered.insert(v.clone()) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    for v in unbound {
        if !covered.contains(v) {
            return false;
        }
        sigma.insert(v.clone(), SubstVal::Type(metas.fresh()));
    }
    true
}

fn coverage_rules(decls: &Decls, premises: &[Constraint]) -> Vec<(Vec<Name>, Vec<Name>)> {
    let mut rules = Vec::new();
    for p in premises {
        let Some(class) = decls.classes.get(&p.class) else {
            continue;
        };
        for fd in &class.fundeps {
            let mut from = Vec::new();
            for &i in &fd.from {
                if let Some(a) = p.args.get(i) {
                    collect_named_vars(a, &mut from);
                }
            }
            let mut to = Vec::new();
            for &j in &fd.to {
                if let Some(a) = p.args.get(j) {
                    collect_named_vars(a, &mut to);
                }
            }
            rules.push((from, to));
        }
    }
    rules
}
