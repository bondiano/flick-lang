//! Quantified superclass expansion, α-canonicalization, and coherence checks
//! for the elaboration model (`Formal/Elab/Quant/{Syntax,Alpha,Hyp,Coherence}.lean`).

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::sub::strip_outer_caps;
use super::{Constraint, SubstVal, TypeSubst, expand_givens, serves, subst_type};
use crate::decls::Decls;
use crate::syntax::{Name, Path, Term};
use crate::types::{Caps, Kind, Row, Scheme, Stage, Type, Var};
use crate::variance::occurs;

/// A quantified constraint `∀vars. premises ⇒ head`, corresponding to dictionary
/// function type `Type::Forall(∀vars. D_{premises} →P D_head)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantConstraint {
    pub vars: Vec<(Name, Kind)>,
    pub premises: Vec<Constraint>,
    pub head: Constraint,
}

impl QuantConstraint {
    pub fn new(vars: Vec<(Name, Kind)>, premises: Vec<Constraint>, head: Constraint) -> Self {
        Self {
            vars,
            premises,
            head,
        }
    }

    pub fn to_dict_type(&self) -> Type {
        let mut body = self.head.to_dict_type();
        for p in self.premises.iter().rev() {
            body = Type::fun(p.to_dict_type(), Stage::Pure, body);
        }
        Type::Forall(Rc::new(Scheme::new(self.vars.clone(), body)))
    }

    pub fn from_dict_type(t: &Type) -> Option<Self> {
        let Type::Forall(scheme) = strip_outer_caps(t) else {
            return None;
        };
        let mut premises = Vec::new();
        let mut cur = &scheme.body;
        while let Type::Fun(param, Stage::Pure, rest) = cur {
            premises.push(Constraint::from_dict_type(param)?);
            cur = rest;
        }
        let head = Constraint::from_dict_type(cur)?;
        Some(Self {
            vars: scheme.vars.clone(),
            premises,
            head,
        })
    }

    #[must_use]
    pub fn subst(&self, decls: &Decls, sigma: &TypeSubst) -> Self {
        let scheme = Scheme::new(
            self.vars.clone(),
            self.premises
                .iter()
                .rev()
                .fold(self.head.to_dict_type(), |acc, p| {
                    Type::fun(p.to_dict_type(), Stage::Pure, acc)
                }),
        );
        let avoid = HashSet::new();
        let (vars, premises, head) =
            subst_quant_scheme(decls, &scheme, sigma, &avoid).expect("quantified constraint subst");
        Self {
            vars,
            premises,
            head,
        }
    }
}

/// An atomic or quantified constraint occurring in an instance context,
/// given list, or entailment query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContextConstraint {
    Atomic(Constraint),
    Quant(QuantConstraint),
}

impl ContextConstraint {
    pub fn from_dict_type(t: &Type) -> Option<Self> {
        if let Some(c) = Constraint::from_dict_type(t) {
            Some(Self::Atomic(c))
        } else {
            QuantConstraint::from_dict_type(t).map(Self::Quant)
        }
    }

    pub fn to_dict_type(&self) -> Type {
        match self {
            Self::Atomic(c) => c.to_dict_type(),
            Self::Quant(q) => q.to_dict_type(),
        }
    }

    #[must_use]
    pub fn subst(&self, decls: &Decls, sigma: &TypeSubst) -> Self {
        match self {
            Self::Atomic(c) => Self::Atomic(c.subst(decls, sigma)),
            Self::Quant(q) => Self::Quant(q.subst(decls, sigma)),
        }
    }
}

/// A step constructing a dictionary from a quantified superclass slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum QuantStep {
    /// Apply the quantified superclass lambda to solved premise dictionaries at these indices.
    Apply(Vec<usize>),
    /// Project superclass slot `$slot` from the resulting dictionary.
    Super(Name),
}

pub(super) type QuantCanonical = (Vec<(Name, Kind)>, Vec<Constraint>, Constraint);

/// A quantified superclass given `∀vars. premises ⇒ head` obtained from
/// expanding the given constraints.
#[derive(Clone, Debug)]
pub(super) struct QuantGiven {
    pub vars: Vec<(Name, Kind)>,
    pub premises: Vec<Constraint>,
    pub head: Constraint,
    pub base: Term,
    pub steps: Vec<QuantStep>,
    pub canonical: QuantCanonical,
    /// Superclass path already traversed to reach `head.class` (cycle guard).
    pub visited_classes: Vec<Path>,
}

/// Structural coherence checks live in `quantified_check`.
pub(super) fn split_quant_body(mut cur: &Type) -> Option<(Vec<Constraint>, Constraint)> {
    let mut premises = Vec::new();
    while let Type::Fun(param, Stage::Pure, rest) = cur {
        premises.push(Constraint::from_dict_type(param)?);
        cur = rest;
    }
    let head = Constraint::from_dict_type(cur)?;
    Some((premises, head))
}

fn occurs_in_subst(v: &Name, sigma: &TypeSubst) -> bool {
    sigma.values().any(|val| match val {
        SubstVal::Type(t) => occurs(v, t),
        SubstVal::Row(r) => {
            r.vars
                .iter()
                .any(|rv| matches!(rv, Var::Named(n) if n == v))
                || r.elems.values().any(|ts| ts.iter().any(|t| occurs(v, t)))
        }
        SubstVal::Caps(c) => {
            c.atoms.iter().any(|a| matches!(a, Var::Named(n) if n == v))
                || c.vars.iter().any(|a| matches!(a, Var::Named(n) if n == v))
        }
    })
}

/// Collects every named type/row/capture variable appearing free in `t`.
fn collect_free_vars(t: &Type, bound: &HashSet<Name>, out: &mut HashSet<Name>) {
    match t {
        Type::Var(Var::Named(n)) => {
            if !bound.contains(n) {
                out.insert(n.clone());
            }
        }
        Type::App(h, a) | Type::Fun(h, _, a) => {
            collect_free_vars(h, bound, out);
            collect_free_vars(a, bound, out);
        }
        Type::Eff(s, e, x) => {
            collect_row_vars(s, bound, out);
            collect_row_vars(e, bound, out);
            collect_free_vars(x, bound, out);
        }
        Type::Ref(x) | Type::Exists(_, _, x) | Type::OpenedExists(_, _, x) => {
            collect_free_vars(x, bound, out);
        }
        Type::Captured(x, c) | Type::Bounded(x, c) => {
            collect_free_vars(x, bound, out);
            collect_caps_vars(c, bound, out);
        }
        Type::Record(f) => {
            for ty in f.fields.values() {
                collect_free_vars(ty, bound, out);
            }
        }
        Type::Tuple(ts) | Type::Dict(_, ts) => {
            for ty in ts.iter() {
                collect_free_vars(ty, bound, out);
            }
        }
        Type::Stuck(f, ts) => {
            for ty in f.env().iter().chain(ts.iter()) {
                collect_free_vars(ty, bound, out);
            }
        }
        Type::Forall(s) => {
            let mut inner = bound.clone();
            for (v, _) in &s.vars {
                inner.insert(v.clone());
            }
            collect_free_vars(&s.body, &inner, out);
        }
        _ => {}
    }
}

fn collect_row_vars(r: &Row, bound: &HashSet<Name>, out: &mut HashSet<Name>) {
    for v in &r.vars {
        if let Var::Named(n) = v
            && !bound.contains(n)
        {
            out.insert(n.clone());
        }
    }
    for ts in r.elems.values() {
        for t in ts.iter() {
            collect_free_vars(t, bound, out);
        }
    }
}

fn collect_caps_vars(c: &Caps, bound: &HashSet<Name>, out: &mut HashSet<Name>) {
    for v in c.atoms.iter().chain(c.vars.iter()) {
        if let Var::Named(n) = v
            && !bound.contains(n)
        {
            out.insert(n.clone());
        }
    }
}

pub(super) fn collect_constraint_vars(c: &Constraint, out: &mut HashSet<Name>) {
    let empty = HashSet::new();
    for a in &c.args {
        collect_free_vars(a, &empty, out);
    }
}

pub(super) fn subst_quant_scheme(
    decls: &Decls,
    scheme: &Scheme,
    sigma: &TypeSubst,
    avoid: &HashSet<Name>,
) -> Option<QuantCanonical> {
    let mut inner = sigma.clone();
    for (v, _) in &scheme.vars {
        inner.remove(v);
    }
    let mut rename = TypeSubst::new();
    let mut vars = Vec::with_capacity(scheme.vars.len());
    let mut used: HashSet<Name> = avoid.clone();
    used.extend(scheme.vars.iter().map(|(v, _)| v.clone()));
    let mut fresh_idx = 0usize;
    for (v, k) in &scheme.vars {
        if avoid.contains(v) || occurs_in_subst(v, &inner) {
            let fresh = loop {
                let cand: Name = format!("{v}$e{fresh_idx}").into();
                fresh_idx += 1;
                if !used.contains(&cand)
                    && !occurs_in_subst(&cand, &inner)
                    && !occurs(&cand, &scheme.body)
                {
                    break cand;
                }
            };
            used.insert(fresh.clone());
            let val = match k {
                Kind::Services | Kind::Errors => SubstVal::Row(Row::var(Var::Named(fresh.clone()))),
                Kind::Captures => SubstVal::Caps(Caps::var(Var::Named(fresh.clone()))),
                _ => SubstVal::Type(Type::Var(Var::Named(fresh.clone()))),
            };
            rename.insert(v.clone(), val);
            vars.push((fresh, k.clone()));
        } else {
            vars.push((v.clone(), k.clone()));
        }
    }
    let renamed = if rename.is_empty() {
        scheme.body.clone()
    } else {
        subst_type(decls, &scheme.body, &rename)
    };
    let substituted = subst_type(decls, &renamed, &inner);
    let (premises, head) = split_quant_body(&substituted)?;
    Some((vars, premises, head))
}

fn collect_var_order(t: &Type, bound: &HashSet<Name>, order: &mut Vec<Name>) {
    match t {
        Type::Var(Var::Named(n)) => {
            if bound.contains(n) && !order.contains(n) {
                order.push(n.clone());
            }
        }
        Type::App(h, a) | Type::Fun(h, _, a) => {
            collect_var_order(h, bound, order);
            collect_var_order(a, bound, order);
        }
        Type::Eff(_, _, x)
        | Type::Ref(x)
        | Type::Captured(x, _)
        | Type::Bounded(x, _)
        | Type::Exists(_, _, x)
        | Type::OpenedExists(_, _, x) => collect_var_order(x, bound, order),
        Type::Record(f) => {
            for ty in f.fields.values() {
                collect_var_order(ty, bound, order);
            }
        }
        Type::Tuple(ts) | Type::Dict(_, ts) => {
            for ty in ts.iter() {
                collect_var_order(ty, bound, order);
            }
        }
        Type::Stuck(f, ts) => {
            for ty in f.env().iter().chain(ts.iter()) {
                collect_var_order(ty, bound, order);
            }
        }
        Type::Forall(s) => {
            let mut inner = bound.clone();
            for (v, _) in &s.vars {
                inner.remove(v);
            }
            collect_var_order(&s.body, &inner, order);
        }
        _ => {}
    }
}

pub(super) fn canonical_quant(
    decls: &Decls,
    vars: &[(Name, Kind)],
    premises: &[Constraint],
    head: &Constraint,
) -> QuantCanonical {
    let bound: HashSet<Name> = vars.iter().map(|(v, _)| v.clone()).collect();
    let kind_of: HashMap<Name, Kind> = vars.iter().cloned().collect();
    let mut order = Vec::new();
    for a in &head.args {
        collect_var_order(a, &bound, &mut order);
    }
    for p in premises {
        for a in &p.args {
            collect_var_order(a, &bound, &mut order);
        }
    }
    for (v, _) in vars {
        if !order.contains(v) {
            order.push(v.clone());
        }
    }
    let mut sigma = TypeSubst::new();
    let mut norm_vars = Vec::with_capacity(order.len());
    for (i, v) in order.into_iter().enumerate() {
        let k = kind_of.get(&v).cloned().unwrap_or(Kind::Type);
        let canon: Name = format!("$q{i}").into();
        let val = match &k {
            Kind::Services | Kind::Errors => SubstVal::Row(Row::var(Var::Named(canon.clone()))),
            Kind::Captures => SubstVal::Caps(Caps::var(Var::Named(canon.clone()))),
            _ => SubstVal::Type(Type::Var(Var::Named(canon.clone()))),
        };
        sigma.insert(v, val);
        norm_vars.push((canon, k));
    }
    let norm_premises = premises.iter().map(|p| p.subst(decls, &sigma)).collect();
    let norm_head = head.subst(decls, &sigma);
    (norm_vars, norm_premises, norm_head)
}

/// Transitively expands superclasses of quantified heads (e.g.
/// `forall m. Monad m => Monad (t m)` yields `Applicative (t m)` and
/// `Functor (t m)`, plus any quantified-to-quantified superclasses),
/// with hygienic binder freshening across all free variables and a
/// superclass-path cycle guard matching `flick-core`'s closure.
pub(super) fn expand_quant_givens(decls: &Decls, quant: &mut Vec<QuantGiven>) {
    let mut qi = 0;
    while qi < quant.len() {
        let q = quant[qi].clone();
        qi += 1;
        let Some(class) = decls.classes.get(&q.head.class) else {
            continue;
        };
        if class.params.len() != q.head.args.len() {
            continue;
        }
        let sigma: TypeSubst = class
            .params
            .iter()
            .zip(&q.head.args)
            .map(|(p, a)| (p.clone(), SubstVal::Type(a.clone())))
            .collect();
        // Avoid capturing any binder already in `q.vars` OR any free variable in
        // `q.premises` / `q.head` (mirrors `flick-core`'s `freshen_quant_vars`).
        let mut avoid: HashSet<Name> = q.vars.iter().map(|(v, _)| v.clone()).collect();
        for p in &q.premises {
            collect_constraint_vars(p, &mut avoid);
        }
        collect_constraint_vars(&q.head, &mut avoid);
        for (slot_idx, sup_ty) in class.supers.iter().enumerate() {
            let Some(slot) = class.super_slot(slot_idx) else {
                continue;
            };
            let field = Name::from(format!("${slot}"));
            if let Type::Forall(scheme) = sup_ty {
                if let Some((inner_vars, inner_premises, inner_head)) =
                    subst_quant_scheme(decls, scheme, &sigma, &avoid)
                {
                    if q.visited_classes.contains(&inner_head.class) {
                        continue;
                    }
                    let mut vars = q.vars.clone();
                    vars.extend(inner_vars);
                    let start = q.premises.len();
                    let mut premises = q.premises.clone();
                    premises.extend(inner_premises);
                    let canonical = canonical_quant(decls, &vars, &premises, &inner_head);
                    if !quant.iter().any(|existing| existing.canonical == canonical) {
                        let mut steps = q.steps.clone();
                        steps.push(QuantStep::Super(field));
                        if premises.len() > start {
                            steps.push(QuantStep::Apply((start..premises.len()).collect()));
                        }
                        let mut visited_classes = q.visited_classes.clone();
                        visited_classes.push(inner_head.class.clone());
                        quant.push(QuantGiven {
                            vars,
                            premises,
                            head: inner_head,
                            base: q.base.clone(),
                            steps,
                            canonical,
                            visited_classes,
                        });
                    }
                }
                continue;
            }
            let Some(sup_head) = Constraint::from_dict_type(&subst_type(decls, sup_ty, &sigma))
            else {
                continue;
            };
            if q.visited_classes.contains(&sup_head.class) {
                continue;
            }
            let canonical = canonical_quant(decls, &q.vars, &q.premises, &sup_head);
            if !quant.iter().any(|existing| existing.canonical == canonical) {
                let mut steps = q.steps.clone();
                steps.push(QuantStep::Super(field));
                let mut visited_classes = q.visited_classes.clone();
                visited_classes.push(sup_head.class.clone());
                quant.push(QuantGiven {
                    vars: q.vars.clone(),
                    premises: q.premises.clone(),
                    head: sup_head,
                    base: q.base.clone(),
                    steps,
                    canonical,
                    visited_classes,
                });
            }
        }
    }
}

/// A single direct quantified constraint subsumes derived superclass
/// projections whose instantiated premises entail its premises.
pub(super) fn collapse_subsumed_quant_matches(
    decls: &Decls,
    quant_matches: &mut Vec<(&QuantGiven, TypeSubst)>,
) {
    if quant_matches.len() <= 1 {
        return;
    }
    let direct_indices: Vec<usize> = quant_matches
        .iter()
        .enumerate()
        .filter_map(|(i, (q, _))| {
            (!q.steps.iter().any(|s| matches!(s, QuantStep::Super(_)))).then_some(i)
        })
        .collect();
    let [direct_idx] = direct_indices[..] else {
        return;
    };
    let (direct_q, direct_sigma) = &quant_matches[direct_idx];
    let direct_premises: Vec<Constraint> = direct_q
        .premises
        .iter()
        .map(|p| p.subst(decls, direct_sigma))
        .collect();
    let all_subsumed = quant_matches
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != direct_idx)
        .all(|(_, (other_q, other_sigma))| {
            let other_givens: Vec<(Name, ContextConstraint)> = other_q
                .premises
                .iter()
                .enumerate()
                .map(|(idx, p)| {
                    (
                        Name::from(format!("$p{idx}")),
                        ContextConstraint::Atomic(p.subst(decls, other_sigma)),
                    )
                })
                .collect();
            let closed = expand_givens(decls, &other_givens);
            direct_premises
                .iter()
                .all(|dp| closed.atomic.iter().any(|(_, c)| serves(decls, dp, c)))
        });
    if all_subsumed {
        *quant_matches = vec![quant_matches.swap_remove(direct_idx)];
    }
}
