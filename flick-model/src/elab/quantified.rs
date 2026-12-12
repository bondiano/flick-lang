//! Quantified superclass expansion and α-canonicalization for the elaboration model.

use std::collections::{HashMap, HashSet};

use super::{Constraint, SubstVal, TypeSubst, subst_type};
use crate::decls::Decls;
use crate::syntax::{Name, Term};
use crate::types::{Caps, Kind, Row, Scheme, Stage, Type, Var};
use crate::variance::occurs;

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
}

fn split_quant_body(mut cur: &Type) -> Option<(Vec<Constraint>, Constraint)> {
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
/// `Functor (t m)`, plus any nested quantified superclasses).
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
        let avoid: HashSet<Name> = q.vars.iter().map(|(v, _)| v.clone()).collect();
        for (slot_idx, sup_ty) in class.supers.iter().enumerate() {
            let Some(slot) = class.super_slot(slot_idx) else {
                continue;
            };
            let field = Name::from(format!("${slot}"));
            if let Type::Forall(scheme) = sup_ty {
                if let Some((inner_vars, inner_premises, inner_head)) =
                    subst_quant_scheme(decls, scheme, &sigma, &avoid)
                {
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
                        quant.push(QuantGiven {
                            vars,
                            premises,
                            head: inner_head,
                            base: q.base.clone(),
                            steps,
                            canonical,
                        });
                    }
                }
                continue;
            }
            let Some(sup_head) = Constraint::from_dict_type(&subst_type(decls, sup_ty, &sigma))
            else {
                continue;
            };
            let canonical = canonical_quant(decls, &q.vars, &q.premises, &sup_head);
            if !quant.iter().any(|existing| existing.canonical == canonical) {
                let mut steps = q.steps.clone();
                steps.push(QuantStep::Super(field));
                quant.push(QuantGiven {
                    vars: q.vars.clone(),
                    premises: q.premises.clone(),
                    head: sup_head,
                    base: q.base.clone(),
                    steps,
                    canonical,
                });
            }
        }
    }
}
