//! Quantified superclass expansion, substitution, and coherence checks
//! for the elaboration model (`Formal/Elab/Quant/{Syntax,Alpha,Hyp,Coherence}.lean`).

use std::collections::HashSet;
use std::rc::Rc;

use super::quantified_canon::{
    EvidenceTrust, QuantObligation, canonicalize_quant_rule, collect_free_vars, insert_quant_given,
    remap_quant_steps,
};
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
        let (premises, head) = split_quant_body(&scheme.body)?;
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

pub(super) type QuantParts = (Vec<(Name, Kind)>, Vec<Constraint>, Constraint);

/// A quantified superclass given `∀vars. premises ⇒ head` obtained from
/// expanding the given constraints.
#[derive(Clone, Debug)]
pub(super) struct QuantGiven {
    pub vars: Vec<(Name, Kind)>,
    /// Premises in canonical obligation order; [`QuantStep::Apply`] indices
    /// address this slice in the callee's original slot ABI order.
    pub premises: Vec<Constraint>,
    pub head: Constraint,
    pub base: Term,
    pub steps: Vec<QuantStep>,
    /// Maps canonical premise slot `i` -> written premise index.
    pub premise_perm: Vec<usize>,
    /// Capture-avoiding alpha-normalized logical obligation.
    pub obligation: QuantObligation,
    /// Coherence trust classification of `base`.
    pub trust: EvidenceTrust,
    /// Superclass path already traversed to reach `head.class` (cycle guard).
    pub visited_classes: Vec<Path>,
}

/// The premises and head of a quantified dictionary type; a premise that is
/// itself quantified is carried by [`Constraint::quantified_premise`].
/// Structural coherence checks live in `quantified_check`.
pub(super) fn split_quant_body(mut cur: &Type) -> Option<(Vec<Constraint>, Constraint)> {
    let mut premises = Vec::new();
    while let Type::Fun(param, Stage::Pure, rest) = cur {
        let premise = Constraint::from_dict_type(param).or_else(|| {
            QuantConstraint::from_dict_type(param).map(|q| Constraint::quantified_premise(&q))
        })?;
        premises.push(premise);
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
                || r.less
                    .iter()
                    .any(|(rv, _)| matches!(rv, Var::Named(n) if n == v))
                || r.elems.values().any(|ts| ts.iter().any(|t| occurs(v, t)))
        }
        SubstVal::Caps(c) => {
            c.atoms.iter().any(|a| matches!(a, Var::Named(n) if n == v))
                || c.vars.iter().any(|a| matches!(a, Var::Named(n) if n == v))
        }
    })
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
) -> Option<QuantParts> {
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

#[allow(clippy::too_many_arguments)]
pub(super) fn record_quant_given(
    decls: &Decls,
    quant: &mut Vec<QuantGiven>,
    vars: Vec<(Name, Kind)>,
    premises: &[Constraint],
    head: Constraint,
    base: Term,
    raw_steps: &[QuantStep],
    trust: EvidenceTrust,
    parent_visited: &[Path],
) {
    let canon = canonicalize_quant_rule(decls, &vars, premises, &head);
    let canon_premises = canon
        .canon_to_orig
        .iter()
        .map(|&idx| premises[idx].clone())
        .collect();
    let steps = remap_quant_steps(raw_steps, &canon.orig_to_canon);
    let mut visited_classes = parent_visited.to_vec();
    visited_classes.push(head.class.clone());
    insert_quant_given(
        quant,
        QuantGiven {
            vars,
            premises: canon_premises,
            head,
            base,
            steps,
            premise_perm: canon.canon_to_orig,
            obligation: canon.obligation,
            trust,
            visited_classes,
        },
    );
}

/// Transitively expands superclasses of quantified heads with hygienic
/// canonicalization, premise ABI remapping, and coherence-gated deduplication
/// matching `flick-core`'s closure.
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
                    let mut combined_premises = q.premises.clone();
                    combined_premises.extend(inner_premises);
                    let mut combined_steps = q.steps.clone();
                    combined_steps.push(QuantStep::Super(field));
                    if combined_premises.len() > start {
                        combined_steps
                            .push(QuantStep::Apply((start..combined_premises.len()).collect()));
                    }
                    record_quant_given(
                        decls,
                        quant,
                        vars,
                        &combined_premises,
                        inner_head,
                        q.base.clone(),
                        &combined_steps,
                        q.trust,
                        &q.visited_classes,
                    );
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
            let mut combined_steps = q.steps.clone();
            combined_steps.push(QuantStep::Super(field));
            record_quant_given(
                decls,
                quant,
                q.vars.clone(),
                &q.premises,
                sup_head,
                q.base.clone(),
                &combined_steps,
                q.trust,
                &q.visited_classes,
            );
        }
    }
}

/// A single direct coherent quantified constraint subsumes derived coherent
/// superclass projections whose instantiated premises entail its premises.
pub(super) fn collapse_subsumed_quant_matches(
    decls: &Decls,
    quant_matches: &mut Vec<(&QuantGiven, TypeSubst)>,
) {
    if quant_matches.len() <= 1 {
        return;
    }
    if quant_matches
        .iter()
        .any(|(q, _)| q.trust != EvidenceTrust::Coherent)
    {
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
