//! Subsumption collapsing and `Unknown`-candidate conflict checks supporting
//! quantified/global functional-dependency analysis in the elaboration model.

use std::collections::HashSet;

use super::fundep::{FdCandidate, UnknownFrom};
use super::matching::{Dir, TriMatch, VarBounds, collect_match};
use super::meta::{collect_named_vars, rigid_eq};
use super::quantified::{QuantGiven, QuantStep};
use super::quantified_canon::EvidenceTrust;
use super::{
    Constraint, ContextConstraint, SubstVal, TypeSubst, expand_givens, serves, subst_type,
};
use crate::decls::{Decls, Fundep};
use crate::syntax::Name;
use crate::types::{Kind, Type, Var};

struct DirectFdTarget {
    outputs: Vec<Type>,
    unbound: HashSet<Name>,
    out_unbound: HashSet<Name>,
    premises: Vec<Constraint>,
}

pub(super) fn unknown_from_could_conflict(
    decls: &Decls,
    unknown_from: &[UnknownFrom<'_>],
    agreed: &FdCandidate<'_>,
    fd: &Fundep,
) -> bool {
    if agreed.has_unbound {
        return true;
    }
    unknown_from.iter().any(|u| {
        let (head, bound_vars): (&Constraint, &[(Name, Kind)]) = match u {
            UnknownFrom::Atomic(g) => (g, &[]),
            UnknownFrom::Quant(q) => (&q.head, &q.vars),
            UnknownFrom::Instance(inst) => (&inst.head, &inst.vars),
        };
        fd.to.iter().enumerate().any(|(k, &j)| {
            let Some(u_pat) = head.args.get(j) else {
                return true;
            };
            let mut u_vars = Vec::new();
            collect_named_vars(u_pat, &mut u_vars);
            if u_vars
                .iter()
                .any(|v| bound_vars.iter().any(|(b, _)| b == v))
            {
                return true;
            }
            rigid_eq(decls, u_pat, &agreed.outputs[k]) != TriMatch::Yes
        })
    })
}

pub(super) fn collapse_subsumed_quant_fd(
    decls: &Decls,
    quant_matched: &mut Vec<(usize, &QuantGiven, TypeSubst)>,
    fd: &Fundep,
) {
    if quant_matched.len() <= 1 {
        return;
    }
    if quant_matched
        .iter()
        .any(|(_, q, _)| q.trust != EvidenceTrust::Coherent)
    {
        return;
    }
    let direct_indices: Vec<usize> = quant_matched
        .iter()
        .enumerate()
        .filter_map(|(i, (_, q, _))| {
            (!q.steps.iter().any(|s| matches!(s, QuantStep::Super(_)))).then_some(i)
        })
        .collect();
    let [direct_idx] = direct_indices[..] else {
        return;
    };
    let (_, direct_q, direct_subst) = &quant_matched[direct_idx];
    let Some(direct_outputs) = fd_substituted_outputs(decls, &direct_q.head, direct_subst, fd)
    else {
        return;
    };
    let direct_unbound: HashSet<Name> = direct_q
        .vars
        .iter()
        .filter(|(v, _)| !direct_subst.contains_key(v))
        .map(|(v, _)| v.clone())
        .collect();
    let mut direct_out_vars = Vec::new();
    for o in &direct_outputs {
        collect_named_vars(o, &mut direct_out_vars);
    }
    let direct_out_unbound: HashSet<Name> = direct_out_vars
        .into_iter()
        .filter(|v| direct_unbound.contains(v))
        .collect();
    let direct_premises: Vec<Constraint> = direct_q
        .premises
        .iter()
        .map(|p| p.subst(decls, direct_subst))
        .collect();
    let target = DirectFdTarget {
        outputs: direct_outputs,
        unbound: direct_unbound,
        out_unbound: direct_out_unbound,
        premises: direct_premises,
    };

    let all_subsumed = quant_matched
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != direct_idx)
        .all(|(_, (_, other_q, other_subst))| {
            is_quant_fd_subsumed(decls, other_q, other_subst, fd, &target)
        });
    if all_subsumed {
        *quant_matched = vec![quant_matched.swap_remove(direct_idx)];
    }
}

fn fd_substituted_outputs(
    decls: &Decls,
    head: &Constraint,
    subst: &TypeSubst,
    fd: &Fundep,
) -> Option<Vec<Type>> {
    fd.to
        .iter()
        .map(|&j| head.args.get(j).map(|p| subst_type(decls, p, subst)))
        .collect()
}

fn is_quant_fd_subsumed(
    decls: &Decls,
    other_q: &QuantGiven,
    other_subst: &TypeSubst,
    fd: &Fundep,
    direct: &DirectFdTarget,
) -> bool {
    let Some(other_outputs) = fd_substituted_outputs(decls, &other_q.head, other_subst, fd) else {
        return false;
    };
    let other_unbound: HashSet<Name> = other_q
        .vars
        .iter()
        .filter(|(v, _)| !other_subst.contains_key(v))
        .map(|(v, _)| v.clone())
        .collect();
    let mut combined = other_subst.clone();
    if direct.unbound.is_empty() && other_unbound.is_empty() {
        if !other_outputs
            .iter()
            .zip(&direct.outputs)
            .all(|(o, d)| rigid_eq(decls, o, d) == TriMatch::Yes)
        {
            return false;
        }
    } else {
        let mut bounds = VarBounds::default();
        if !other_outputs.iter().zip(&direct.outputs).all(|(o, d)| {
            collect_match(decls, &other_unbound, o, d, Dir::Eq, &mut bounds) == TriMatch::Yes
        }) {
            return false;
        }
        let mut seen_targets = HashSet::new();
        for (v, target) in &bounds.exact {
            let Type::Var(Var::Named(dv)) = target else {
                return false;
            };
            if !direct.unbound.contains(dv) || !seen_targets.insert(dv.clone()) {
                return false;
            }
            combined.insert(v.clone(), SubstVal::Type(target.clone()));
        }
        if seen_targets != direct.out_unbound {
            return false;
        }
    }
    let other_givens: Vec<(Name, ContextConstraint)> = other_q
        .premises
        .iter()
        .enumerate()
        .map(|(idx, p)| {
            (
                Name::from(format!("$p{idx}")),
                ContextConstraint::Atomic(p.subst(decls, &combined)),
            )
        })
        .collect();
    let closed = expand_givens(decls, &other_givens);
    direct
        .premises
        .iter()
        .all(|dp| closed.atomic.iter().any(|(_, c)| serves(decls, dp, c)))
}
