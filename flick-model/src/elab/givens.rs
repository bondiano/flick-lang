//! Superclass closure (`Clo`) over atomic and quantified givens in the
//! B1/K1' elaboration model.

use std::collections::HashSet;
use std::rc::Rc;

use super::quantified::{
    QuantGiven, QuantStep, collect_constraint_vars, expand_quant_givens, record_quant_given,
    subst_quant_scheme,
};
use super::quantified_canon::{EvidenceTrust, same_evidence_term};
use super::{Constraint, ContextConstraint, SubstVal, TypeSubst, subst_type};
use crate::decls::Decls;
use crate::syntax::{Name, Path, Term};
use crate::types::Type;

pub(super) struct ClosedGivens {
    pub(super) atomic: Vec<(Term, Constraint)>,
    pub(super) quant: Vec<QuantGiven>,
}

/// Transitive superclass closure `Clo` of coherent given constraints.
pub(super) fn expand_givens(decls: &Decls, givens: &[(Name, ContextConstraint)]) -> ClosedGivens {
    let trusted: Vec<(Name, ContextConstraint, EvidenceTrust)> = givens
        .iter()
        .map(|(n, c)| (n.clone(), c.clone(), EvidenceTrust::Coherent))
        .collect();
    expand_givens_with_trust(decls, &trusted)
}

/// Transitive superclass closure `Clo` distinguishing coherent vs explicit
/// first-class dictionary assumptions.
pub(super) fn expand_givens_with_trust(
    decls: &Decls,
    givens: &[(Name, ContextConstraint, EvidenceTrust)],
) -> ClosedGivens {
    let mut atomic: Vec<(Term, Constraint, EvidenceTrust)> = Vec::new();
    let mut quant: Vec<QuantGiven> = Vec::new();
    for (x, g, trust) in givens {
        match g {
            ContextConstraint::Atomic(c) => {
                atomic.push((Term::Var(x.clone()), c.clone(), *trust));
            }
            ContextConstraint::Quant(q) => {
                let raw_steps = if q.premises.is_empty() {
                    Vec::new()
                } else {
                    vec![QuantStep::Apply((0..q.premises.len()).collect())]
                };
                record_quant_given(
                    decls,
                    &mut quant,
                    q.vars.clone(),
                    &q.premises,
                    q.head.clone(),
                    Term::Var(x.clone()),
                    &raw_steps,
                    *trust,
                    &[],
                );
            }
        }
    }
    expand_closure_with_trust(decls, atomic, quant)
}

pub(super) fn expand_closure(
    decls: &Decls,
    atomic: Vec<(Term, Constraint)>,
    quant: Vec<QuantGiven>,
) -> ClosedGivens {
    let trusted = atomic
        .into_iter()
        .map(|(t, c)| (t, c, EvidenceTrust::Coherent))
        .collect();
    expand_closure_with_trust(decls, trusted, quant)
}

fn expand_closure_with_trust(
    decls: &Decls,
    atomic: Vec<(Term, Constraint, EvidenceTrust)>,
    mut quant: Vec<QuantGiven>,
) -> ClosedGivens {
    let mut atomic_paths: Vec<(Term, Constraint, Vec<Path>, EvidenceTrust)> = atomic
        .into_iter()
        .map(|(term, c, trust)| {
            let cls = c.class.clone();
            (term, c, vec![cls], trust)
        })
        .collect();
    let mut out_atomic: Vec<(Term, Constraint)> = Vec::new();
    let mut i = 0;
    while i < atomic_paths.len() {
        let (term, c, path, trust) = atomic_paths[i].clone();
        i += 1;
        if !out_atomic.iter().any(|(_, existing)| existing == &c) {
            out_atomic.push((term.clone(), c.clone()));
        }
        let Some(class) = decls.classes.get(&c.class) else {
            continue;
        };
        if class.params.len() != c.args.len() {
            continue;
        }
        let sigma: TypeSubst = class
            .params
            .iter()
            .zip(&c.args)
            .map(|(p, a)| (p.clone(), SubstVal::Type(a.clone())))
            .collect();
        let mut avoid = HashSet::new();
        collect_constraint_vars(&c, &mut avoid);
        for (slot_idx, sup_ty) in class.supers.iter().enumerate() {
            let Some(slot) = class.super_slot(slot_idx) else {
                continue;
            };
            let field = Name::from(format!("${slot}"));
            let proj = Term::Field(Rc::new(term.clone()), field);
            if let Type::Forall(scheme) = sup_ty {
                if let Some((vars, premises, head)) =
                    subst_quant_scheme(decls, scheme, &sigma, &avoid)
                {
                    if path.contains(&head.class) {
                        continue;
                    }
                    let raw_steps = if premises.is_empty() {
                        Vec::new()
                    } else {
                        vec![QuantStep::Apply((0..premises.len()).collect())]
                    };
                    record_quant_given(
                        decls, &mut quant, vars, &premises, head, proj, &raw_steps, trust, &path,
                    );
                }
                continue;
            }
            let Some(sup_c) = Constraint::from_dict_type(&subst_type(decls, sup_ty, &sigma)) else {
                continue;
            };
            if path.contains(&sup_c.class) {
                continue;
            }
            let already_queued = match trust {
                EvidenceTrust::Coherent => atomic_paths
                    .iter()
                    .any(|(_, existing, _, t)| *t == EvidenceTrust::Coherent && existing == &sup_c),
                EvidenceTrust::Explicit => {
                    atomic_paths.iter().any(|(existing_t, existing, _, _)| {
                        existing == &sup_c && same_evidence_term(existing_t, &proj)
                    })
                }
            };
            if !already_queued {
                let mut next_path = path.clone();
                next_path.push(sup_c.class.clone());
                atomic_paths.push((proj, sup_c, next_path, trust));
            }
        }
    }

    expand_quant_givens(decls, &mut quant);
    ClosedGivens {
        atomic: out_atomic,
        quant,
    }
}
