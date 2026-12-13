//! Superclass closure (`Clo`) over atomic and quantified givens in the
//! B1/K1' elaboration model.

use std::collections::HashSet;
use std::rc::Rc;

use super::quantified::{
    QuantGiven, QuantStep, canonical_quant, collect_constraint_vars, expand_quant_givens,
    subst_quant_scheme,
};
use super::{Constraint, ContextConstraint, SubstVal, TypeSubst, subst_type};
use crate::decls::Decls;
use crate::syntax::{Name, Path, Term};
use crate::types::Type;

pub(super) struct ClosedGivens {
    pub(super) atomic: Vec<(Term, Constraint)>,
    pub(super) quant: Vec<QuantGiven>,
}

/// Transitive superclass closure `Clo` of the given constraints, including
/// direct quantified givens, quantified superclasses, and their transitive
/// superclasses, with a superclass-path cycle guard matching `flick-core`.
pub(super) fn expand_givens(decls: &Decls, givens: &[(Name, ContextConstraint)]) -> ClosedGivens {
    let mut atomic: Vec<(Term, Constraint)> = Vec::new();
    let mut quant: Vec<QuantGiven> = Vec::new();
    for (x, g) in givens {
        match g {
            ContextConstraint::Atomic(c) => atomic.push((Term::Var(x.clone()), c.clone())),
            ContextConstraint::Quant(q) => {
                let canonical = canonical_quant(decls, &q.vars, &q.premises, &q.head);
                if !quant.iter().any(|existing| existing.canonical == canonical) {
                    let steps = if q.premises.is_empty() {
                        Vec::new()
                    } else {
                        vec![QuantStep::Apply((0..q.premises.len()).collect())]
                    };
                    quant.push(QuantGiven {
                        vars: q.vars.clone(),
                        premises: q.premises.clone(),
                        head: q.head.clone(),
                        base: Term::Var(x.clone()),
                        steps,
                        canonical,
                        visited_classes: vec![q.head.class.clone()],
                    });
                }
            }
        }
    }
    expand_closure(decls, atomic, quant)
}

pub(super) fn expand_closure(
    decls: &Decls,
    atomic: Vec<(Term, Constraint)>,
    mut quant: Vec<QuantGiven>,
) -> ClosedGivens {
    let mut atomic_paths: Vec<(Term, Constraint, Vec<Path>)> = atomic
        .into_iter()
        .map(|(term, c)| {
            let cls = c.class.clone();
            (term, c, vec![cls])
        })
        .collect();
    let mut i = 0;
    while i < atomic_paths.len() {
        let (term, c, path) = atomic_paths[i].clone();
        i += 1;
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
                    let canonical = canonical_quant(decls, &vars, &premises, &head);
                    if !quant.iter().any(|existing| existing.canonical == canonical) {
                        let steps = if premises.is_empty() {
                            Vec::new()
                        } else {
                            vec![QuantStep::Apply((0..premises.len()).collect())]
                        };
                        let mut visited_classes = path.clone();
                        visited_classes.push(head.class.clone());
                        quant.push(QuantGiven {
                            vars,
                            premises,
                            head,
                            base: proj,
                            steps,
                            canonical,
                            visited_classes,
                        });
                    }
                }
                continue;
            }
            let Some(sup_c) = Constraint::from_dict_type(&subst_type(decls, sup_ty, &sigma)) else {
                continue;
            };
            if path.contains(&sup_c.class) {
                continue;
            }
            if !atomic_paths
                .iter()
                .any(|(_, existing, _)| existing == &sup_c)
            {
                let mut next_path = path.clone();
                next_path.push(sup_c.class.clone());
                atomic_paths.push((proj, sup_c, next_path));
            }
        }
    }

    expand_quant_givens(decls, &mut quant);
    let atomic = atomic_paths
        .into_iter()
        .map(|(term, c, _)| (term, c))
        .collect();
    ClosedGivens { atomic, quant }
}
