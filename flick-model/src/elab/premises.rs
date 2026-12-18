//! Quantified-goal entailment and fixpoint premise/context discharging for the
//! B1/K1' elaboration model.

use std::rc::Rc;

use super::givens::{ClosedGivens, expand_closure};
use super::meta::{MetaEnv, bind_fd_premise_vars};
use super::quantified::{QuantGiven, QuantStep, record_quant_given};
use super::quantified_canon::EvidenceTrust;
use super::{
    Constraint, ContextConstraint, ElabError, InstanceDecl, MAX_ENTAIL_DEPTH, QuantConstraint,
    TypeSubst, entail_goal, entail_inner,
};
use crate::decls::Decls;
use crate::syntax::{Name, Term};

#[derive(Clone, Copy)]
pub(super) struct EntailCx<'a> {
    pub(super) decls: &'a Decls,
    pub(super) givens: &'a ClosedGivens,
    pub(super) instances: &'a [InstanceDecl],
}

pub(super) fn entail_quant(
    decls: &Decls,
    givens: &ClosedGivens,
    instances: &[InstanceDecl],
    q: &QuantConstraint,
    metas: &mut MetaEnv,
    depth: usize,
) -> Result<Term, ElabError> {
    if depth >= MAX_ENTAIL_DEPTH {
        return Err(ElabError::DepthLimit(q.head.clone()));
    }
    let mut atomic = givens.atomic.clone();
    let mut quant = givens.quant.clone();
    let mut params = Vec::with_capacity(q.premises.len());
    for (idx, p) in q.premises.iter().enumerate() {
        let param = Name::from(format!("$q{depth}_{idx}"));
        params.push(param.clone());
        let p = metas.resolve_constraint(p);
        // a rank-2 premise is assumed as a quantified given of the body
        if let Some(inner) = p.as_quantified_premise() {
            let steps = if inner.premises.is_empty() {
                Vec::new()
            } else {
                vec![QuantStep::Apply((0..inner.premises.len()).collect())]
            };
            record_quant_given(
                decls,
                &mut quant,
                inner.vars,
                &inner.premises,
                inner.head,
                Term::Var(param),
                &steps,
                EvidenceTrust::Coherent,
                &[],
            );
        } else {
            atomic.push((Term::Var(param), p));
        }
    }
    let extended = expand_closure(decls, atomic, quant);
    let head = metas.resolve_constraint(&q.head);
    let body = entail_inner(decls, &extended, instances, &head, metas, depth + 1)?;
    Ok(params
        .into_iter()
        .rev()
        .fold(body, |acc, p| Term::lam(&p, acc)))
}

pub(super) fn entail_quant_premises(
    cx: EntailCx<'_>,
    query: &Constraint,
    q: &QuantGiven,
    mut sigma: TypeSubst,
    metas: &mut MetaEnv,
    depth: usize,
) -> Result<Term, ElabError> {
    if !bind_fd_premise_vars(cx.decls, q, &mut sigma, metas) {
        return Err(ElabError::Stuck(query.clone()));
    }
    let mut premises: Vec<(Constraint, Option<Term>)> = q
        .premises
        .iter()
        .map(|p| (p.subst(cx.decls, &sigma), None))
        .collect();
    loop {
        let mut progress = false;
        let mut stuck = false;
        for (premise, term) in &mut premises {
            if term.is_some() {
                continue;
            }
            let refined = metas.resolve_constraint(premise);
            progress |= refined != *premise;
            *premise = refined;
            // a rank-2 premise is a quantified wanted: its dictionary is a lambda
            let solved = match premise.as_quantified_premise() {
                Some(inner) => entail_goal(
                    cx.decls,
                    cx.givens,
                    cx.instances,
                    &ContextConstraint::Quant(inner),
                    metas,
                    depth + 1,
                ),
                None => entail_inner(cx.decls, cx.givens, cx.instances, premise, metas, depth + 1),
            };
            match solved {
                Ok(solved) => {
                    *term = Some(solved);
                    progress = true;
                }
                Err(ElabError::Stuck(_)) => stuck = true,
                Err(other) => return Err(other),
            }
        }
        if !stuck {
            let solved: Vec<Term> = premises.into_iter().filter_map(|(_, t)| t).collect();
            let mut acc = q.base.clone();
            for step in &q.steps {
                acc = match step {
                    QuantStep::Apply(indices) => {
                        Term::apps(acc, indices.iter().map(|&idx| solved[idx].clone()))
                    }
                    QuantStep::Super(slot) => Term::Field(Rc::new(acc), slot.clone()),
                };
            }
            return Ok(acc);
        }
        progress |= premises
            .iter()
            .any(|(p, t)| t.is_none() && metas.resolve_constraint(p) != *p);
        if !progress {
            return Err(ElabError::Stuck(query.clone()));
        }
    }
}

pub(super) fn entail_inst_context(
    cx: EntailCx<'_>,
    query: &Constraint,
    inst: &InstanceDecl,
    sigma: &TypeSubst,
    metas: &mut MetaEnv,
    depth: usize,
) -> Result<Term, ElabError> {
    let mut contexts: Vec<(ContextConstraint, Option<Term>)> = inst
        .context
        .iter()
        .map(|c| (c.subst(cx.decls, sigma), None))
        .collect();
    loop {
        let mut progress = false;
        let mut stuck = false;
        for (context, term) in &mut contexts {
            if term.is_some() {
                continue;
            }
            if let ContextConstraint::Atomic(c) = context {
                let refined = metas.resolve_constraint(c);
                progress |= refined != *c;
                *c = refined;
            }
            match entail_goal(cx.decls, cx.givens, cx.instances, context, metas, depth + 1) {
                Ok(solved) => {
                    *term = Some(solved);
                    progress = true;
                }
                Err(ElabError::Stuck(_)) => stuck = true,
                Err(other) => return Err(other),
            }
        }
        if !stuck {
            let ctx_terms: Vec<Term> = contexts.into_iter().filter_map(|(_, t)| t).collect();
            return Ok(Term::apps(Term::Global(inst.name.clone()), ctx_terms));
        }
        progress |= contexts.iter().any(|(ctx, t)| {
            t.is_none()
                && matches!(ctx, ContextConstraint::Atomic(c) if metas.resolve_constraint(c) != *c)
        });
        if !progress {
            return Err(ElabError::Stuck(query.clone()));
        }
    }
}
