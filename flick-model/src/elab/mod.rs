//! Executable model of B1/K1' class-instance elaboration and coherence
//! (`docs/formal/elaboration.md` §4, `docs/formal/regions.md` §2.2.1, Lean
//! `Formal/Elab/{Syntax,Variance,Hyp,Coherence}.lean`).
//!
//! Independent of `flick-core`: given a `Decls` whose class and data parameter
//! variances have been inferred by [`crate::variance`], this module models:
//! - variance-directed constraint service (`Cn.Serves`, [`serves`]),
//! - order-independent direction-aware dictionary resolution (`Ent.inst`,
//!   [`entail`]), producing core λFlick⁺ dictionary [`Term`]s that
//!   [`crate::check::Checker`] type-checks under `LeLive.dict` and `SafeUse`,
//! - symmetric K1' overlap checking ([`instances_overlap`], [`check_coherence`]).

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

mod lattice;
mod matching;
mod matching_rows;
mod overlap;
mod quantified;
mod quantified_check;
mod structural;
mod sub;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_coherence;
#[cfg(test)]
mod tests_quantified;
#[cfg(test)]
mod tests_quantified_core;
#[cfg(test)]
mod tests_quantified_structural;

pub use matching::match_instance;
pub use overlap::instances_overlap;
pub use quantified::{ContextConstraint, QuantConstraint};
pub use quantified_check::{QuantCoherenceError, check_quant_coherence};
pub use sub::{caps_sub, reach_of, subst_type, ty_le};

use crate::decls::Decls;
use crate::syntax::{Name, Path, Term};
use crate::types::{Caps, Kind, Row, Scheme, Stage, Type};
use crate::variance::{Sign, occurs};
use matching::{HeadMatch, TriMatch, given_serves_tri, match_head_tri};
use quantified::{
    QuantGiven, QuantStep, canonical_quant, collapse_subsumed_quant_matches,
    collect_constraint_vars, expand_quant_givens, subst_quant_scheme,
};
use structural::{entail_structural, structural_shape};
use sub::strip_outer_caps;
/// Maximum entailment recursion depth (matches K5 well-foundedness guard).
const MAX_ENTAIL_DEPTH: usize = 64;

/// A class constraint `C τ̄`, corresponding to dictionary type `Type::Dict(C, τ̄)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constraint {
    pub class: Path,
    pub args: Vec<Type>,
}

impl Constraint {
    pub fn new(class: Path, args: Vec<Type>) -> Self {
        Self { class, args }
    }

    pub fn to_dict_type(&self) -> Type {
        Type::Dict(self.class.clone(), Rc::from(self.args.as_slice()))
    }

    pub fn from_dict_type(t: &Type) -> Option<Self> {
        match strip_outer_caps(t) {
            Type::Dict(class, args) => Some(Self {
                class: class.clone(),
                args: args.to_vec(),
            }),
            _ => None,
        }
    }

    #[must_use]
    pub fn subst(&self, decls: &Decls, sigma: &TypeSubst) -> Self {
        Self {
            class: self.class.clone(),
            args: self
                .args
                .iter()
                .map(|a| subst_type(decls, a, sigma))
                .collect(),
        }
    }
}

/// An instance declaration `∀β̄. Δ ⇒ C H̄`, named by its dictionary global.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstanceDecl {
    pub name: Path,
    pub vars: Vec<(Name, Kind)>,
    pub context: Vec<ContextConstraint>,
    pub head: Constraint,
}

/// An overlap detected by K1': two distinct instances of the same class that
/// can serve a common query under variance-directed resolution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverlapError {
    pub class: Path,
    pub first: Path,
    pub second: Path,
}

/// Errors from order-independent B1 instance resolution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ElabError {
    NoInstance(Constraint),
    /// Unknown types (`Var::Meta`) keep candidate selection open until refined.
    Stuck(Constraint),
    Ambiguous(Constraint, Vec<Path>),
    DepthLimit(Constraint),
}

/// What a head variable of an instance scheme substitutes to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SubstVal {
    Type(Type),
    Row(Row),
    Caps(Caps),
}

pub type TypeSubst = HashMap<Name, SubstVal>;

/// Extracts all class instances from `decls` in deterministic order by `Path`.
pub fn instances_of(decls: &Decls) -> Vec<InstanceDecl> {
    let mut entries: Vec<(&Path, &Scheme)> = decls.instances.iter().collect();
    entries.sort_by_key(|(a, _)| *a);
    entries
        .into_iter()
        .filter_map(|(name, scheme)| {
            let mut context = Vec::new();
            let mut cur = &scheme.body;
            while let Type::Fun(param, Stage::Pure, rest) = cur {
                let c = ContextConstraint::from_dict_type(param)?;
                context.push(c);
                cur = rest;
            }
            let head = Constraint::from_dict_type(cur)?;
            Some(InstanceDecl {
                name: name.clone(),
                vars: scheme.vars.clone(),
                context,
                head,
            })
        })
        .collect()
}

/// The inferred variance of parameter `j` of class `class`, defaulting to `Inv`.
pub fn class_sign(decls: &Decls, class: &Path, j: usize) -> Sign {
    decls
        .class_signs
        .get(class)
        .and_then(|s| s.get(j))
        .copied()
        .unwrap_or(Sign::Inv)
}

/// The inferred variance of parameter `j` of data constructor `con`, defaulting to `Inv`.
pub fn data_sign(decls: &Decls, con: &Path, j: usize) -> Sign {
    decls
        .signs
        .get(con)
        .and_then(|s| s.get(j))
        .copied()
        .unwrap_or(Sign::Inv)
}

/// `head` can serve `query` under the class's inferred parameter variances.
///
/// - `+` (producer-only): `head_j ≤ query_j`
/// - `-` (consumer-only): `query_j ≤ head_j` and `⌈head_j⌉ ⊆ ⌈query_j⌉` (`SafeUse`)
/// - `inv` or `bi`: `query_j = head_j`
pub fn serves(decls: &Decls, query: &Constraint, head: &Constraint) -> bool {
    query.class == head.class
        && query.args.len() == head.args.len()
        && serves_args(decls, &query.class, &query.args, &head.args)
}

pub(super) fn serves_args(
    decls: &Decls,
    class: &Path,
    query_args: &[Type],
    head_args: &[Type],
) -> bool {
    query_args
        .iter()
        .zip(head_args.iter())
        .enumerate()
        .all(|(j, (q, h))| match class_sign(decls, class, j) {
            Sign::Pos => ty_le(decls, h, q),
            Sign::Neg => ty_le(decls, q, h) && caps_sub(&reach_of(decls, h), &reach_of(decls, q)),
            Sign::Inv | Sign::Bi => q == h,
        })
}

struct ClosedGivens {
    atomic: Vec<(Term, Constraint)>,
    quant: Vec<QuantGiven>,
}

/// Transitive superclass closure `Clo` of the given constraints, including
/// direct quantified givens, quantified superclasses, and their transitive
/// superclasses, with a superclass-path cycle guard matching `flick-core`.
fn expand_givens(decls: &Decls, givens: &[(Name, ContextConstraint)]) -> ClosedGivens {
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

fn expand_closure(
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

/// Order-independent B1 dictionary entailment (`Ent.given` + `Ent.inst`),
/// extended with quantified superclasses and strict overlap rejection.
///
/// Checks superclass-closed atomic givens first, then matches both quantified
/// givens and all declared instances of `query.class` in `decls`. If more than
/// one candidate matches (including a quantified given overlapping a global
/// instance or another distinct quantified given, except when a single direct
/// quantified constraint subsumes derived superclass projections whose premises
/// entail its premises), returns [`ElabError::Ambiguous`] regardless of
/// declaration order.
pub fn entail(
    decls: &Decls,
    givens: &[(Name, Constraint)],
    query: &Constraint,
) -> Result<Term, ElabError> {
    let wrapped: Vec<(Name, ContextConstraint)> = givens
        .iter()
        .map(|(n, c)| (n.clone(), ContextConstraint::Atomic(c.clone())))
        .collect();
    entail_context(decls, &wrapped, &ContextConstraint::Atomic(query.clone()))
}

/// Generalized B1 dictionary entailment supporting both atomic and quantified
/// constraints in `givens`, instance contexts, and `query`.
pub fn entail_context(
    decls: &Decls,
    givens: &[(Name, ContextConstraint)],
    query: &ContextConstraint,
) -> Result<Term, ElabError> {
    let closed_givens = expand_givens(decls, givens);
    let instances = instances_of(decls);
    entail_goal(decls, &closed_givens, &instances, query, 0)
}

fn entail_goal(
    decls: &Decls,
    givens: &ClosedGivens,
    instances: &[InstanceDecl],
    query: &ContextConstraint,
    depth: usize,
) -> Result<Term, ElabError> {
    match query {
        ContextConstraint::Atomic(c) => entail_inner(decls, givens, instances, c, depth),
        ContextConstraint::Quant(q) => entail_quant(decls, givens, instances, q, depth),
    }
}

fn entail_quant(
    decls: &Decls,
    givens: &ClosedGivens,
    instances: &[InstanceDecl],
    q: &QuantConstraint,
    depth: usize,
) -> Result<Term, ElabError> {
    if depth >= MAX_ENTAIL_DEPTH {
        return Err(ElabError::DepthLimit(q.head.clone()));
    }
    let mut atomic = givens.atomic.clone();
    let mut params = Vec::with_capacity(q.premises.len());
    for (idx, p) in q.premises.iter().enumerate() {
        let param = Name::from(format!("$q{depth}_{idx}"));
        params.push(param.clone());
        atomic.push((Term::Var(param), p.clone()));
    }
    let extended = expand_closure(decls, atomic, givens.quant.clone());
    let body = entail_inner(decls, &extended, instances, &q.head, depth + 1)?;
    Ok(params
        .into_iter()
        .rev()
        .fold(body, |acc, p| Term::lam(&p, acc)))
}

fn entail_inner(
    decls: &Decls,
    givens: &ClosedGivens,
    instances: &[InstanceDecl],
    query: &Constraint,
    depth: usize,
) -> Result<Term, ElabError> {
    if depth >= MAX_ENTAIL_DEPTH {
        return Err(ElabError::DepthLimit(query.clone()));
    }
    if let Some((term, _)) = givens
        .atomic
        .iter()
        .find(|(_, c)| c == query || serves(decls, query, c))
    {
        return Ok(term.clone());
    }
    if let Some(shape) = structural_shape(query) {
        return entail_structural(decls, givens, instances, query, shape, depth);
    }
    let mut unknown = false;
    let mut quant_matches: Vec<(&QuantGiven, TypeSubst)> = Vec::new();
    for q in &givens.quant {
        match match_head_tri(decls, &q.vars, &q.head, query) {
            HeadMatch::Yes(sigma) => {
                let premises_bound = q.vars.iter().all(|(v, _)| {
                    sigma.contains_key(v)
                        || !q
                            .premises
                            .iter()
                            .any(|p| p.args.iter().any(|a| occurs(v, a)))
                });
                if premises_bound {
                    quant_matches.push((q, sigma));
                }
            }
            HeadMatch::Unknown => unknown = true,
            HeadMatch::No => {}
        }
    }
    collapse_subsumed_quant_matches(decls, &mut quant_matches);
    let mut inst_matches: Vec<(&InstanceDecl, TypeSubst)> = Vec::new();
    for inst in instances {
        match match_head_tri(decls, &inst.vars, &inst.head, query) {
            HeadMatch::Yes(sigma) => inst_matches.push((inst, sigma)),
            HeadMatch::Unknown => unknown = true,
            HeadMatch::No => {}
        }
    }
    let total = quant_matches.len() + inst_matches.len();
    if total > 1 {
        let mut candidates: Vec<Path> = quant_matches
            .into_iter()
            .map(|(q, _)| Path::new("$quant", &q.head.class.name))
            .collect();
        candidates.extend(inst_matches.into_iter().map(|(i, _)| i.name.clone()));
        return Err(ElabError::Ambiguous(query.clone(), candidates));
    }
    if total == 1 && !unknown {
        if let Some((q, sigma)) = quant_matches.into_iter().next() {
            let mut solved = Vec::with_capacity(q.premises.len());
            for p in &q.premises {
                let sub_q = p.subst(decls, &sigma);
                solved.push(entail_inner(decls, givens, instances, &sub_q, depth + 1)?);
            }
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
        let (inst, sigma) = &inst_matches[0];
        let mut ctx_terms = Vec::with_capacity(inst.context.len());
        for c in &inst.context {
            let sub_q = c.subst(decls, sigma);
            ctx_terms.push(entail_goal(decls, givens, instances, &sub_q, depth + 1)?);
        }
        return Ok(Term::apps(Term::Global(inst.name.clone()), ctx_terms));
    }
    unknown |= givens
        .atomic
        .iter()
        .any(|(_, g)| given_serves_tri(decls, query, g) == TriMatch::Unknown);
    if unknown {
        Err(ElabError::Stuck(query.clone()))
    } else {
        Err(ElabError::NoInstance(query.clone()))
    }
}

/// Checks K1' coherence across every pair of distinct instances in `decls`.
pub fn check_coherence(decls: &Decls) -> Result<(), Vec<OverlapError>> {
    let instances = instances_of(decls);
    let mut overlaps = Vec::new();
    for i in 0..instances.len() {
        for j in (i + 1)..instances.len() {
            if instances_overlap(decls, &instances[i], &instances[j]) {
                overlaps.push(OverlapError {
                    class: instances[i].head.class.clone(),
                    first: instances[i].name.clone(),
                    second: instances[j].name.clone(),
                });
            }
        }
    }
    if overlaps.is_empty() {
        Ok(())
    } else {
        Err(overlaps)
    }
}
