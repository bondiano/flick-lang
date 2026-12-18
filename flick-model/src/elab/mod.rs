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

use std::collections::HashMap;
use std::rc::Rc;

mod fundep;
mod fundep_atomic;
mod fundep_subsumption;
mod givens;
mod lattice;
mod matching;
mod matching_rows;
mod meta;
mod overlap;
mod premises;
mod quantified;
mod quantified_canon;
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
mod tests_quantified_cache;
#[cfg(test)]
mod tests_quantified_canon;
#[cfg(test)]
mod tests_quantified_compose;
#[cfg(test)]
mod tests_quantified_core;
#[cfg(test)]
mod tests_quantified_fd;
#[cfg(test)]
mod tests_quantified_fd_cases;
#[cfg(test)]
mod tests_quantified_held;
#[cfg(test)]
mod tests_quantified_structural;

pub use matching::match_instance;
pub use meta::MetaEnv;
pub use overlap::instances_overlap;
pub use quantified::{ContextConstraint, QuantConstraint};
pub use quantified_canon::{EvidenceTrust, QuantObligation};
pub use quantified_check::{QuantCoherenceError, check_quant_coherence};
pub use sub::{caps_sub, reach_of, subst_type, ty_le};

use crate::decls::Decls;
use crate::syntax::{Name, Path, Term};
use crate::types::{Caps, Kind, Row, Scheme, Stage, Type};
use crate::variance::Sign;
use fundep::{FdAnalysis, analyze_fundeps, apply_fd_improvements};
use fundep_atomic::{AtomicFdResult, improve_by_atomic_givens};
use givens::{ClosedGivens, expand_givens, expand_givens_with_trust};
use matching::{HeadMatch, TriMatch, given_serves_tri, match_head_tri};
use premises::{EntailCx, entail_inst_context, entail_quant, entail_quant_premises};
use quantified::{QuantGiven, collapse_subsumed_quant_matches};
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

/// The class a rank-2 premise is carried under: the premise
/// `forall b. P => H` of a quantified constraint is the constraint whose one
/// argument is its own dictionary type, so renaming, substitution and
/// canonical ordering treat it like any premise, and the solver alone opens
/// it (`as_quantified_premise`).
const QUANTIFIED_PREMISE: (&str, &str) = ("$", "forall");

impl Constraint {
    pub fn new(class: Path, args: Vec<Type>) -> Self {
        Self { class, args }
    }

    /// A rank-2 premise, carried as a constraint on its dictionary type.
    pub fn quantified_premise(q: &QuantConstraint) -> Self {
        let (module, name) = QUANTIFIED_PREMISE;
        Self::new(Path::new(module, name), vec![q.to_dict_type()])
    }

    /// The quantified constraint this premise carries, if it is rank 2.
    pub fn as_quantified_premise(&self) -> Option<QuantConstraint> {
        let (module, name) = QUANTIFIED_PREMISE;
        match &self.args[..] {
            [t] if *self.class.module == *module && *self.class.name == *name => {
                QuantConstraint::from_dict_type(t)
            }
            _ => None,
        }
    }

    pub fn to_dict_type(&self) -> Type {
        if self.as_quantified_premise().is_some() {
            return self.args[0].clone();
        }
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
    entail_context_with_metas(decls, givens, query).map(|(term, _)| term)
}

/// Generalized B1 dictionary entailment supporting explicit vs coherent
/// dictionary provenance per assumption.
pub fn entail_context_with_trust(
    decls: &Decls,
    givens: &[(Name, ContextConstraint, EvidenceTrust)],
    query: &ContextConstraint,
) -> Result<Term, ElabError> {
    let closed_givens = expand_givens_with_trust(decls, givens);
    let instances = instances_of(decls);
    let plain: Vec<(Name, ContextConstraint)> = givens
        .iter()
        .map(|(n, c, _)| (n.clone(), c.clone()))
        .collect();
    let mut metas = MetaEnv::for_problem(&plain, query);
    entail_goal(decls, &closed_givens, &instances, query, &mut metas, 0)
}

/// Like [`entail_context`], also returning the final metavariable environment
/// produced by transactional functional-dependency improvement (empty on
/// conflict, failure, or unresolved deferral).
pub fn entail_context_with_metas(
    decls: &Decls,
    givens: &[(Name, ContextConstraint)],
    query: &ContextConstraint,
) -> Result<(Term, MetaEnv), ElabError> {
    let closed_givens = expand_givens(decls, givens);
    let instances = instances_of(decls);
    let mut metas = MetaEnv::for_problem(givens, query);
    let term = entail_goal(decls, &closed_givens, &instances, query, &mut metas, 0)?;
    Ok((term, metas))
}

/// Solves a list of atomic constraints with shared metavariable state (mirroring
/// `solve_classes`'s fixpoint loop over sibling wanted constraints).
pub fn entail_all_with_metas(
    decls: &Decls,
    givens: &[(Name, ContextConstraint)],
    queries: &[Constraint],
) -> Result<(Vec<Term>, MetaEnv), ElabError> {
    let closed_givens = expand_givens(decls, givens);
    let instances = instances_of(decls);
    let mut metas = MetaEnv::default();
    for query in queries {
        let probe = MetaEnv::for_problem(givens, &ContextConstraint::Atomic(query.clone()));
        metas.next_meta = metas.next_meta.max(probe.next_meta);
    }
    let mut pending: Vec<(Constraint, Option<Term>)> =
        queries.iter().cloned().map(|q| (q, None)).collect();
    loop {
        let mut progress = false;
        let mut stuck = None;
        for (query, solved) in &mut pending {
            if solved.is_some() {
                continue;
            }
            let refined = metas.resolve_constraint(query);
            progress |= refined != *query;
            *query = refined;
            match entail_inner(decls, &closed_givens, &instances, query, &mut metas, 0) {
                Ok(term) => {
                    *solved = Some(term);
                    progress = true;
                }
                Err(ElabError::Stuck(c)) => {
                    if stuck.is_none() {
                        stuck = Some(c);
                    }
                }
                Err(other) => return Err(other),
            }
        }
        if let Some(first_stuck) = stuck {
            progress |= pending
                .iter()
                .any(|(q, s)| s.is_none() && metas.resolve_constraint(q) != *q);
            if !progress {
                return Err(ElabError::Stuck(first_stuck));
            }
        } else {
            let terms = pending.into_iter().filter_map(|(_, t)| t).collect();
            return Ok((terms, metas));
        }
    }
}

fn entail_goal(
    decls: &Decls,
    givens: &ClosedGivens,
    instances: &[InstanceDecl],
    query: &ContextConstraint,
    metas: &mut MetaEnv,
    depth: usize,
) -> Result<Term, ElabError> {
    match query {
        ContextConstraint::Atomic(c) => {
            let refined = metas.resolve_constraint(c);
            entail_inner(decls, givens, instances, &refined, metas, depth)
        }
        ContextConstraint::Quant(q) => entail_quant(decls, givens, instances, q, metas, depth),
    }
}

fn entail_inner(
    decls: &Decls,
    givens: &ClosedGivens,
    instances: &[InstanceDecl],
    query: &Constraint,
    metas: &mut MetaEnv,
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
    match improve_by_atomic_givens(decls, givens, instances, query, metas, depth) {
        AtomicFdResult::Conflict(paths) => return Err(ElabError::Ambiguous(query.clone(), paths)),
        AtomicFdResult::Improved(result) => return result,
        AtomicFdResult::None => {}
    }
    if let Some(shape) = structural_shape(query) {
        return entail_structural(decls, givens, instances, query, shape, metas, depth);
    }
    let mut unknown = false;
    let mut quant_matches: Vec<(&QuantGiven, TypeSubst)> = Vec::new();
    for q in &givens.quant {
        match match_head_tri(decls, &q.vars, &q.head, query) {
            HeadMatch::Yes(sigma) => quant_matches.push((q, sigma)),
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
        candidates.sort();
        return Err(ElabError::Ambiguous(query.clone(), candidates));
    }
    let fd_improvements = match analyze_fundeps(decls, givens, instances, query) {
        FdAnalysis::Conflict(paths) => return Err(ElabError::Ambiguous(query.clone(), paths)),
        FdAnalysis::Ok {
            improvements,
            unknown: fd_unknown,
        } => {
            unknown |= fd_unknown;
            improvements
        }
    };
    if total == 1 && !unknown {
        let cx = EntailCx {
            decls,
            givens,
            instances,
        };
        if let Some((q, sigma)) = quant_matches.into_iter().next() {
            return entail_quant_premises(cx, query, q, sigma, metas, depth);
        }
        let (inst, sigma) = &inst_matches[0];
        return entail_inst_context(cx, query, inst, sigma, metas, depth);
    }
    if let Some(result) = apply_fd_improvements(
        decls,
        givens,
        instances,
        query,
        &fd_improvements,
        metas,
        depth,
    ) {
        return result;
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
