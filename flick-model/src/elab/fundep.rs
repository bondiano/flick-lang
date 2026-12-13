//! Equality-based functional-dependency coherence and order-independent
//! improvement for the B1/K1' elaboration model, mirroring
//! `flick-core/src/types/classes/solve_fundep.rs`.

use std::collections::{HashMap, HashSet};

use super::fundep_subsumption::{collapse_subsumed_quant_fd, unknown_from_could_conflict};
use super::matching::TriMatch;
use super::meta::{MetaEnv, collect_named_vars, match_fd_from, match_rigid_slice, rigid_eq};
use super::quantified::QuantGiven;
use super::{
    ClosedGivens, Constraint, ElabError, InstanceDecl, SubstVal, TypeSubst, entail_inner,
    subst_type,
};
use crate::decls::{Decls, Fundep};
use crate::syntax::{Name, Path, Term};
use crate::types::{Kind, Type, Var};

pub(super) struct FdImprovement<'a> {
    columns: Vec<usize>,
    patterns: Vec<Type>,
    bound_vars: &'a [(Name, Kind)],
    subst: TypeSubst,
}

pub(super) enum FdAnalysis<'a> {
    Conflict(Vec<Path>),
    Ok {
        improvements: Vec<FdImprovement<'a>>,
        unknown: bool,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum SourceId {
    Quant(usize),
    Instance(usize),
}

#[derive(Clone, Copy)]
enum FdSource<'a> {
    Quant(usize, &'a QuantGiven),
    Instance(usize, &'a InstanceDecl),
}

impl<'a> FdSource<'a> {
    fn id(self) -> SourceId {
        match self {
            Self::Quant(i, _) => SourceId::Quant(i),
            Self::Instance(i, _) => SourceId::Instance(i),
        }
    }

    fn bound_vars(self) -> &'a [(Name, Kind)] {
        match self {
            Self::Quant(_, q) => &q.vars,
            Self::Instance(_, inst) => &inst.vars,
        }
    }

    fn head(self) -> &'a Constraint {
        match self {
            Self::Quant(_, q) => &q.head,
            Self::Instance(_, inst) => &inst.head,
        }
    }

    fn label_path(self) -> Path {
        match self {
            Self::Quant(_, q) => Path::new("$quant", &q.head.class.name),
            Self::Instance(_, inst) => inst.name.clone(),
        }
    }
}

pub(super) struct FdCandidate<'a> {
    source: FdSource<'a>,
    subst: TypeSubst,
    patterns: Vec<Type>,
    pub(super) outputs: Vec<Type>,
    col_has_unbound: Vec<bool>,
    pub(super) has_unbound: bool,
}

pub(super) enum UnknownFrom<'a> {
    Atomic(&'a Constraint),
    Quant(&'a QuantGiven),
    Instance(&'a InstanceDecl),
}

struct ColumnClaim<'a> {
    source: FdSource<'a>,
    output: Type,
    has_unbound: bool,
}

#[derive(Default)]
struct FdAcc<'a> {
    conflicts: HashMap<SourceId, FdSource<'a>>,
    column_claims: HashMap<usize, Vec<ColumnClaim<'a>>>,
    unknown_columns: HashSet<usize>,
    improvements: Vec<FdImprovement<'a>>,
    any_unknown: bool,
}

/// Analyzes all functional dependencies of `query.class` across quantified
/// givens, global instances, and `Unknown` atomic givens (equality-based only).
pub(super) fn analyze_fundeps<'a>(
    decls: &Decls,
    givens: &'a ClosedGivens,
    instances: &'a [InstanceDecl],
    query: &Constraint,
) -> FdAnalysis<'a> {
    let Some(class) = decls.classes.get(&query.class) else {
        return FdAnalysis::Ok {
            improvements: Vec::new(),
            unknown: false,
        };
    };
    if class.fundeps.is_empty() {
        return FdAnalysis::Ok {
            improvements: Vec::new(),
            unknown: false,
        };
    }

    let mut acc = FdAcc::default();
    for fd in &class.fundeps {
        collect_single_fundep(decls, givens, instances, query, fd, &mut acc);
    }
    check_cross_fd_claims(decls, &mut acc);
    if !acc.conflicts.is_empty() {
        let mut paths: Vec<Path> = acc
            .conflicts
            .into_values()
            .map(FdSource::label_path)
            .collect();
        paths.sort();
        return FdAnalysis::Conflict(paths);
    }

    acc.improvements
        .retain(|imp| !imp.columns.iter().any(|c| acc.unknown_columns.contains(c)));
    FdAnalysis::Ok {
        improvements: acc.improvements,
        unknown: acc.any_unknown,
    }
}

fn collect_single_fundep<'a>(
    decls: &Decls,
    givens: &'a ClosedGivens,
    instances: &'a [InstanceDecl],
    query: &Constraint,
    fd: &Fundep,
    acc: &mut FdAcc<'a>,
) {
    let (candidates, unknown_from) = match_fd_candidates(decls, givens, instances, query, fd);
    if candidates.is_empty() {
        return;
    }
    let mut fd_conflict = false;
    let mut fd_unknown = false;
    for a in 0..candidates.len() {
        for b in (a + 1)..candidates.len() {
            match compare_fd_candidates(decls, &candidates[a], &candidates[b]) {
                TriMatch::No => {
                    fd_conflict = true;
                    acc.conflicts
                        .insert(candidates[a].source.id(), candidates[a].source);
                    acc.conflicts
                        .insert(candidates[b].source.id(), candidates[b].source);
                }
                TriMatch::Unknown => fd_unknown = true,
                TriMatch::Yes => {}
            }
        }
    }
    for cand in &candidates {
        for (k, &col) in fd.to.iter().enumerate() {
            acc.column_claims.entry(col).or_default().push(ColumnClaim {
                source: cand.source,
                output: cand.outputs[k].clone(),
                has_unbound: cand.col_has_unbound[k],
            });
        }
    }
    if fd_conflict {
        return;
    }
    if !fd_unknown
        && !unknown_from.is_empty()
        && unknown_from_could_conflict(decls, &unknown_from, &candidates[0], fd)
    {
        fd_unknown = true;
    }
    if fd_unknown {
        acc.any_unknown = true;
        acc.unknown_columns.extend(fd.to.iter().copied());
        return;
    }
    let chosen = &candidates[0];
    acc.improvements.push(FdImprovement {
        columns: fd.to.clone(),
        patterns: chosen.patterns.clone(),
        bound_vars: chosen.source.bound_vars(),
        subst: chosen.subst.clone(),
    });
}

fn match_fd_candidates<'a>(
    decls: &Decls,
    givens: &'a ClosedGivens,
    instances: &'a [InstanceDecl],
    query: &Constraint,
    fd: &Fundep,
) -> (Vec<FdCandidate<'a>>, Vec<UnknownFrom<'a>>) {
    let mut quant_matched: Vec<(usize, &'a QuantGiven, TypeSubst)> = Vec::new();
    let mut inst_matched: Vec<(usize, &'a InstanceDecl, TypeSubst)> = Vec::new();
    let mut unknown_from: Vec<UnknownFrom<'a>> = Vec::new();

    for (qi, q) in givens.quant.iter().enumerate() {
        let (m, sigma) = match_fd_from(decls, &q.vars, &q.head, query, &fd.from);
        match m {
            TriMatch::Yes => quant_matched.push((qi, q, sigma)),
            TriMatch::Unknown => unknown_from.push(UnknownFrom::Quant(q)),
            TriMatch::No => {}
        }
    }
    collapse_subsumed_quant_fd(decls, &mut quant_matched, fd);

    for (ii, inst) in instances.iter().enumerate() {
        let (m, sigma) = match_fd_from(decls, &inst.vars, &inst.head, query, &fd.from);
        match m {
            TriMatch::Yes => inst_matched.push((ii, inst, sigma)),
            TriMatch::Unknown => unknown_from.push(UnknownFrom::Instance(inst)),
            TriMatch::No => {}
        }
    }

    for (_, g) in &givens.atomic {
        if g.class == query.class
            && match_rigid_slice(decls, &g.args, &query.args, &fd.from) == TriMatch::Unknown
        {
            unknown_from.push(UnknownFrom::Atomic(g));
        }
    }

    let mut candidates = Vec::with_capacity(quant_matched.len() + inst_matched.len());
    for (qi, q, sigma) in quant_matched {
        if let Some(cand) = build_fd_candidate(decls, FdSource::Quant(qi, q), sigma, fd) {
            candidates.push(cand);
        }
    }
    for (ii, inst, sigma) in inst_matched {
        if let Some(cand) = build_fd_candidate(decls, FdSource::Instance(ii, inst), sigma, fd) {
            candidates.push(cand);
        }
    }
    (candidates, unknown_from)
}

fn check_cross_fd_claims(decls: &Decls, acc: &mut FdAcc<'_>) {
    for (col, claims) in &acc.column_claims {
        for a in 0..claims.len() {
            for b in (a + 1)..claims.len() {
                if claims[a].source.id() == claims[b].source.id() {
                    continue;
                }
                let cmp = if claims[a].has_unbound || claims[b].has_unbound {
                    TriMatch::No
                } else {
                    rigid_eq(decls, &claims[a].output, &claims[b].output)
                };
                match cmp {
                    TriMatch::No => {
                        acc.conflicts
                            .insert(claims[a].source.id(), claims[a].source);
                        acc.conflicts
                            .insert(claims[b].source.id(), claims[b].source);
                    }
                    TriMatch::Unknown => {
                        acc.any_unknown = true;
                        acc.unknown_columns.insert(*col);
                    }
                    TriMatch::Yes => {}
                }
            }
        }
    }
}

/// Applies ready, conflict-free FD improvements transactionally and re-entails
/// the refined query, rolling back `metas` on failure/conflict/missing.
pub(super) fn apply_fd_improvements(
    decls: &Decls,
    givens: &ClosedGivens,
    instances: &[InstanceDecl],
    query: &Constraint,
    improvements: &[FdImprovement<'_>],
    metas: &mut MetaEnv,
    depth: usize,
) -> Option<Result<Term, ElabError>> {
    if improvements.is_empty() {
        return None;
    }
    let snapshot = metas.clone();
    for imp in improvements {
        let mut candidate = imp.subst.clone();
        let unbound_counts = count_unbound_vars(&imp.patterns, imp.bound_vars, &imp.subst);
        for (&j, pattern) in imp.columns.iter().zip(&imp.patterns) {
            let Some(arg) = query.args.get(j) else {
                *metas = snapshot;
                return None;
            };
            if let Type::Var(Var::Named(v)) = pattern
                && unbound_counts.get(v).copied() == Some(1)
            {
                continue;
            }
            let mut pat_vars = Vec::new();
            collect_named_vars(pattern, &mut pat_vars);
            for v in pat_vars {
                if imp.bound_vars.iter().any(|(b, _)| *b == v) && !candidate.contains_key(&v) {
                    candidate.insert(v, SubstVal::Type(metas.fresh()));
                }
            }
            let target = subst_type(decls, pattern, &candidate);
            if !metas.unify(arg, &target) {
                *metas = snapshot;
                return None;
            }
        }
    }
    let refined = metas.resolve_constraint(query);
    if refined == *query {
        *metas = snapshot;
        return None;
    }
    let outcome = entail_inner(decls, givens, instances, &refined, metas, depth + 1);
    match &outcome {
        Ok(_) | Err(ElabError::Stuck(_)) => Some(outcome),
        Err(ElabError::NoInstance(_) | ElabError::Ambiguous(..) | ElabError::DepthLimit(_)) => {
            *metas = snapshot;
            Some(outcome)
        }
    }
}

fn build_fd_candidate<'a>(
    decls: &Decls,
    source: FdSource<'a>,
    subst: TypeSubst,
    fd: &Fundep,
) -> Option<FdCandidate<'a>> {
    let head = source.head();
    let bound_vars = source.bound_vars();
    let mut patterns = Vec::with_capacity(fd.to.len());
    let mut outputs = Vec::with_capacity(fd.to.len());
    let mut col_has_unbound = Vec::with_capacity(fd.to.len());
    for &j in &fd.to {
        let pat = head.args.get(j)?.clone();
        let mut pat_vars = Vec::new();
        collect_named_vars(&pat, &mut pat_vars);
        let unbound = pat_vars
            .iter()
            .any(|v| bound_vars.iter().any(|(b, _)| b == v) && !subst.contains_key(v));
        let output = subst_type(decls, &pat, &subst);
        patterns.push(pat);
        outputs.push(output);
        col_has_unbound.push(unbound);
    }
    let has_unbound = col_has_unbound.iter().any(|&u| u);
    Some(FdCandidate {
        source,
        subst,
        patterns,
        outputs,
        col_has_unbound,
        has_unbound,
    })
}

fn compare_fd_candidates(decls: &Decls, a: &FdCandidate<'_>, b: &FdCandidate<'_>) -> TriMatch {
    let mut status = TriMatch::Yes;
    for k in 0..a.outputs.len() {
        if a.col_has_unbound[k] || b.col_has_unbound[k] {
            return TriMatch::No;
        }
        let step = rigid_eq(decls, &a.outputs[k], &b.outputs[k]);
        status = status.and(|| step);
        if status == TriMatch::No {
            return TriMatch::No;
        }
    }
    status
}

fn count_unbound_vars(
    patterns: &[Type],
    bound_vars: &[(Name, Kind)],
    subst: &TypeSubst,
) -> HashMap<Name, usize> {
    let mut counts = HashMap::new();
    for pattern in patterns {
        let mut pat_vars = Vec::new();
        collect_named_vars(pattern, &mut pat_vars);
        for v in pat_vars {
            if bound_vars.iter().any(|(b, _)| *b == v) && !subst.contains_key(&v) {
                *counts.entry(v).or_insert(0) += 1;
            }
        }
    }
    counts
}
