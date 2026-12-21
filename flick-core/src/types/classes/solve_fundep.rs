//! Order-independent equality-based functional-dependency analysis and
//! transactional improvement across quantified givens, global instances, and
//! `Unknown` atomic givens.

use std::collections::{HashMap, HashSet};

use super::matching::{Match, Subst, match_type_for_vars};
use super::solve::{ClosedGivens, EvidenceTrust, Outcome, QuantGiven, is_held};
use super::solve_support::ImproveTrial;
use super::{split, vars};
use crate::types::Checker;
use crate::types::env::{Fundep, Instance};
use crate::types::ty::{Binder, Type};

/// One ready, conflict-free FD improvement for a single functional dependency.
pub(super) struct FdImprovement<'a> {
    columns: Vec<usize>,
    patterns: Vec<Type>,
    bound_vars: &'a [Binder],
    subst: Subst,
}

/// Result of analyzing all functional dependencies of a class across quantified
/// givens, global instances, and `Unknown` atomic givens.
pub(super) enum FdAnalysis<'a> {
    /// Confirmed FD disagreement across matching determining heads (`FLICK-C003`).
    Conflict {
        paths: Vec<String>,
        /// True when only global instances participated (no quantified givens).
        globals_only: bool,
        global_names: Vec<String>,
        /// True when a dictionary a matched value holds participated.
        held: bool,
    },
    /// No FD contradiction; holds ready improvements and whether any FD has a
    /// potentially-conflicting `Unknown` candidate that should block premature
    /// commitment.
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
    Instance(usize, &'a Instance),
}

impl<'a> FdSource<'a> {
    fn id(self) -> SourceId {
        match self {
            Self::Quant(i, _) => SourceId::Quant(i),
            Self::Instance(i, _) => SourceId::Instance(i),
        }
    }

    fn bound_vars(self) -> &'a [Binder] {
        match self {
            Self::Quant(_, q) => &q.vars,
            Self::Instance(_, inst) => &inst.vars,
        }
    }

    fn head(self) -> &'a Type {
        match self {
            Self::Quant(_, q) => &q.head,
            Self::Instance(_, inst) => &inst.head,
        }
    }
}

pub(super) struct FdCandidate<'a> {
    source: FdSource<'a>,
    subst: Subst,
    patterns: Vec<Type>,
    pub(super) outputs: Vec<Type>,
    col_has_unbound: Vec<bool>,
    pub(super) has_unbound: bool,
}

pub(super) enum UnknownFrom<'a> {
    Atomic(&'a Type),
    Quant(&'a QuantGiven),
    Instance(&'a Instance),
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

impl Checker<'_> {
    /// Analyzes all functional dependencies of `class` across quantified givens
    /// and global instances together (equality-based only), collecting every
    /// compatible determining-head candidate before committing any type
    /// refinement.
    pub(super) fn analyze_fundeps<'a>(
        &mut self,
        givens: &'a ClosedGivens,
        instances: &'a [Instance],
        class: (&str, &str),
        args: &[Type],
    ) -> FdAnalysis<'a> {
        let Some(info) = self.class_info(class.0, class.1) else {
            return FdAnalysis::Ok {
                improvements: Vec::new(),
                unknown: false,
            };
        };
        if info.fundeps.is_empty() {
            return FdAnalysis::Ok {
                improvements: Vec::new(),
                unknown: false,
            };
        }
        let mut acc = FdAcc::default();
        for fd in &info.fundeps {
            self.collect_single_fundep(givens, instances, class, args, fd, &mut acc);
        }
        self.check_cross_fd_claims(&mut acc);
        if !acc.conflicts.is_empty() {
            return self.format_fd_conflict(acc.conflicts);
        }
        acc.improvements
            .retain(|imp| !imp.columns.iter().any(|c| acc.unknown_columns.contains(c)));
        FdAnalysis::Ok {
            improvements: acc.improvements,
            unknown: acc.any_unknown,
        }
    }

    fn collect_single_fundep<'a>(
        &mut self,
        givens: &'a ClosedGivens,
        instances: &'a [Instance],
        class: (&str, &str),
        args: &[Type],
        fd: &Fundep,
        acc: &mut FdAcc<'a>,
    ) {
        let (candidates, unknown_from) =
            self.match_fd_candidates(givens, instances, class, args, fd);
        if candidates.is_empty() {
            return;
        }
        let mut fd_conflict = false;
        let mut fd_unknown = false;
        for a in 0..candidates.len() {
            for b in (a + 1)..candidates.len() {
                match self.compare_fd_candidates(&candidates[a], &candidates[b]) {
                    Match::No => {
                        fd_conflict = true;
                        acc.conflicts
                            .insert(candidates[a].source.id(), candidates[a].source);
                        acc.conflicts
                            .insert(candidates[b].source.id(), candidates[b].source);
                    }
                    Match::Unknown => fd_unknown = true,
                    Match::Yes => {}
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
            && self.unknown_from_could_conflict(&unknown_from, &candidates[0], fd)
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
        &mut self,
        givens: &'a ClosedGivens,
        instances: &'a [Instance],
        class: (&str, &str),
        args: &[Type],
        fd: &Fundep,
    ) -> (Vec<FdCandidate<'a>>, Vec<UnknownFrom<'a>>) {
        let mut quant_matched: Vec<(usize, &'a QuantGiven, Subst)> = Vec::new();
        let mut inst_matched: Vec<(usize, &'a Instance, Subst)> = Vec::new();
        let mut unknown_from: Vec<UnknownFrom<'a>> = Vec::new();

        for (qi, q) in givens.quant.iter().enumerate() {
            let Some((q_class, pattern)) = split(&q.head) else {
                continue;
            };
            if q_class != class {
                continue;
            }
            let (m, subst) = match_fd_from(&q.vars, &pattern, args, &fd.from);
            match m {
                Match::Yes => quant_matched.push((qi, q, subst)),
                Match::Unknown => unknown_from.push(UnknownFrom::Quant(q)),
                Match::No => {}
            }
        }
        self.collapse_subsumed_quant_fd(&mut quant_matched, fd);

        for (ii, inst) in instances.iter().enumerate() {
            let Some((_, pattern)) = split(&inst.head) else {
                continue;
            };
            let (m, subst) = match_fd_from(&inst.vars, &pattern, args, &fd.from);
            match m {
                Match::Yes => inst_matched.push((ii, inst, subst)),
                Match::Unknown => unknown_from.push(UnknownFrom::Instance(inst)),
                Match::No => {}
            }
        }

        for (g, _) in &givens.atomic {
            let Some((g_class, g_args)) = split(g) else {
                continue;
            };
            if g_class != class {
                continue;
            }
            let g_args: Vec<Type> = g_args.into_iter().cloned().collect();
            if self.match_rigid_fd_from(&g_args, args, &fd.from) == Match::Unknown {
                unknown_from.push(UnknownFrom::Atomic(g));
            }
        }

        let mut candidates = Vec::with_capacity(quant_matched.len() + inst_matched.len());
        for (qi, q, subst) in quant_matched {
            if let Some(cand) = self.build_fd_candidate(FdSource::Quant(qi, q), subst, fd) {
                candidates.push(cand);
            }
        }
        for (ii, inst, subst) in inst_matched {
            if let Some(cand) = self.build_fd_candidate(FdSource::Instance(ii, inst), subst, fd) {
                candidates.push(cand);
            }
        }
        (candidates, unknown_from)
    }

    fn check_cross_fd_claims(&self, acc: &mut FdAcc<'_>) {
        for (col, claims) in &acc.column_claims {
            for a in 0..claims.len() {
                for b in (a + 1)..claims.len() {
                    if claims[a].source.id() == claims[b].source.id() {
                        continue;
                    }
                    let cmp = if claims[a].has_unbound || claims[b].has_unbound {
                        Match::No
                    } else {
                        self.match_rigid_eq(&claims[a].output, &claims[b].output)
                    };
                    match cmp {
                        Match::No => {
                            acc.conflicts
                                .insert(claims[a].source.id(), claims[a].source);
                            acc.conflicts
                                .insert(claims[b].source.id(), claims[b].source);
                        }
                        Match::Unknown => {
                            acc.any_unknown = true;
                            acc.unknown_columns.insert(*col);
                        }
                        Match::Yes => {}
                    }
                }
            }
        }
    }

    fn format_fd_conflict<'a>(&self, conflicts: HashMap<SourceId, FdSource<'a>>) -> FdAnalysis<'a> {
        let mut paths = Vec::with_capacity(conflicts.len());
        let mut global_names = Vec::new();
        let mut globals_only = true;
        let mut held = false;
        for src in conflicts.into_values() {
            match src {
                FdSource::Quant(_, q) => {
                    globals_only = false;
                    held |= is_held(&q.base);
                    paths.push(if q.trust == EvidenceTrust::Coherent {
                        format!("quantified constraint `{}`", self.show_quant(q))
                    } else {
                        self.show_quant_conflict_path(q)
                    });
                }
                FdSource::Instance(_, inst) => {
                    global_names.push(inst.name.clone());
                    paths.push(format!("instance `{}`", inst.name));
                }
            }
        }
        paths.sort();
        paths.dedup();
        FdAnalysis::Conflict {
            paths,
            globals_only,
            global_names,
            held,
        }
    }

    /// Applies ready, conflict-free FD improvements inside a single
    /// transactional `inference_trial` and re-entails the refined constraint.
    /// Rolls back all mutations if unification fails or if recursive entailment
    /// returns `Missing`, `Conflict`, or `Budget`.
    pub(super) fn apply_fd_improvements(
        &mut self,
        c: &Type,
        args: &[Type],
        improvements: &[FdImprovement<'_>],
        givens: &ClosedGivens,
        chain: &mut Vec<Type>,
    ) -> Option<Outcome> {
        if improvements.is_empty() {
            return None;
        }
        // Every level of a derivation that improves by a dependency holds
        // this trial's frame, so the unification runs in a helper.
        match self.inference_trial(|this| {
            let refined = this.refine_by_improvements(c, args, improvements)?;
            let outcome = this.entail(&refined, givens, chain);
            match outcome {
                Outcome::Solved(_) | Outcome::Stuck => Ok(outcome),
                Outcome::Missing(..) | Outcome::Conflict(..) | Outcome::Budget(..) => {
                    Err(ImproveTrial::Rollback(outcome))
                }
            }
        }) {
            Ok(outcome) | Err(ImproveTrial::Rollback(outcome)) => Some(outcome),
            Err(ImproveTrial::NoChange) => None,
        }
    }

    /// Unifies the constraint's arguments with what the improvements
    /// determine, returning the refined constraint, or `NoChange` when that
    /// fails or refines nothing.
    #[inline(never)]
    fn refine_by_improvements(
        &mut self,
        c: &Type,
        args: &[Type],
        improvements: &[FdImprovement<'_>],
    ) -> Result<Type, ImproveTrial> {
        for imp in improvements {
            let mut candidate = imp.subst.clone();
            let unbound_counts = count_unbound_vars(&imp.patterns, imp.bound_vars, &imp.subst);
            for (&j, pattern) in imp.columns.iter().zip(&imp.patterns) {
                let Some(arg) = args.get(j) else {
                    return Err(ImproveTrial::NoChange);
                };
                if let Type::Var(v) = pattern
                    && unbound_counts.get(v.as_str()).copied() == Some(1)
                {
                    continue;
                }
                for v in vars(pattern) {
                    if let Some(binder) = imp.bound_vars.iter().find(|b| b.name == v)
                        && !candidate.iter().any(|(n, _)| *n == v)
                    {
                        candidate.push((v, self.store.fresh_of(&binder.kind)));
                    }
                }
                let target = pattern.substitute(&candidate);
                // an improvement fixes the shape of a function type: what its
                // qualifier allows is the holds' to check on the value
                let target = match (self.zonk(arg), self.zonk(&target)) {
                    (Type::Fun { .. }, Type::Captured { ty, .. })
                        if matches!(*ty, Type::Fun { .. }) =>
                    {
                        *ty
                    }
                    _ => target,
                };
                self.unify(arg, &target)
                    .map_err(|_| ImproveTrial::NoChange)?;
            }
        }
        let refined = self.canon(c);
        if refined == *c {
            return Err(ImproveTrial::NoChange);
        }
        Ok(refined)
    }

    fn build_fd_candidate<'a>(
        &self,
        source: FdSource<'a>,
        subst: Subst,
        fd: &Fundep,
    ) -> Option<FdCandidate<'a>> {
        let (_, head_args) = split(source.head())?;
        let bound_vars = source.bound_vars();
        let mut patterns = Vec::with_capacity(fd.to.len());
        let mut outputs = Vec::with_capacity(fd.to.len());
        let mut col_has_unbound = Vec::with_capacity(fd.to.len());
        for &j in &fd.to {
            let pat = (*head_args.get(j)?).clone();
            let unbound = vars(&pat).iter().any(|v| {
                bound_vars.iter().any(|b| b.name == *v) && !subst.iter().any(|(n, _)| n == v)
            });
            let output = self.canon(&pat.substitute(&subst));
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

    fn compare_fd_candidates(&self, a: &FdCandidate<'_>, b: &FdCandidate<'_>) -> Match {
        let mut status = Match::Yes;
        for k in 0..a.outputs.len() {
            if a.col_has_unbound[k] || b.col_has_unbound[k] {
                return Match::No;
            }
            let step = self.match_rigid_eq(&a.outputs[k], &b.outputs[k]);
            status = status.and(|| step);
            if status == Match::No {
                return Match::No;
            }
        }
        status
    }
}

fn match_fd_from(
    bound_vars: &[Binder],
    pattern: &[&Type],
    args: &[Type],
    from: &[usize],
) -> (Match, Subst) {
    let mut subst = Subst::new();
    let mut status = Match::Yes;
    for &i in from {
        let step = match (pattern.get(i), args.get(i)) {
            // an improvement reads the shape of the type under its qualifier,
            // which choosing the instance still checks
            (Some(p), Some(Type::Captured { ty: t, .. }))
                if !matches!(p, Type::Captured { .. } | Type::Var(_)) =>
            {
                match_type_for_vars(bound_vars, p, t, &mut subst)
            }
            (Some(p), Some(t)) => match_type_for_vars(bound_vars, p, t, &mut subst),
            _ => Match::No,
        };
        status = status.and(|| step);
        if status == Match::No {
            return (Match::No, subst);
        }
    }
    (status, subst)
}

fn count_unbound_vars<'a>(
    patterns: &[Type],
    bound_vars: &'a [Binder],
    subst: &Subst,
) -> HashMap<&'a str, usize> {
    let mut counts = HashMap::new();
    for pattern in patterns {
        for v in vars(pattern) {
            if let Some(binder) = bound_vars.iter().find(|b| b.name == v)
                && !subst.iter().any(|(n, _)| *n == v)
            {
                *counts.entry(binder.name.as_str()).or_insert(0) += 1;
            }
        }
    }
    counts
}
