//! Order-independent atomic-given functional-dependency coherence and
//! transactional improvement for the B1/K1' elaboration model.

use std::collections::{HashMap, HashSet};

use super::matching::TriMatch;
use super::meta::{MetaEnv, match_rigid_slice, rigid_eq};
use super::{ClosedGivens, Constraint, ElabError, InstanceDecl, entail_inner};
use crate::decls::{Decls, Fundep};
use crate::syntax::{Path, Term};
use crate::types::Type;

pub(super) enum AtomicFdResult {
    Conflict(Vec<Path>),
    Improved(Result<Term, ElabError>),
    None,
}

#[derive(Default)]
struct AtomicFdAcc {
    conflicts: HashSet<usize>,
    column_claims: HashMap<usize, Vec<(usize, Type)>>,
    unknown_columns: HashSet<usize>,
    ready_targets: Vec<(Vec<usize>, Vec<Type>)>,
}

/// Checks functional-dependency consistency across atomic givens and applies
/// uniquely justified atomic-given improvements transactionally.
pub(super) fn improve_by_atomic_givens(
    decls: &Decls,
    givens: &ClosedGivens,
    instances: &[InstanceDecl],
    query: &Constraint,
    metas: &mut MetaEnv,
    depth: usize,
) -> AtomicFdResult {
    let Some(class) = decls.classes.get(&query.class) else {
        return AtomicFdResult::None;
    };
    if class.fundeps.is_empty() {
        return AtomicFdResult::None;
    }
    let class_givens: Vec<(usize, &Constraint)> = givens
        .atomic
        .iter()
        .enumerate()
        .filter_map(|(idx, (_, g))| (g.class == query.class).then_some((idx, g)))
        .collect();
    if class_givens.is_empty() {
        return AtomicFdResult::None;
    }

    let mut acc = AtomicFdAcc::default();
    for fd in &class.fundeps {
        collect_atomic_fd(decls, &class_givens, query, fd, &mut acc);
    }
    check_atomic_cross_fd(decls, &mut acc);
    if !acc.conflicts.is_empty() {
        let mut paths: Vec<Path> = acc
            .conflicts
            .into_iter()
            .map(|_| Path::new("$given", &query.class.name))
            .collect();
        paths.sort();
        return AtomicFdResult::Conflict(paths);
    }

    acc.ready_targets
        .retain(|(cols, _)| !cols.iter().any(|j| acc.unknown_columns.contains(j)));
    apply_atomic_fd_targets(
        decls,
        givens,
        instances,
        query,
        &acc.ready_targets,
        metas,
        depth,
    )
}

fn collect_atomic_fd(
    decls: &Decls,
    class_givens: &[(usize, &Constraint)],
    query: &Constraint,
    fd: &Fundep,
    acc: &mut AtomicFdAcc,
) {
    let mut matched: Vec<(usize, &Constraint)> = Vec::new();
    let mut unknown_from: Vec<&Constraint> = Vec::new();
    for &(idx, g) in class_givens {
        match match_rigid_slice(decls, &g.args, &query.args, &fd.from) {
            TriMatch::Yes => matched.push((idx, g)),
            TriMatch::Unknown => unknown_from.push(g),
            TriMatch::No => {}
        }
    }
    if matched.is_empty() {
        return;
    }
    let mut fd_conflict = false;
    let mut fd_unknown = false;
    for a in 0..matched.len() {
        for b in (a + 1)..matched.len() {
            match match_rigid_slice(decls, &matched[a].1.args, &matched[b].1.args, &fd.to) {
                TriMatch::No => {
                    fd_conflict = true;
                    acc.conflicts.insert(matched[a].0);
                    acc.conflicts.insert(matched[b].0);
                }
                TriMatch::Unknown => fd_unknown = true,
                TriMatch::Yes => {}
            }
        }
    }
    for &(idx, g) in &matched {
        for &j in &fd.to {
            if let Some(ty) = g.args.get(j) {
                acc.column_claims
                    .entry(j)
                    .or_default()
                    .push((idx, ty.clone()));
            }
        }
    }
    if fd_conflict {
        return;
    }
    let first = matched[0].1;
    if !fd_unknown
        && unknown_from
            .iter()
            .any(|u| match_rigid_slice(decls, &u.args, &first.args, &fd.to) != TriMatch::Yes)
    {
        fd_unknown = true;
    }
    if fd_unknown {
        acc.unknown_columns.extend(fd.to.iter().copied());
        return;
    }
    if let Some(targets) = fd
        .to
        .iter()
        .map(|&j| first.args.get(j).cloned())
        .collect::<Option<Vec<_>>>()
    {
        acc.ready_targets.push((fd.to.clone(), targets));
    }
}

fn check_atomic_cross_fd(decls: &Decls, acc: &mut AtomicFdAcc) {
    for (col, claims) in &acc.column_claims {
        for a in 0..claims.len() {
            for b in (a + 1)..claims.len() {
                let (idx_a, ty_a) = &claims[a];
                let (idx_b, ty_b) = &claims[b];
                if idx_a == idx_b {
                    continue;
                }
                match rigid_eq(decls, ty_a, ty_b) {
                    TriMatch::No => {
                        acc.conflicts.insert(*idx_a);
                        acc.conflicts.insert(*idx_b);
                    }
                    TriMatch::Unknown => {
                        acc.unknown_columns.insert(*col);
                    }
                    TriMatch::Yes => {}
                }
            }
        }
    }
}

fn apply_atomic_fd_targets(
    decls: &Decls,
    givens: &ClosedGivens,
    instances: &[InstanceDecl],
    query: &Constraint,
    ready_targets: &[(Vec<usize>, Vec<Type>)],
    metas: &mut MetaEnv,
    depth: usize,
) -> AtomicFdResult {
    let has_diff = ready_targets.iter().any(|(cols, targets)| {
        cols.iter()
            .zip(targets)
            .any(|(&j, target)| query.args.get(j) != Some(target))
    });
    if !has_diff {
        return AtomicFdResult::None;
    }
    let snapshot = metas.clone();
    for (cols, targets) in ready_targets {
        for (&j, target) in cols.iter().zip(targets) {
            let Some(arg) = query.args.get(j) else {
                *metas = snapshot;
                return AtomicFdResult::None;
            };
            if !metas.unify(arg, target) {
                *metas = snapshot;
                return AtomicFdResult::None;
            }
        }
    }
    let refined = metas.resolve_constraint(query);
    if refined == *query {
        *metas = snapshot;
        return AtomicFdResult::None;
    }
    let outcome = entail_inner(decls, givens, instances, &refined, metas, depth + 1);
    match &outcome {
        Ok(_) | Err(ElabError::Stuck(_)) => AtomicFdResult::Improved(outcome),
        Err(ElabError::NoInstance(_) | ElabError::Ambiguous(..) | ElabError::DepthLimit(_)) => {
            *metas = snapshot;
            AtomicFdResult::Improved(outcome)
        }
    }
}
