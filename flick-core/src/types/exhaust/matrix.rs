use std::iter;

use super::super::patterns::{Ctor, Pat};
use super::super::ty::Type;

pub(in crate::types) fn arity(scheme: &Type) -> usize {
    let mut t = scheme;
    while let Type::Forall { body, .. } = t {
        t = body;
    }
    let mut n = 0;
    while let Type::Fun { result, .. } = t {
        n += 1;
        t = result;
    }
    n
}

/// Rows with an or-pattern in front split into one row per alternative.
pub(super) fn expand(row: &[Pat]) -> Vec<Vec<Pat>> {
    match &row[0] {
        Pat::Or(alternatives) => alternatives
            .iter()
            .flat_map(|alt| {
                let r: Vec<Pat> = iter::once(alt.clone())
                    .chain(row[1..].iter().cloned())
                    .collect();
                expand(&r)
            })
            .collect(),
        _ => vec![row.to_vec()],
    }
}

pub(super) fn specialize(rows: &[Vec<Pat>], ctor: &Ctor, arity: usize) -> Vec<Vec<Pat>> {
    rows.iter()
        .filter_map(|row| {
            let args = match &row[0] {
                Pat::Ctor(c, args) if covers(c, ctor) => {
                    let mut args = args.clone();
                    args.resize(arity, Pat::Wild);
                    args
                }
                Pat::Wild => vec![Pat::Wild; arity],
                _ => return None,
            };
            Some(args.into_iter().chain(row[1..].iter().cloned()).collect())
        })
        .collect()
}

/// Whether the constructor of a pattern matches every value of `ctor`:
/// `[a, ...rest]` matches the lists of one item and more.
pub(super) fn covers(head: &Ctor, ctor: &Ctor) -> bool {
    match (head, ctor) {
        (Ctor::ListRest(m), Ctor::List(n) | Ctor::ListRest(n)) => n >= m,
        _ => head == ctor,
    }
}

/// The lengths a list's patterns tell apart, once one has a rest: each
/// length up to the longest pattern, then every longer list together.
pub(super) fn list_ctors<'c>(heads: impl Iterator<Item = &'c Ctor>) -> Option<Vec<(Ctor, usize)>> {
    let (mut exact, mut rest) = (0, None);
    for head in heads {
        match head {
            Ctor::List(n) => exact = exact.max(n + 1),
            Ctor::ListRest(m) => rest = Some(rest.unwrap_or(0).max(*m)),
            _ => {}
        }
    }
    let longest = exact.max(rest?);
    Some(
        (0..longest)
            .map(|n| (Ctor::List(n), n))
            .chain(iter::once((Ctor::ListRest(longest), longest)))
            .collect(),
    )
}

/// Labels the record patterns of the first column mention, sorted.
pub(super) fn labels(rows: &[Vec<Pat>], extra: Option<&Vec<(String, Pat)>>) -> Vec<String> {
    let mut labels: Vec<String> = rows
        .iter()
        .filter_map(|r| match &r[0] {
            Pat::Record(fields) => Some(fields),
            _ => None,
        })
        .chain(extra)
        .flat_map(|fields| fields.iter().map(|(l, _)| l.clone()))
        .collect();
    labels.sort();
    labels.dedup();
    labels
}

pub(super) fn record_args(pat: &Pat, labels: &[String]) -> Vec<Pat> {
    labels
        .iter()
        .map(|label| match pat {
            Pat::Record(fields) => fields
                .iter()
                .find(|(l, _)| l == label)
                .map_or(Pat::Wild, |(_, p)| p.clone()),
            _ => Pat::Wild,
        })
        .collect()
}

pub(super) fn specialize_record(rows: &[Vec<Pat>], labels: &[String]) -> Vec<Vec<Pat>> {
    rows.iter()
        .map(|row| {
            record_args(&row[0], labels)
                .into_iter()
                .chain(row[1..].iter().cloned())
                .collect()
        })
        .collect()
}

pub(super) fn rebuild(ctor: &Ctor, mut witness: Vec<Pat>, arity: usize) -> Vec<Pat> {
    let rest = witness.split_off(arity);
    iter::once(Pat::Ctor(ctor.clone(), witness))
        .chain(rest)
        .collect()
}

pub(super) fn rebuild_record(labels: &[String], mut witness: Vec<Pat>) -> Vec<Pat> {
    let rest = witness.split_off(labels.len());
    let fields = labels.iter().cloned().zip(witness).collect();
    iter::once(Pat::Record(fields)).chain(rest).collect()
}
