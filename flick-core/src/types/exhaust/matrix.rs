use std::iter;

use super::super::patterns::{Ctor, Pat};
use super::super::ty::Type;

type VariantKey<'a> = (&'a str, &'a str, &'a str);

fn variant_key(ctor: &Ctor) -> Option<VariantKey<'_>> {
    match ctor {
        Ctor::Variant { module, ty, name } => Some((module, ty, name)),
        _ => None,
    }
}

/// Named constructors are disjoint, so only their own rows and wildcards
/// can cover them. Other heads keep the general matrix algorithm.
pub(super) struct VariantRows<'p> {
    named: Vec<(VariantKey<'p>, usize)>,
    wildcards: Vec<usize>,
    seen: Vec<&'p Ctor>,
}

impl<'p> VariantRows<'p> {
    pub(super) fn new(rows: &'p [Vec<Pat>]) -> Option<Self> {
        let mut named = Vec::new();
        let mut wildcards = Vec::new();
        for (at, row) in rows.iter().enumerate() {
            match &row[0] {
                Pat::Wild => wildcards.push(at),
                Pat::Ctor(ctor, _) => named.push((variant_key(ctor)?, at)),
                _ => return None,
            }
        }
        named.sort_unstable();
        let mut first: Vec<usize> = named
            .iter()
            .enumerate()
            .filter(|(i, (key, _))| *i == 0 || named[i - 1].0 != *key)
            .map(|(_, (_, at))| *at)
            .collect();
        // Missing-pattern diagnostics use first-seen constructor order.
        first.sort_unstable();
        let seen = first
            .into_iter()
            .map(|at| match &rows[at][0] {
                Pat::Ctor(ctor, _) => ctor,
                _ => unreachable!("only named constructors have an index"),
            })
            .collect();
        Some(Self {
            named,
            wildcards,
            seen,
        })
    }

    pub(super) fn seen(&self) -> &[&'p Ctor] {
        &self.seen
    }

    pub(super) fn contains(&self, ctor: &Ctor) -> bool {
        variant_key(ctor).is_some_and(|key| {
            self.named
                .binary_search_by(|(other, _)| other.cmp(&key))
                .is_ok()
        })
    }

    /// Matching rows from a prefix of the indexed matrix, in their original order.
    pub(super) fn matching<'r>(
        &'r self,
        rows: &'r [Vec<Pat>],
        ctor: &'r Ctor,
    ) -> impl Iterator<Item = &'r Vec<Pat>> {
        self.matching_indices(rows.len(), ctor)
            .map(move |at| &rows[at])
    }

    pub(super) fn matching_indices<'r>(
        &'r self,
        limit: usize,
        ctor: &'r Ctor,
    ) -> impl Iterator<Item = usize> + 'r {
        let named = variant_key(ctor).map_or(&[][..], |key| {
            let start = self.named.partition_point(|(other, _)| *other < key);
            let count = self.named[start..].partition_point(|(other, _)| *other == key);
            &self.named[start..start + count]
        });
        let mut named = named
            .iter()
            .map(|(_, at)| *at)
            .take_while(move |at| *at < limit)
            .peekable();
        let mut wildcards = self
            .wildcards
            .iter()
            .copied()
            .take_while(move |at| *at < limit)
            .peekable();
        // Merge the two ordered lists to retain the matrix's witness order.
        iter::from_fn(move || match (named.peek(), wildcards.peek()) {
            (Some(a), Some(b)) if a < b => named.next(),
            (_, Some(_)) => wildcards.next(),
            _ => named.next(),
        })
    }
}

pub(super) fn distinct_heads(rows: &[Vec<Pat>]) -> Vec<&Ctor> {
    let mut seen = Vec::new();
    for row in rows {
        if let Pat::Ctor(ctor, _) = &row[0]
            && !seen.contains(&ctor)
        {
            seen.push(ctor);
        }
    }
    seen
}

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

pub(super) fn specialize<'p>(
    rows: impl IntoIterator<Item = &'p Vec<Pat>>,
    ctor: &Ctor,
    arity: usize,
) -> Vec<Vec<Pat>> {
    rows.into_iter()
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
