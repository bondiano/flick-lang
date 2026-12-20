//! Pure signature decomposition, permutation search, and ranking for `:search`.
//!
//! Matches a candidate scheme against a generalized query type by:
//! - Instantiating candidate type variables against rigid query variables
//!   (and flexible query `_` wildcards),
//! - Allowing argument permutations (ranked by inversion count),
//! - Comparing class constraints, effect rows, and capture/region qualifiers
//!   by subsumption,
//! - Scoring edit distance so `Exact < Instantiation < Permutation < ExtraConstraints`.

use std::collections::BTreeSet;

use crate::types::{Atom, Elem, Type};

use super::constraints::{ClassEnv, check_constraints};
use super::unify::{Matcher, Polarity};

/// Coarse match tier ordered best-first:
/// `Exact < Instantiation < Permutation < ExtraConstraints`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MatchKind {
    /// Alpha-equivalent signature in the same argument order with no extra constraints.
    Exact,
    /// Matched in the same argument order after instantiating candidate variables
    /// or subsuming effect/capture rows.
    Instantiation,
    /// Matched after permuting function arguments.
    Permutation,
    /// Matched with extra unsatisfied class constraints on the candidate.
    ExtraConstraints,
}

/// Edit-distance score for a type-search match, ordered best-first.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MatchDistance {
    pub kind: MatchKind,
    pub extra_constraints: u16,
    pub permutation_swaps: u16,
    pub instantiations: u16,
    pub subsumption_steps: u16,
}

impl MatchDistance {
    fn from_counts(
        extra_constraints: u16,
        permutation_swaps: u16,
        instantiations: u16,
        subsumption_steps: u16,
    ) -> Self {
        let kind = if extra_constraints > 0 {
            MatchKind::ExtraConstraints
        } else if permutation_swaps > 0 {
            MatchKind::Permutation
        } else if instantiations > 0 || subsumption_steps > 0 {
            MatchKind::Instantiation
        } else {
            MatchKind::Exact
        };
        Self {
            kind,
            extra_constraints,
            permutation_swaps,
            instantiations,
            subsumption_steps,
        }
    }
}

/// Pre-decomposed signature stored in [`super::SearchIndex`] for fast matching.
#[derive(Debug, Clone)]
pub(super) struct DecomposedSig {
    pub constraints: Vec<Type>,
    pub params: Vec<Type>,
    pub result: Type,
    /// Combined effectful flag across all arrows of this function.
    pub any_effectful: bool,
    /// Every effect row of these arrows names only row variables, so the
    /// function is pure when they are empty.
    pub may_be_pure: bool,
    /// Combined service rows across all arrows of this function.
    pub combined_services: Vec<Type>,
    /// Combined error rows across all arrows of this function.
    pub combined_errors: Vec<Type>,
}

/// Maximum number of parameters for full permutation backtracking.
const MAX_PERM_ARGS: usize = 7;

/// Decomposes a scheme into top-level `(constraints, params, result)`.
pub(super) fn decompose_signature(ty: &Type) -> DecomposedSig {
    let mut constraints = Vec::new();
    let mut cur = ty;
    loop {
        match cur {
            Type::Forall {
                constraints: cs,
                body,
                ..
            } => {
                constraints.extend(cs.iter().cloned());
                cur = body;
            }
            Type::Captured { ty: inner, .. } | Type::Bounded { ty: inner, .. }
                if matches!(
                    unwrap_wrappers(inner),
                    Type::Fun { .. } | Type::Forall { .. }
                ) =>
            {
                cur = inner;
            }
            _ => break,
        }
    }

    let mut params = Vec::new();
    let mut any_effectful = false;
    let mut may_be_pure = true;
    let mut combined_services = Vec::new();
    let mut combined_errors = Vec::new();
    loop {
        match cur {
            Type::Fun {
                param,
                effects,
                result,
                ..
            } => {
                if let Some(eff) = effects {
                    any_effectful = true;
                    may_be_pure &= row_vars_only(&eff.services) && row_vars_only(&eff.errors);
                    combined_services.push(eff.services.clone());
                    combined_errors.push(eff.errors.clone());
                }
                params.push((**param).clone());
                cur = result;
            }
            // Intermediate curried stages carry compiler-inserted capture qualifiers
            // (`(a -> b)^c -> (List a -> List b)^{...}`); unwrap them so all curried
            // parameters stay flat.
            Type::Captured { ty: inner, .. } | Type::Bounded { ty: inner, .. }
                if matches!(unwrap_wrappers(inner), Type::Fun { .. }) =>
            {
                cur = inner;
            }
            Type::Forall {
                constraints: cs,
                body,
                ..
            } if matches!(unwrap_wrappers(body), Type::Fun { .. }) => {
                constraints.extend(cs.iter().cloned());
                cur = body;
            }
            _ => break,
        }
    }

    DecomposedSig {
        constraints,
        params,
        result: cur.clone(),
        any_effectful,
        may_be_pure,
        combined_services,
        combined_errors,
    }
}

/// Whether the row `ty` holds nothing but row variables.
fn row_vars_only(ty: &Type) -> bool {
    match ty {
        Type::Row(row) => {
            row.entries.iter().all(|(elem, _)| {
                matches!(
                    elem,
                    Elem::Service(Atom::Var(_))
                        | Elem::Error(Atom::Var(_))
                        | Elem::Capture(Atom::Var(_))
                        | Elem::Live
                        | Elem::Provided(_)
                        | Elem::ProvidedAny
                )
            }) && row.tail.as_deref().is_none_or(row_vars_only)
        }
        Type::Union(a, b) => row_vars_only(a) && row_vars_only(b),
        Type::Without { row, .. } => row_vars_only(row),
        Type::Var(_) => true,
        _ => false,
    }
}

fn unwrap_wrappers(mut ty: &Type) -> &Type {
    loop {
        match ty {
            Type::Captured { ty: inner, .. }
            | Type::Bounded { ty: inner, .. }
            | Type::Forall { body: inner, .. } => ty = inner,
            _ => return ty,
        }
    }
}

/// Attempts to match `cand` against `query`, returning the best [`MatchDistance`].
pub(super) fn match_signature(
    cand: &DecomposedSig,
    query: &DecomposedSig,
    query_wildcards: &BTreeSet<String>,
    class_env: &ClassEnv,
) -> Option<MatchDistance> {
    if cand.params.len() != query.params.len() {
        return None;
    }

    // Pure queries cannot accept effectful candidates at the top level, unless
    // their effect rows are only variables that can be empty.
    if cand.any_effectful && !query.any_effectful && !cand.may_be_pure {
        return None;
    }

    // Avoid bare `forall a. a` matching 0-argument concrete queries.
    if cand.params.is_empty()
        && matches!(unwrap_wrappers(&cand.result), Type::Var(_))
        && !matches!(unwrap_wrappers(&query.result), Type::Var(_))
    {
        return None;
    }

    // O(1) non-binding return-head filter before exploring parameters/permutations.
    if !result_head_compatible(&cand.result, &query.result, query_wildcards) {
        return None;
    }

    let base = Matcher::new(query_wildcards);
    let n = cand.params.len();
    if n == 0 {
        return finish_match(base, cand, query, 0, class_env);
    }

    // Fast path: identity permutation first.
    let mut best: Option<MatchDistance> = None;
    let identity: Vec<usize> = (0..n).collect();
    if let Some(dist) = try_permutation(&base, cand, query, &identity, 0, class_env) {
        if dist.kind == MatchKind::Exact {
            return Some(dist);
        }
        best = Some(dist);
    }

    if (2..=MAX_PERM_ARGS).contains(&n) {
        let mut used = vec![false; n];
        let mut perm = Vec::with_capacity(n);
        search_permutations(
            &base, cand, query, 0, &mut used, &mut perm, &mut best, class_env,
        );
    }

    best
}

#[expect(clippy::too_many_arguments, reason = "backtracking search state")]
fn search_permutations(
    matcher: &Matcher,
    cand: &DecomposedSig,
    query: &DecomposedSig,
    pos: usize,
    used: &mut [bool],
    perm: &mut Vec<usize>,
    best: &mut Option<MatchDistance>,
    class_env: &ClassEnv,
) {
    let n = cand.params.len();
    if pos == n {
        let swaps = inversion_count(perm);
        if swaps == 0 {
            return;
        }
        if let Some(dist) = finish_match(matcher.clone(), cand, query, swaps, class_env)
            && best.is_none_or(|b| dist < b)
        {
            *best = Some(dist);
        }
        return;
    }

    for cand_idx in 0..n {
        if used[cand_idx] {
            continue;
        }
        let mut next = matcher.clone();
        if !next.subsume(
            &cand.params[cand_idx],
            &query.params[pos],
            Polarity::Contravariant,
        ) {
            continue;
        }
        used[cand_idx] = true;
        perm.push(cand_idx);
        search_permutations(&next, cand, query, pos + 1, used, perm, best, class_env);
        perm.pop();
        used[cand_idx] = false;
    }
}

fn try_permutation(
    base: &Matcher,
    cand: &DecomposedSig,
    query: &DecomposedSig,
    perm: &[usize],
    swaps: u16,
    class_env: &ClassEnv,
) -> Option<MatchDistance> {
    let mut m = base.clone();
    for (q_idx, &c_idx) in perm.iter().enumerate() {
        if !m.subsume(
            &cand.params[c_idx],
            &query.params[q_idx],
            Polarity::Contravariant,
        ) {
            return None;
        }
    }
    finish_match(m, cand, query, swaps, class_env)
}

fn finish_match(
    mut m: Matcher,
    cand: &DecomposedSig,
    query: &DecomposedSig,
    swaps: u16,
    class_env: &ClassEnv,
) -> Option<MatchDistance> {
    if !m.subsume(&cand.result, &query.result, Polarity::Covariant) {
        return None;
    }
    if query.any_effectful {
        if cand.any_effectful {
            let cand_srv = combine_rows(&cand.combined_services);
            let query_srv = combine_rows(&query.combined_services);
            if !m.subsume_row(&cand_srv, &query_srv, Polarity::Covariant, false) {
                return None;
            }
            let cand_err = combine_rows(&cand.combined_errors);
            let query_err = combine_rows(&query.combined_errors);
            if !m.subsume_row(&cand_err, &query_err, Polarity::Covariant, false) {
                return None;
            }
        } else {
            m.subsumption_steps = m.subsumption_steps.saturating_add(1);
        }
    } else if cand.any_effectful {
        // A pure query takes an effect-polymorphic candidate whose rows can all be empty.
        let empty = Type::empty_row();
        let cand_srv = combine_rows(&cand.combined_services);
        let cand_err = combine_rows(&cand.combined_errors);
        if !m.subsume_row(&cand_srv, &empty, Polarity::Covariant, false)
            || !m.subsume_row(&cand_err, &empty, Polarity::Covariant, false)
        {
            return None;
        }
    }

    let extra_constraints =
        check_constraints(&m, &cand.constraints, &query.constraints, class_env)?;
    let instantiations = m.instantiation_count();
    Some(MatchDistance::from_counts(
        extra_constraints,
        swaps,
        instantiations,
        m.subsumption_steps,
    ))
}

fn combine_rows(rows: &[Type]) -> Type {
    rows.iter()
        .cloned()
        .reduce(|a, b| Type::Union(Box::new(a), Box::new(b)))
        .unwrap_or_else(Type::empty_row)
}

fn inversion_count(perm: &[usize]) -> u16 {
    let mut inv = 0u16;
    for i in 0..perm.len() {
        for j in (i + 1)..perm.len() {
            if perm[i] > perm[j] {
                inv = inv.saturating_add(1);
            }
        }
    }
    inv
}

/// Cheap non-binding return-type compatibility check to prune impossible
/// candidates before binding variables or exploring argument permutations.
fn result_head_compatible(cand: &Type, query: &Type, query_wildcards: &BTreeSet<String>) -> bool {
    let c = unwrap_wrappers(cand);
    let q = unwrap_wrappers(query);
    let (c_head, c_args) = c.spine();
    let (q_head, q_args) = q.spine();
    if matches!(c_head, Type::Var(_) | Type::Error | Type::Meta(_)) {
        return true;
    }
    if let Type::Var(qv) = q_head {
        return query_wildcards.contains(qv);
    }
    match (c_head, q_head) {
        (
            Type::Con {
                module: m1,
                name: n1,
            },
            Type::Con {
                module: m2,
                name: n2,
            },
        ) => {
            n1 == n2 && (m1 == m2 || m1.is_empty() || m2.is_empty()) && c_args.len() == q_args.len()
        }
        (Type::Tuple(xs), Type::Tuple(ys)) => xs.len() == ys.len(),
        (Type::Record(_), Type::Record(_))
        | (Type::Fun { .. }, Type::Fun { .. })
        | (Type::Row(_), Type::Row(_))
        | (Type::Symbol(_), Type::Symbol(_))
        | (_, Type::Error) => true,
        _ => false,
    }
}
