//! Direction-aware tri-state head matching (`collect_match`, `match_head_tri`,
//! `match_instance`) for B1 instance selection.

use std::collections::{HashMap, HashSet};

use super::lattice::{join_ty, meet_ty};
use super::matching_rows::{has_meta, match_caps, match_row, match_stage};
use super::sub::split_caps;
use super::{Constraint, InstanceDecl, SubstVal, TypeSubst, class_sign, data_sign, serves};
use crate::decls::Decls;
use crate::syntax::Name;
use crate::types::{Caps, Fields, Kind, Row, Type, Var};
use crate::variance::{Sign, spine};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TriMatch {
    Yes,
    Unknown,
    No,
}

impl TriMatch {
    pub(super) fn and(self, next: impl FnOnce() -> Self) -> Self {
        match self {
            Self::No => Self::No,
            Self::Yes => next(),
            Self::Unknown if next() == Self::No => Self::No,
            Self::Unknown => Self::Unknown,
        }
    }
}

/// Tri-state head-matching outcome mirroring the production solver's
/// `Match::{Yes, Unknown, No}` under unresolved `Var::Meta` placeholders.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum HeadMatch {
    Yes(TypeSubst),
    Unknown,
    No,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Dir {
    Eq,
    /// `pattern[σ] ≤ target`
    Sub,
    /// `target ≤ pattern[σ]`
    Sup,
}

impl Dir {
    pub(super) fn flip(self) -> Self {
        match self {
            Dir::Eq => Dir::Eq,
            Dir::Sub => Dir::Sup,
            Dir::Sup => Dir::Sub,
        }
    }
}

#[derive(Default)]
pub(super) struct VarBounds {
    pub(super) exact: HashMap<Name, Type>,
    pub(super) lower: HashMap<Name, Vec<Type>>,
    pub(super) upper: HashMap<Name, Vec<Type>>,
    pub(super) rows: HashMap<Name, Row>,
    pub(super) caps: HashMap<Name, Caps>,
}

fn bind_head_var(n: &Name, target: &Type, dir: Dir, bounds: &mut VarBounds) -> TriMatch {
    match dir {
        Dir::Eq => {
            if let Some(prev) = bounds.exact.get(n) {
                return if prev == target {
                    TriMatch::Yes
                } else if has_meta(prev) || has_meta(target) {
                    TriMatch::Unknown
                } else {
                    TriMatch::No
                };
            }
            bounds.exact.insert(n.clone(), target.clone());
        }
        Dir::Sub => {
            if let Some(existing) = bounds.upper.get(n)
                && existing
                    .iter()
                    .any(|prev| prev != target && (has_meta(prev) || has_meta(target)))
            {
                return TriMatch::Unknown;
            }
            bounds
                .upper
                .entry(n.clone())
                .or_default()
                .push(target.clone());
        }
        Dir::Sup => {
            if let Some(existing) = bounds.lower.get(n)
                && existing
                    .iter()
                    .any(|prev| prev != target && (has_meta(prev) || has_meta(target)))
            {
                return TriMatch::Unknown;
            }
            bounds
                .lower
                .entry(n.clone())
                .or_default()
                .push(target.clone());
        }
    }
    TriMatch::Yes
}

fn match_records(
    decls: &Decls,
    head_vars: &HashSet<Name>,
    f: &Fields,
    g: &Fields,
    dir: Dir,
    bounds: &mut VarBounds,
) -> TriMatch {
    if f.tail.is_none() && g.tail.is_none() {
        return if f.fields.keys().eq(g.fields.keys()) {
            f.fields
                .values()
                .zip(g.fields.values())
                .fold(TriMatch::Yes, |m, (x, y)| {
                    m.and(|| collect_match(decls, head_vars, x, y, dir, bounds))
                })
        } else {
            TriMatch::No
        };
    }
    if f.tail.is_none() && matches!(g.tail, Some(Var::Meta(_))) {
        if g.fields.keys().any(|k| !f.fields.contains_key(k)) {
            return TriMatch::No;
        }
        let fields_m = f.fields.iter().fold(TriMatch::Yes, |m, (k, x)| {
            m.and(|| match g.fields.get(k) {
                Some(y) => collect_match(decls, head_vars, x, y, dir, bounds),
                None => TriMatch::Unknown,
            })
        });
        return fields_m.and(|| TriMatch::Unknown);
    }
    if f == g { TriMatch::Yes } else { TriMatch::No }
}

pub(super) fn collect_match(
    decls: &Decls,
    head_vars: &HashSet<Name>,
    pat: &Type,
    target: &Type,
    dir: Dir,
    bounds: &mut VarBounds,
) -> TriMatch {
    if let Type::Var(Var::Named(n)) = pat
        && head_vars.contains(n)
    {
        return bind_head_var(n, target, dir, bounds);
    }

    let (p_bare, p_caps) = split_caps(pat);
    let (t_bare, t_caps) = split_caps(target);
    let caps_m = match_caps(head_vars, &p_caps, &t_caps, dir, bounds);
    if caps_m == TriMatch::No {
        return TriMatch::No;
    }
    if matches!(p_bare, Type::Var(Var::Meta(_))) || matches!(t_bare, Type::Var(Var::Meta(_))) {
        return if p_bare == t_bare {
            caps_m
        } else {
            caps_m.and(|| TriMatch::Unknown)
        };
    }

    let body_m = match (p_bare, t_bare) {
        (Type::Fun(p1, s1, r1), Type::Fun(p2, s2, r2)) => {
            collect_match(decls, head_vars, p1, p2, dir.flip(), bounds)
                .and(|| match_stage(decls, head_vars, s1, s2, dir, bounds))
                .and(|| collect_match(decls, head_vars, r1, r2, dir, bounds))
        }
        (Type::Eff(r1, e1, a1), Type::Eff(r2, e2, a2)) => {
            match_row(decls, head_vars, r1, r2, dir, bounds)
                .and(|| match_row(decls, head_vars, e1, e2, dir, bounds))
                .and(|| collect_match(decls, head_vars, a1, a2, dir, bounds))
        }
        (Type::Tuple(xs), Type::Tuple(ys)) if xs.len() == ys.len() => {
            xs.iter().zip(ys.iter()).fold(TriMatch::Yes, |m, (x, y)| {
                m.and(|| collect_match(decls, head_vars, x, y, dir, bounds))
            })
        }
        (Type::Record(f), Type::Record(g)) => match_records(decls, head_vars, f, g, dir, bounds),
        (Type::App(h1, a1), Type::App(h2, a2)) => {
            if let (Some((c1, xs)), Some((c2, ys))) = (spine(p_bare), spine(t_bare)) {
                if c1 != c2 || xs.len() != ys.len() {
                    TriMatch::No
                } else {
                    xs.iter()
                        .zip(ys.iter())
                        .enumerate()
                        .fold(TriMatch::Yes, |m, (j, (x, y))| {
                            m.and(|| match (dir, data_sign(decls, c1, j)) {
                                (Dir::Eq, _) | (_, Sign::Inv | Sign::Bi) => {
                                    collect_match(decls, head_vars, x, y, Dir::Eq, bounds)
                                }
                                (_, Sign::Pos) => {
                                    collect_match(decls, head_vars, x, y, dir, bounds)
                                }
                                (_, Sign::Neg) => {
                                    collect_match(decls, head_vars, x, y, dir.flip(), bounds)
                                }
                            })
                        })
                }
            } else {
                collect_match(decls, head_vars, h1, h2, Dir::Eq, bounds)
                    .and(|| collect_match(decls, head_vars, a1, a2, Dir::Eq, bounds))
            }
        }
        (Type::Dict(c1, xs), Type::Dict(c2, ys)) if c1 == c2 && xs.len() == ys.len() => xs
            .iter()
            .zip(ys.iter())
            .enumerate()
            .fold(TriMatch::Yes, |m, (j, (x, y))| {
                m.and(|| match (dir, class_sign(decls, c1, j)) {
                    (Dir::Eq, _) | (_, Sign::Inv | Sign::Bi) => {
                        collect_match(decls, head_vars, x, y, Dir::Eq, bounds)
                    }
                    (_, Sign::Pos) => collect_match(decls, head_vars, x, y, dir, bounds),
                    (_, Sign::Neg) => collect_match(decls, head_vars, x, y, dir.flip(), bounds),
                })
            }),
        (Type::Ref(x), Type::Ref(y)) => collect_match(decls, head_vars, x, y, Dir::Eq, bounds),
        (Type::Impl(ri1, r1), Type::Impl(ri2, r2)) => {
            match_row(decls, head_vars, ri1, ri2, Dir::Eq, bounds)
                .and(|| match_row(decls, head_vars, r1, r2, Dir::Eq, bounds))
        }
        (Type::Errors(r1), Type::Errors(r2))
        | (Type::Tag(r1), Type::Tag(r2))
        | (Type::Env(r1), Type::Env(r2)) => match_row(decls, head_vars, r1, r2, Dir::Eq, bounds),
        _ if p_bare == t_bare => TriMatch::Yes,
        _ => TriMatch::No,
    };
    caps_m.and(|| body_m)
}

/// Direction-aware one-way matching of `inst` against `query`.
///
/// Returns `Some(σ)` only when `serves(decls, query, inst.head[σ])` holds
/// (sound by final verification against [`serves`]).
pub fn match_instance(decls: &Decls, inst: &InstanceDecl, query: &Constraint) -> Option<TypeSubst> {
    match match_head_tri(decls, &inst.vars, &inst.head, query) {
        HeadMatch::Yes(sigma) => Some(sigma),
        HeadMatch::Unknown | HeadMatch::No => None,
    }
}

/// Tri-state version of [`serves`] accounting for unresolved `Var::Meta`
/// placeholders in either `query` or `given`.
pub(super) fn given_serves_tri(decls: &Decls, query: &Constraint, given: &Constraint) -> TriMatch {
    match match_head_tri(decls, &[], given, query) {
        HeadMatch::Yes(_) => TriMatch::Yes,
        HeadMatch::Unknown => TriMatch::Unknown,
        HeadMatch::No => TriMatch::No,
    }
}

/// Tri-state direction-aware one-way matching of a universally quantified
/// constraint head `∀vars. head` against `query` (shared by global instances
/// and quantified superclass givens).
pub(super) fn match_head_tri(
    decls: &Decls,
    vars: &[(Name, Kind)],
    head: &Constraint,
    query: &Constraint,
) -> HeadMatch {
    if head.class != query.class || head.args.len() != query.args.len() {
        return HeadMatch::No;
    }
    let head_vars: HashSet<Name> = vars.iter().map(|(v, _)| v.clone()).collect();
    let mut bounds = VarBounds::default();
    let mut outcome = TriMatch::Yes;
    for (j, (h, q)) in head.args.iter().zip(&query.args).enumerate() {
        let dir = match class_sign(decls, &query.class, j) {
            Sign::Pos => Dir::Sub,
            Sign::Neg => Dir::Sup,
            Sign::Inv | Sign::Bi => Dir::Eq,
        };
        let step = collect_match(decls, &head_vars, h, q, dir, &mut bounds);
        outcome = outcome.and(|| step);
        if outcome == TriMatch::No {
            return HeadMatch::No;
        }
    }
    if outcome == TriMatch::Unknown {
        return HeadMatch::Unknown;
    }
    let mut sigma = TypeSubst::new();
    for (v, k) in vars {
        match k {
            Kind::Services | Kind::Errors => {
                let row = bounds.rows.get(v).cloned().unwrap_or_else(Row::none);
                sigma.insert(v.clone(), SubstVal::Row(row));
            }
            Kind::Captures => {
                let caps = bounds.caps.get(v).cloned().unwrap_or_default();
                sigma.insert(v.clone(), SubstVal::Caps(caps));
            }
            _ => {
                let chosen = if let Some(t) = bounds.exact.get(v) {
                    t.clone()
                } else if let Some(lows) = bounds.lower.get(v) {
                    let mut acc = lows[0].clone();
                    for t in &lows[1..] {
                        let Some(joined) = join_ty(decls, &acc, t) else {
                            return HeadMatch::No;
                        };
                        acc = joined;
                    }
                    acc
                } else if let Some(highs) = bounds.upper.get(v) {
                    let mut acc = highs[0].clone();
                    for t in &highs[1..] {
                        let Some(met) = meet_ty(decls, &acc, t) else {
                            return HeadMatch::No;
                        };
                        acc = met;
                    }
                    acc
                } else {
                    continue;
                };
                sigma.insert(v.clone(), SubstVal::Type(chosen));
            }
        }
    }
    let instantiated = head.subst(decls, &sigma);
    if serves(decls, query, &instantiated) {
        HeadMatch::Yes(sigma)
    } else {
        HeadMatch::No
    }
}
