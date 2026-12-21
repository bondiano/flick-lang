//! Matching an instance head against a constraint, which binds only the
//! variables of the head, and unifying two heads, which coherence needs.
//! Both work on canonical types.

use super::has_metas;
use crate::types::type_let::neutral_call_equality;

pub(super) fn match_neutral(a: &Type, b: &Type) -> Option<Match> {
    neutral_call_equality(a, b).map(|equal| if equal { Match::Yes } else { Match::Unknown })
}
use crate::types::Elem;
use crate::types::local_storage::is_storage_slot;
use crate::types::regions::strip_live;
use crate::types::ty::{Binder, Index, Row, Type};
use crate::types::type_let::waits;

/// Whether a head matches; `Unknown` when only unknown types in the
/// constraint stand in the way.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Match {
    Yes,
    Unknown,
    No,
}

impl Match {
    pub(super) fn and(self, next: impl FnOnce() -> Match) -> Match {
        match self {
            Match::No => Match::No,
            Match::Yes => next(),
            Match::Unknown if next() == Match::No => Match::No,
            Match::Unknown => Match::Unknown,
        }
    }
}

pub type Subst = Vec<(String, Type)>;

/// Binds the variables of `pattern` so that it equals `target`.
pub fn match_type(pattern: &Type, target: &Type, subst: &mut Subst) -> Match {
    match_type_inner(None, pattern, target, subst)
}

/// Binds only variables listed in `bound_vars` so that `pattern` equals `target`;
/// any other `Type::Var` in `pattern` matches rigidly.
pub fn match_type_for_vars(
    bound_vars: &[Binder],
    pattern: &Type,
    target: &Type,
    subst: &mut Subst,
) -> Match {
    match_type_inner(Some(bound_vars), pattern, target, subst)
}

fn match_type_inner(
    bound_vars: Option<&[Binder]>,
    pattern: &Type,
    target: &Type,
    subst: &mut Subst,
) -> Match {
    match (pattern, target) {
        (_, Type::Error) => Match::Yes,
        (Type::Var(v), _) if bound_vars.is_none_or(|vs| vs.iter().any(|b| b.name == *v)) => {
            if is_storage_slot(target) {
                return Match::No;
            }
            match subst.iter().find(|(n, _)| n == v) {
                Some((_, bound)) if bound == target || same_but_live(bound, target) => Match::Yes,
                Some((_, bound)) if has_metas(bound) || has_metas(target) => Match::Unknown,
                Some(_) => Match::No,
                None => {
                    subst.push((v.clone(), target.clone()));
                    Match::Yes
                }
            }
        }
        (Type::Meta(_), _) if pattern == target => Match::Yes,
        (Type::Meta(_), _) | (_, Type::Meta(_)) => Match::Unknown,
        // a type-level call that waits may still reduce to what the head
        // names; a call is never taken apart to choose its arguments
        (_, Type::Index(_)) if waits(target) => Match::Unknown,
        // a qualifier not inferred yet may still close to one a bare head
        // admits: storage only its owner may use, or nothing
        (
            Type::App { .. } | Type::Con { .. } | Type::Fun { .. },
            Type::Captured { ty, captures, .. },
        ) if may_close_bare(captures) => {
            match_type_inner(bound_vars, pattern, ty, subst).and(|| Match::Unknown)
        }
        (Type::Index(p), Type::Index(t)) => match (&**p, &**t) {
            (Index::List(ps), Index::List(ts)) if ps.len() == ts.len() => {
                ps.iter().zip(ts).fold(Match::Yes, |m, (a, b)| {
                    m.and(|| match_type_inner(bound_vars, a, b, subst))
                })
            }
            _ if p == t => Match::Yes,
            _ => Match::No,
        },
        _ if let Some(result) = match_neutral(pattern, target) => result,
        (Type::App { head: h1, arg: a1 }, Type::App { head: h2, arg: a2 }) => {
            match_type_inner(bound_vars, h1, h2, subst)
                .and(|| match_type_inner(bound_vars, a1, a2, subst))
        }
        (
            Type::Fun {
                param: p1,
                effects: e1,
                result: r1,
                ..
            },
            Type::Fun {
                param: p2,
                effects: e2,
                result: r2,
                ..
            },
        ) => {
            let effects = match (e1, e2) {
                (None, None) => Match::Yes,
                (Some(x), Some(y)) => match_type_inner(bound_vars, &x.services, &y.services, subst)
                    .and(|| match_type_inner(bound_vars, &x.errors, &y.errors, subst)),
                (None, Some(y)) if !y.sync => {
                    let empty = Type::empty_row();
                    match_type_inner(bound_vars, &empty, &y.services, subst)
                        .and(|| match_type_inner(bound_vars, &empty, &y.errors, subst))
                }
                (Some(x), None) if !x.sync => {
                    let empty = Type::empty_row();
                    match_type_inner(bound_vars, &x.services, &empty, subst)
                        .and(|| match_type_inner(bound_vars, &x.errors, &empty, subst))
                }
                _ => Match::No,
            };
            effects
                .and(|| match_type_inner(bound_vars, p1, p2, subst))
                .and(|| match_type_inner(bound_vars, r1, r2, subst))
        }
        (Type::Tuple(x), Type::Tuple(y)) if x.len() == y.len() => {
            x.iter().zip(y).fold(Match::Yes, |m, (a, b)| {
                m.and(|| match_type_inner(bound_vars, a, b, subst))
            })
        }
        (
            Type::Captured {
                ty: p,
                captures: c1,
                ..
            },
            Type::Captured {
                ty: t,
                captures: c2,
                ..
            },
        ) => match_type_inner(bound_vars, p, t, subst)
            .and(|| match_type_inner(bound_vars, c1, c2, subst)),
        (Type::Record(p), Type::Record(t)) | (Type::Row(p), Type::Row(t)) => {
            match_row(bound_vars, p, t, subst)
        }
        _ if pattern == target => Match::Yes,
        _ => Match::No,
    }
}

/// An instance head names no `Live`, under typing-by-use a qualifier on a
/// purely non-runtime arrow carries no runtime use obligation, and the two
/// forms of a pure arrow are one type: none decides which instance applies
/// for a repeated polymorphic head variable.
fn same_but_live(bound: &Type, target: &Type) -> bool {
    let b = strip_pure_fun_caps(&strip_live(bound)).with_canonical_pure_arrows();
    let t = strip_pure_fun_caps(&strip_live(target)).with_canonical_pure_arrows();
    b == t
}

/// Whether a capture row is still open with nothing but storage only its
/// owner may use known in it.
fn may_close_bare(captures: &Type) -> bool {
    match captures {
        Type::Meta(_) => true,
        Type::Row(row) => {
            matches!(row.tail.as_deref(), Some(Type::Meta(_)))
                && (row.entries.iter()).all(|(label, _)| *label == Elem::Owner)
        }
        _ => false,
    }
}

fn is_pure_fun(ty: &Type) -> bool {
    matches!(ty, Type::Fun { effects: None, .. })
        && !ty.contains(&mut |t| {
            matches!(
                t,
                Type::Fun {
                    effects: Some(_),
                    ..
                }
            )
        })
}

fn strip_pure_fun_caps(ty: &Type) -> Type {
    match ty {
        Type::Captured { ty: inner, .. } if is_pure_fun(inner) => strip_pure_fun_caps(inner),
        other => other.map_children(&mut strip_pure_fun_caps),
    }
}

/// Every labelled entry of the pattern is in the target, but `Live`; the
/// pattern's tail takes the rest.
fn match_row(
    bound_vars: Option<&[Binder]>,
    pattern: &Row,
    target: &Row,
    subst: &mut Subst,
) -> Match {
    let open = matches!(target.tail.as_deref(), Some(Type::Meta(_)));
    let mut result = Match::Yes;
    for (label, p) in &pattern.entries {
        result = result.and(|| match target.get(label) {
            Some(t) => match_type_inner(bound_vars, p, t, subst),
            None if open => Match::Unknown,
            None => Match::No,
        });
    }
    let rest: Vec<(Elem, Type)> = target
        .entries
        .iter()
        .filter(|(l, _)| !matches!(l, Elem::Live) && pattern.get(l).is_none())
        .cloned()
        .collect();
    result.and(|| match pattern.tail.as_deref() {
        None if !rest.is_empty() => Match::No,
        None if open => Match::Unknown,
        None if target.tail.is_some() => Match::No,
        None => Match::Yes,
        Some(tail) => match (&rest[..], target.tail.as_deref()) {
            ([], Some(t)) => match_type_inner(bound_vars, tail, t, subst),
            _ => match_type_inner(
                bound_vars,
                tail,
                &Type::Row(Row {
                    entries: rest,
                    tail: target.tail.clone(),
                    ..Row::default()
                }),
                subst,
            ),
        },
    })
}

/// The variables of a head renamed apart from those of another.
pub fn rename(t: &Type, vars: &[String]) -> Type {
    let subst: Subst = vars
        .iter()
        .map(|v| (v.clone(), Type::Var(format!("{v}'"))))
        .collect();
    t.substitute(&subst)
}

/// Whether two heads with disjoint variables describe a common constraint.
pub fn unify_heads(left: &Type, right: &Type, subst: &mut Subst) -> bool {
    let (a, b) = (walk(left, subst), walk(right, subst));
    match (&a, &b) {
        (Type::Var(x), Type::Var(y)) if x == y => true,
        (Type::Var(x), t) | (t, Type::Var(x)) => {
            if resolve(t, subst).contains(&mut |n| *n == Type::Var(x.clone())) {
                return false;
            }
            subst.push((x.clone(), t.clone()));
            true
        }
        // Coherence requires disjoint heads; a blocked calculation does
        // not prove disjointness and cannot bind its input variables.
        _ if neutral_call_equality(&a, &b).is_some() => true,
        (Type::App { head: h1, arg: a1 }, Type::App { head: h2, arg: a2 }) => {
            unify_heads(h1, h2, subst) && unify_heads(a1, a2, subst)
        }
        (
            Type::Fun {
                param: p1,
                effects: e1,
                result: r1,
                ..
            },
            Type::Fun {
                param: p2,
                effects: e2,
                result: r2,
                ..
            },
        ) => {
            let effects = match (e1, e2) {
                (None, None) => true,
                (Some(x), Some(y)) => {
                    unify_heads(&x.services, &y.services, subst)
                        && unify_heads(&x.errors, &y.errors, subst)
                }
                (None, Some(y)) if !y.sync => {
                    let empty = Type::empty_row();
                    unify_heads(&empty, &y.services, subst) && unify_heads(&empty, &y.errors, subst)
                }
                (Some(x), None) if !x.sync => {
                    let empty = Type::empty_row();
                    unify_heads(&x.services, &empty, subst) && unify_heads(&x.errors, &empty, subst)
                }
                _ => false,
            };
            effects && unify_heads(p1, p2, subst) && unify_heads(r1, r2, subst)
        }
        (Type::Tuple(xs), Type::Tuple(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(one, other)| unify_heads(one, other, subst))
        }
        (Type::Record(xs), Type::Record(ys)) | (Type::Row(xs), Type::Row(ys)) => {
            unify_rows(xs, ys, subst)
        }
        _ => a == b,
    }
}

fn unify_rows(left: &Row, right: &Row, subst: &mut Subst) -> bool {
    let same = left.entries.len() == right.entries.len()
        && left
            .entries
            .iter()
            .zip(&right.entries)
            .all(|(one, other)| one.0 == other.0);
    if !same {
        // shortcut: rows of different labels overlap when one is open
        return left.tail.is_some() || right.tail.is_some();
    }
    left.entries
        .iter()
        .zip(&right.entries)
        .all(|(one, other)| unify_heads(&one.1, &other.1, subst))
        && match (&left.tail, &right.tail) {
            (None, None) => true,
            (Some(one), Some(other)) => unify_heads(one, other, subst),
            _ => false,
        }
}

fn walk(t: &Type, subst: &Subst) -> Type {
    match t {
        Type::Var(v) => match subst.iter().find(|(n, _)| n == v) {
            Some((_, bound)) => walk(bound, subst),
            None => t.clone(),
        },
        _ => t.clone(),
    }
}

/// `t` with every bound variable replaced, through chains of bindings.
pub fn resolve(t: &Type, subst: &Subst) -> Type {
    match walk(t, subst) {
        Type::Var(v) => Type::Var(v),
        other => other.map_children(&mut |c| resolve(c, subst)),
    }
}
