//! Deterministic structural total order on `flick-model` [`Type`], [`Kind`],
//! and [`Constraint`] for canonical quantified-premise sorting.

use std::cmp::Ordering;

use super::super::Constraint;
use crate::types::{Caps, Fields, Kind, Row, Stage, Type};

pub(super) fn cmp_slice<T>(a: &[T], b: &[T], cmp: impl Fn(&T, &T) -> Ordering) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| {
        a.iter()
            .zip(b)
            .find_map(|(x, y)| {
                let c = cmp(x, y);
                (c != Ordering::Equal).then_some(c)
            })
            .unwrap_or(Ordering::Equal)
    })
}

pub(super) fn cmp_kind(a: &Kind, b: &Kind) -> Ordering {
    let rank = |k: &Kind| match k {
        Kind::Type => 0u8,
        Kind::Services => 1,
        Kind::Errors => 2,
        Kind::Fields => 3,
        Kind::Arrow(_, _) => 4,
        Kind::Region => 5,
        Kind::Captures => 6,
    };
    rank(a).cmp(&rank(b)).then_with(|| match (a, b) {
        (Kind::Arrow(a1, a2), Kind::Arrow(b1, b2)) => {
            cmp_kind(a1, b1).then_with(|| cmp_kind(a2, b2))
        }
        _ => Ordering::Equal,
    })
}

pub(super) fn cmp_constraint(a: &Constraint, b: &Constraint) -> Ordering {
    a.class
        .cmp(&b.class)
        .then_with(|| cmp_slice(&a.args, &b.args, cmp_type))
}

fn cmp_caps(a: &Caps, b: &Caps) -> Ordering {
    a.atoms.cmp(&b.atoms).then_with(|| a.vars.cmp(&b.vars))
}

fn cmp_row(a: &Row, b: &Row) -> Ordering {
    a.elems
        .len()
        .cmp(&b.elems.len())
        .then_with(|| {
            a.elems
                .iter()
                .zip(b.elems.iter())
                .find_map(|((ka, va), (kb, vb))| {
                    let c = ka.cmp(kb).then_with(|| cmp_slice(va, vb, cmp_type));
                    (c != Ordering::Equal).then_some(c)
                })
                .unwrap_or(Ordering::Equal)
        })
        .then_with(|| a.vars.cmp(&b.vars))
        .then_with(|| a.less.cmp(&b.less))
}

fn cmp_stage(a: &Stage, b: &Stage) -> Ordering {
    match (a, b) {
        (Stage::Pure, Stage::Pure) => Ordering::Equal,
        (Stage::Pure, Stage::Runtime(..)) => Ordering::Less,
        (Stage::Runtime(..), Stage::Pure) => Ordering::Greater,
        (Stage::Runtime(sa, ea), Stage::Runtime(sb, eb)) => {
            cmp_row(sa, sb).then_with(|| cmp_row(ea, eb))
        }
    }
}

fn cmp_fields(a: &Fields, b: &Fields) -> Ordering {
    a.fields
        .len()
        .cmp(&b.fields.len())
        .then_with(|| {
            a.fields
                .iter()
                .zip(b.fields.iter())
                .find_map(|((ka, va), (kb, vb))| {
                    let c = ka.cmp(kb).then_with(|| cmp_type(va, vb));
                    (c != Ordering::Equal).then_some(c)
                })
                .unwrap_or(Ordering::Equal)
        })
        .then_with(|| a.tail.cmp(&b.tail))
        .then_with(|| a.excluded.cmp(&b.excluded))
}

fn type_rank(t: &Type) -> u8 {
    match t {
        Type::Var(_) => 0,
        Type::Con(_) => 1,
        Type::App(_, _) => 2,
        Type::Fun(_, _, _) => 3,
        Type::Eff(_, _, _) => 4,
        Type::EffOf(_, _) => 5,
        Type::Ref(_) => 6,
        Type::Layer(_, _, _) => 7,
        Type::Record(_) => 8,
        Type::Tuple(_) => 9,
        Type::Errors(_) => 10,
        Type::Caps(_) => 11,
        Type::Impl(..) => 12,
        Type::Tag(_) => 13,
        Type::Dict(_, _) => 14,
        Type::Stuck(_, _) => 15,
        Type::Module(_) => 16,
        Type::OpenedModule(_, _) => 17,
        Type::Exists(_, _, _) => 18,
        Type::OpenedExists(_, _, _) => 19,
        Type::Env(_) => 20,
        Type::Forall(_) => 21,
        Type::Captured(_, _) => 22,
        Type::Bounded(_, _) => 23,
    }
}

fn cmp_type(a: &Type, b: &Type) -> Ordering {
    type_rank(a).cmp(&type_rank(b)).then_with(|| match (a, b) {
        (Type::Var(x), Type::Var(y)) => x.cmp(y),
        (Type::Con(x), Type::Con(y)) | (Type::Module(x), Type::Module(y)) => x.cmp(y),
        (Type::App(h1, a1), Type::App(h2, a2)) => cmp_type(h1, h2).then_with(|| cmp_type(a1, a2)),
        (Type::Fun(p1, s1, r1), Type::Fun(p2, s2, r2)) => cmp_type(p1, p2)
            .then_with(|| cmp_stage(s1, s2))
            .then_with(|| cmp_type(r1, r2)),
        (Type::Eff(s1, e1, x1), Type::Eff(s2, e2, x2)) => cmp_row(s1, s2)
            .then_with(|| cmp_row(e1, e2))
            .then_with(|| cmp_type(x1, x2)),
        (Type::EffOf(s1, e1), Type::EffOf(s2, e2)) => cmp_row(s1, s2).then_with(|| cmp_row(e1, e2)),
        (Type::Ref(x), Type::Ref(y)) => cmp_type(x, y),
        (Type::Layer(i1, e1, o1), Type::Layer(i2, e2, o2)) => cmp_row(i1, i2)
            .then_with(|| cmp_row(e1, e2))
            .then_with(|| cmp_row(o1, o2)),
        (Type::Record(x), Type::Record(y)) => cmp_fields(x, y),
        (Type::Tuple(xs), Type::Tuple(ys)) => cmp_slice(xs, ys, cmp_type),
        (Type::Impl(ri1, x), Type::Impl(ri2, y)) => cmp_row(ri1, ri2).then_with(|| cmp_row(x, y)),
        (Type::Errors(x), Type::Errors(y))
        | (Type::Tag(x), Type::Tag(y))
        | (Type::Env(x), Type::Env(y)) => cmp_row(x, y),
        (Type::Caps(x), Type::Caps(y)) => cmp_caps(x, y),
        (Type::Dict(c1, a1), Type::Dict(c2, a2)) => {
            c1.cmp(c2).then_with(|| cmp_slice(a1, a2, cmp_type))
        }
        (Type::Stuck(f1, a1), Type::Stuck(f2, a2)) => format!("{f1:?}")
            .cmp(&format!("{f2:?}"))
            .then_with(|| cmp_slice(a1, a2, cmp_type)),
        (Type::OpenedModule(p1, i1), Type::OpenedModule(p2, i2)) => {
            p1.cmp(p2).then_with(|| i1.cmp(i2))
        }
        (Type::Exists(b1, p1, x1), Type::Exists(b2, p2, x2)) => b1
            .cmp(b2)
            .then_with(|| p1.cmp(p2))
            .then_with(|| cmp_type(x1, x2)),
        (Type::OpenedExists(p1, i1, x1), Type::OpenedExists(p2, i2, x2)) => p1
            .cmp(p2)
            .then_with(|| i1.cmp(i2))
            .then_with(|| cmp_type(x1, x2)),
        (Type::Forall(s1), Type::Forall(s2)) => {
            cmp_slice(&s1.vars, &s2.vars, |(n1, k1), (n2, k2)| {
                n1.cmp(n2).then_with(|| cmp_kind(k1, k2))
            })
            .then_with(|| cmp_type(&s1.body, &s2.body))
        }
        (Type::Captured(x1, c1), Type::Captured(x2, c2))
        | (Type::Bounded(x1, c1), Type::Bounded(x2, c2)) => {
            cmp_type(x1, x2).then_with(|| cmp_caps(c1, c2))
        }
        _ => Ordering::Equal,
    })
}
