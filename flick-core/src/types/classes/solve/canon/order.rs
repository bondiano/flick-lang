//! Deterministic structural total order on [`Type`], [`Kind`], and
//! [`Ownership`] for canonical quantified-premise sorting.

use std::cmp::Ordering;

use crate::types::kinds::Kind;
use crate::types::ty::{Binder, Effects, Fun, Index, Ownership, Row, Type};

pub(super) fn cmp_ownership(a: Ownership, b: Ownership) -> Ordering {
    let rank = |o: Ownership| match o {
        Ownership::Unrestricted => 0u8,
        Ownership::Affine => 1,
        Ownership::Linear => 2,
    };
    rank(a).cmp(&rank(b))
}

pub(super) fn cmp_kind(a: &Kind, b: &Kind) -> Ordering {
    let rank = |k: &Kind| match k {
        Kind::Type => 0u8,
        Kind::Module => 1,
        Kind::ServiceRow => 2,
        Kind::ErrorRow => 3,
        Kind::CaptureRow => 4,
        Kind::Symbol => 5,
        Kind::Region => 6,
        Kind::Constraint => 7,
        Kind::Service => 8,
        Kind::Row(_) => 9,
        Kind::Named { .. } => 10,
        Kind::Arrow(_, _) => 11,
        Kind::Fun(_, _) => 12,
        Kind::Nat => 13,
        Kind::Int => 14,
        Kind::Char => 15,
        Kind::List(_) => 16,
        Kind::Tuple(_) => 17,
        Kind::App(_, _) => 18,
        Kind::Var(_) => 19,
        Kind::Meta(_) => 20,
    };
    rank(a).cmp(&rank(b)).then_with(|| match (a, b) {
        (Kind::Row(x), Kind::Row(y)) | (Kind::List(x), Kind::List(y)) => cmp_kind(x, y),
        (
            Kind::Named {
                module: ma,
                name: na,
            },
            Kind::Named {
                module: mb,
                name: nb,
            },
        ) => ma.cmp(mb).then_with(|| na.cmp(nb)),
        (Kind::Arrow(a1, a2), Kind::Arrow(b1, b2))
        | (Kind::Fun(a1, a2), Kind::Fun(b1, b2))
        | (Kind::App(a1, a2), Kind::App(b1, b2)) => cmp_kind(a1, b1).then_with(|| cmp_kind(a2, b2)),
        (Kind::Tuple(xs), Kind::Tuple(ys)) => cmp_slice(xs, ys, cmp_kind),
        (Kind::Var(x), Kind::Var(y)) => x.cmp(y),
        (Kind::Meta(x), Kind::Meta(y)) => x.root().cmp(&y.root()),
        _ => Ordering::Equal,
    })
}

fn cmp_slice<T>(a: &[T], b: &[T], cmp: impl Fn(&T, &T) -> Ordering) -> Ordering {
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

fn cmp_row(a: &Row, b: &Row) -> Ordering {
    cmp_slice(&a.entries, &b.entries, |(ea, ta), (eb, tb)| {
        ea.cmp(eb).then_with(|| cmp_type(ta, tb))
    })
    .then_with(|| match (&a.tail, &b.tail) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(x), Some(y)) => cmp_type(x, y),
    })
}

fn cmp_effects(a: &Effects, b: &Effects) -> Ordering {
    cmp_type(&a.services, &b.services)
        .then_with(|| cmp_type(&a.errors, &b.errors))
        .then_with(|| a.sync.cmp(&b.sync))
}

fn cmp_index(a: &Index, b: &Index) -> Ordering {
    let rank = |i: &Index| match i {
        Index::Int(_) => 0u8,
        Index::Char(_) => 1,
        Index::List(_) => 2,
        Index::Cons(_, _) => 3,
        Index::Succ(_) => 4,
        Index::Apply { .. } => 5,
    };
    rank(a).cmp(&rank(b)).then_with(|| match (a, b) {
        (Index::Int(x), Index::Int(y)) => x.cmp(y),
        (Index::Char(x), Index::Char(y)) => x.cmp(y),
        (Index::List(xs), Index::List(ys)) => cmp_slice(xs, ys, cmp_type),
        (Index::Cons(a1, a2), Index::Cons(b1, b2)) => {
            cmp_type(a1, b1).then_with(|| cmp_type(a2, b2))
        }
        (Index::Succ(x), Index::Succ(y)) => cmp_type(x, y),
        (Index::Apply { fun: fa, args: aa }, Index::Apply { fun: fb, args: ab }) => {
            cmp_fun(fa, fb).then_with(|| cmp_slice(aa, ab, cmp_type))
        }
        _ => Ordering::Equal,
    })
}

fn cmp_fun(a: &Fun, b: &Fun) -> Ordering {
    let rank = |f: &Fun| match f {
        Fun::Let { .. } => 0u8,
        Fun::Closure { .. } => 1,
        Fun::Thunk { .. } => 2,
        Fun::Builtin(_) => 3,
    };
    rank(a).cmp(&rank(b)).then_with(|| match (a, b) {
        (
            Fun::Let {
                module: ma,
                name: na,
            },
            Fun::Let {
                module: mb,
                name: nb,
            },
        ) => ma.cmp(mb).then_with(|| na.cmp(nb)),
        (Fun::Closure { lam: la, env: ea }, Fun::Closure { lam: lb, env: eb }) => format!("{la:?}")
            .cmp(&format!("{lb:?}"))
            .then_with(|| cmp_slice(ea, eb, cmp_type)),
        (Fun::Thunk { term: ta, env: ea }, Fun::Thunk { term: tb, env: eb }) => format!("{ta:?}")
            .cmp(&format!("{tb:?}"))
            .then_with(|| cmp_slice(ea, eb, cmp_type)),
        (Fun::Builtin(x), Fun::Builtin(y)) => format!("{x:?}").cmp(&format!("{y:?}")),
        _ => Ordering::Equal,
    })
}

fn cmp_binder(a: &Binder, b: &Binder) -> Ordering {
    a.name
        .cmp(&b.name)
        .then_with(|| cmp_kind(&a.kind, &b.kind))
        .then_with(|| cmp_ownership(a.ownership, b.ownership))
}

fn type_rank(t: &Type) -> u8 {
    match t {
        Type::Con { .. } => 0,
        Type::Var(_) => 1,
        Type::Symbol(_) => 2,
        Type::Index(_) => 3,
        Type::App { .. } => 4,
        Type::Fun { .. } => 5,
        Type::Tuple(_) => 6,
        Type::Record(_) => 7,
        Type::Row(_) => 8,
        Type::Union(_, _) => 9,
        Type::Without { .. } => 10,
        Type::Captured { .. } => 11,
        Type::Bounded { .. } => 12,
        Type::Erased(_) => 13,
        Type::Forall { .. } => 14,
        Type::Exists { .. } => 15,
        Type::Meta(_) => 16,
        Type::Skolem(_) => 17,
        Type::Error => 18,
    }
}

fn cmp_effects_opt(a: Option<&Effects>, b: Option<&Effects>) -> Ordering {
    match (a, b) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(x), Some(y)) => cmp_effects(x, y),
    }
}

fn cmp_quantified_or_captured(a: &Type, b: &Type) -> Ordering {
    match (a, b) {
        (
            Type::Captured {
                ty: ta,
                captures: ca,
                value: va,
                ..
            },
            Type::Captured {
                ty: tb,
                captures: cb,
                value: vb,
                ..
            },
        ) => cmp_type(ta, tb)
            .then_with(|| cmp_type(ca, cb))
            .then_with(|| va.cmp(vb)),
        (
            Type::Bounded {
                ty: ta,
                captures: ca,
            },
            Type::Bounded {
                ty: tb,
                captures: cb,
            },
        ) => cmp_type(ta, tb).then_with(|| cmp_type(ca, cb)),
        (
            Type::Forall {
                vars: va,
                constraints: ca,
                body: ba,
            },
            Type::Forall {
                vars: vb,
                constraints: cb,
                body: bb,
            },
        ) => cmp_slice(va, vb, cmp_binder)
            .then_with(|| cmp_slice(ca, cb, cmp_type))
            .then_with(|| cmp_type(ba, bb)),
        (
            Type::Exists {
                binder: na,
                contract: ca,
                body: ba,
                ..
            },
            Type::Exists {
                binder: nb,
                contract: cb,
                body: bb,
                ..
            },
        ) => na
            .cmp(nb)
            .then_with(|| cmp_type(ca, cb))
            .then_with(|| cmp_type(ba, bb)),
        _ => Ordering::Equal,
    }
}

pub(super) fn cmp_type(a: &Type, b: &Type) -> Ordering {
    type_rank(a).cmp(&type_rank(b)).then_with(|| match (a, b) {
        (
            Type::Con {
                module: ma,
                name: na,
            },
            Type::Con {
                module: mb,
                name: nb,
            },
        ) => ma.cmp(mb).then_with(|| na.cmp(nb)),
        (Type::Var(x), Type::Var(y)) | (Type::Symbol(x), Type::Symbol(y)) => x.cmp(y),
        (Type::Index(x), Type::Index(y)) => cmp_index(x, y),
        (Type::App { head: ha, arg: aa }, Type::App { head: hb, arg: ab }) => {
            cmp_type(ha, hb).then_with(|| cmp_type(aa, ab))
        }
        (
            Type::Fun {
                param: pa,
                effects: ea,
                result: ra,
                ..
            },
            Type::Fun {
                param: pb,
                effects: eb,
                result: rb,
                ..
            },
        ) => cmp_type(pa, pb)
            .then_with(|| cmp_effects_opt(ea.as_deref(), eb.as_deref()))
            .then_with(|| cmp_type(ra, rb)),
        (Type::Tuple(xs), Type::Tuple(ys)) => cmp_slice(xs, ys, cmp_type),
        (Type::Record(x), Type::Record(y)) | (Type::Row(x), Type::Row(y)) => cmp_row(x, y),
        (Type::Union(a1, a2), Type::Union(b1, b2)) => {
            cmp_type(a1, b1).then_with(|| cmp_type(a2, b2))
        }
        (Type::Without { row: ra, gone: ga }, Type::Without { row: rb, gone: gb }) => {
            cmp_type(ra, rb).then_with(|| ga.cmp(gb))
        }
        (Type::Erased(x), Type::Erased(y)) => cmp_type(x, y),
        (Type::Captured { .. }, Type::Captured { .. })
        | (Type::Bounded { .. }, Type::Bounded { .. })
        | (Type::Forall { .. }, Type::Forall { .. })
        | (Type::Exists { .. }, Type::Exists { .. }) => cmp_quantified_or_captured(a, b),
        (Type::Meta(x), Type::Meta(y)) => x.root().cmp(&y.root()),
        (Type::Skolem(x), Type::Skolem(y)) => x.cmp(y),
        _ => Ordering::Equal,
    })
}
