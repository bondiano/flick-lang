//! Pure type and context predicates for `generate::term`.

use super::term::Cx;
use crate::syntax::Name;
use crate::types::{Scheme, Type};

pub(super) fn extend(cx: &Cx, x: &Name, s: Scheme) -> Vec<(Name, Scheme)> {
    let mut out = cx.to_vec();
    out.push((x.clone(), s));
    out
}

/// Whether `t` has no arrow and no computation in it.
pub(super) fn plain(t: &Type) -> bool {
    match t {
        Type::Fun(..) | Type::Eff(..) | Type::Ref(_) => false,
        Type::App(f, x) => plain(f) && plain(x),
        Type::Tuple(ts) => ts.iter().all(plain),
        Type::Record(f) => f.fields.values().all(plain),
        _ => true,
    }
}

/// The cells of `Γ` with the type they hold.
pub(super) fn cells(cx: &Cx) -> impl Iterator<Item = (Name, &Type)> {
    // a cell of a capability is used by `regions.rs` only
    cx.iter().filter_map(|(x, s)| match &s.body {
        Type::Ref(c) if s.vars.is_empty() && plain_data(c) => Some((x.clone(), &**c)),
        _ => None,
    })
}

/// Whether `t` is data without variables: what `data` makes.
fn plain_data(t: &Type) -> bool {
    match t {
        Type::Var(_) => false,
        Type::App(f, x) => plain_data(f) && plain_data(x),
        Type::Tuple(ts) => ts.iter().all(plain_data),
        Type::Record(f) => f.fields.values().all(plain_data),
        _ => true,
    }
}
