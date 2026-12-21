//! Type lattice (`join_ty` / `meet_ty`) used when a head variable collects
//! multiple variance-directed bounds during B1 head matching.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::sub::split_caps;
use super::{data_sign, ty_le};
use crate::decls::Decls;
use crate::types::{Caps, Fields, Row, Stage, Type};
use crate::variance::{Sign, spine};

/// Least upper bound of two types (used when a head variable collects multiple
/// lower bounds under contravariant matching).
pub(super) fn join_ty(decls: &Decls, a: &Type, b: &Type) -> Option<Type> {
    if ty_le(decls, a, b) {
        return Some(b.clone());
    }
    if ty_le(decls, b, a) {
        return Some(a.clone());
    }
    let (ba, ca) = split_caps(a);
    let (bb, cb) = split_caps(b);
    let caps = ca.union(&cb);
    let inner = match (ba, bb) {
        (Type::Fun(p1, s1, r1), Type::Fun(p2, s2, r2)) => Type::fun(
            meet_ty(decls, p1, p2)?,
            s1.join(s2)?,
            join_ty(decls, r1, r2)?,
        ),
        (Type::Eff(r1, e1, t1), Type::Eff(r2, e2, t2)) => {
            Type::Eff(r1.sum(r2)?, e1.sum(e2)?, Rc::new(join_ty(decls, t1, t2)?))
        }
        (Type::Tuple(xs), Type::Tuple(ys)) if xs.len() == ys.len() => {
            let joined: Option<Vec<Type>> = xs
                .iter()
                .zip(ys.iter())
                .map(|(x, y)| join_ty(decls, x, y))
                .collect();
            Type::Tuple(Rc::from(joined?))
        }
        (Type::Record(f), Type::Record(g))
            if f.tail.is_none() && g.tail.is_none() && f.fields.keys().eq(g.fields.keys()) =>
        {
            let mut fields = BTreeMap::new();
            for (k, x) in &f.fields {
                fields.insert(k.clone(), join_ty(decls, x, &g.fields[k])?);
            }
            Type::Record(Fields {
                excluded: BTreeSet::new(),
                fields,
                tail: None,
            })
        }
        (Type::App(..), Type::App(..)) => {
            let (Some((p1, xs)), Some((p2, ys))) = (spine(ba), spine(bb)) else {
                return None;
            };
            if p1 != p2 || xs.len() != ys.len() {
                return None;
            }
            let mut out = Type::Con(p1.clone());
            for (j, (x, y)) in xs.iter().zip(ys.iter()).enumerate() {
                let arg = match data_sign(decls, p1, j) {
                    Sign::Pos => join_ty(decls, x, y)?,
                    Sign::Neg => meet_ty(decls, x, y)?,
                    Sign::Inv | Sign::Bi if x == y => (*x).clone(),
                    _ => return None,
                };
                out = Type::app(out, arg);
            }
            out
        }
        _ => return None,
    };
    Some(if caps.is_empty() {
        inner
    } else {
        Type::Captured(Rc::new(inner), caps)
    })
}

/// Greatest lower bound of two types (used when a head variable collects
/// multiple upper bounds under covariant matching).
pub(super) fn meet_ty(decls: &Decls, a: &Type, b: &Type) -> Option<Type> {
    if ty_le(decls, a, b) {
        return Some(a.clone());
    }
    if ty_le(decls, b, a) {
        return Some(b.clone());
    }
    let (ba, ca) = split_caps(a);
    let (bb, cb) = split_caps(b);
    let caps = Caps {
        atoms: ca.atoms.intersection(&cb.atoms).cloned().collect(),
        vars: ca.vars.intersection(&cb.vars).cloned().collect(),
        owner: ca.owner && cb.owner,
    };
    let inner = match (ba, bb) {
        (Type::Fun(p1, s1, r1), Type::Fun(p2, s2, r2)) => {
            let stage = match (s1, s2) {
                (Stage::Pure, _) | (_, Stage::Pure) => Stage::Pure,
                (Stage::Runtime(r1, e1), Stage::Runtime(r2, e2)) => Stage::Runtime(
                    Row {
                        elems: r1
                            .elems
                            .iter()
                            .filter(|(k, v)| r2.elems.get(*k) == Some(*v))
                            .map(|(k, v)| (k.clone(), v.clone()))
                            .collect(),
                        vars: r1.vars.intersection(&r2.vars).cloned().collect(),
                        less: BTreeSet::new(),
                    },
                    Row {
                        elems: e1
                            .elems
                            .iter()
                            .filter(|(k, v)| e2.elems.get(*k) == Some(*v))
                            .map(|(k, v)| (k.clone(), v.clone()))
                            .collect(),
                        vars: e1.vars.intersection(&e2.vars).cloned().collect(),
                        less: BTreeSet::new(),
                    },
                ),
            };
            Type::fun(join_ty(decls, p1, p2)?, stage, meet_ty(decls, r1, r2)?)
        }
        (Type::Tuple(xs), Type::Tuple(ys)) if xs.len() == ys.len() => {
            let met: Option<Vec<Type>> = xs
                .iter()
                .zip(ys.iter())
                .map(|(x, y)| meet_ty(decls, x, y))
                .collect();
            Type::Tuple(Rc::from(met?))
        }
        (Type::Record(f), Type::Record(g))
            if f.tail.is_none() && g.tail.is_none() && f.fields.keys().eq(g.fields.keys()) =>
        {
            let mut fields = BTreeMap::new();
            for (k, x) in &f.fields {
                fields.insert(k.clone(), meet_ty(decls, x, &g.fields[k])?);
            }
            Type::Record(Fields {
                excluded: BTreeSet::new(),
                fields,
                tail: None,
            })
        }
        (Type::App(..), Type::App(..)) => {
            let (Some((p1, xs)), Some((p2, ys))) = (spine(ba), spine(bb)) else {
                return None;
            };
            if p1 != p2 || xs.len() != ys.len() {
                return None;
            }
            let mut out = Type::Con(p1.clone());
            for (j, (x, y)) in xs.iter().zip(ys.iter()).enumerate() {
                let arg = match data_sign(decls, p1, j) {
                    Sign::Pos => meet_ty(decls, x, y)?,
                    Sign::Neg => join_ty(decls, x, y)?,
                    Sign::Inv | Sign::Bi if x == y => (*x).clone(),
                    _ => return None,
                };
                out = Type::app(out, arg);
            }
            out
        }
        _ => return None,
    };
    Some(if caps.is_empty() {
        inner
    } else {
        Type::Captured(Rc::new(inner), caps)
    })
}
