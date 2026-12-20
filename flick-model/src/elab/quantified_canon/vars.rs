//! Variable collection, two-pass bound-variable discovery, and nested
//! `Type::Forall` alpha-normalization helpers for `flick-model`.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::super::{Constraint, SubstVal, TypeSubst, subst_type};
use crate::decls::Decls;
use crate::syntax::Name;
use crate::types::{Caps, Fields, Kind, Row, Scheme, Stage, Type, Var};

pub(super) fn alloc_canon(prefix: &str, counter: &mut usize, free: &HashSet<Name>) -> Name {
    loop {
        let cand: Name = format!("{prefix}{}", *counter).into();
        *counter += 1;
        if !free.contains(&cand) {
            return cand;
        }
    }
}

pub(super) fn build_renaming_subst(
    rename: &HashMap<Name, Name>,
    kind_of: &HashMap<Name, Kind>,
) -> TypeSubst {
    let mut sigma = TypeSubst::new();
    for (orig, canon) in rename {
        let k = kind_of.get(orig).cloned().unwrap_or(Kind::Type);
        let val = match k {
            Kind::Services | Kind::Errors => SubstVal::Row(Row::var(Var::Named(canon.clone()))),
            Kind::Captures => SubstVal::Caps(Caps::var(Var::Named(canon.clone()))),
            _ => SubstVal::Type(Type::Var(Var::Named(canon.clone()))),
        };
        sigma.insert(orig.clone(), val);
    }
    sigma
}

/// Collects every named type, row, field-tail, or capture variable appearing
/// free in `t`.
pub(in crate::elab) fn collect_free_vars(t: &Type, bound: &HashSet<Name>, out: &mut HashSet<Name>) {
    match t {
        Type::Var(Var::Named(n)) => {
            if !bound.contains(n) {
                out.insert(n.clone());
            }
        }
        Type::App(h, a) => {
            collect_free_vars(h, bound, out);
            collect_free_vars(a, bound, out);
        }
        Type::Fun(p, stage, r) => {
            collect_free_vars(p, bound, out);
            if let Stage::Runtime(s, e) = stage {
                collect_row_vars(s, bound, out);
                collect_row_vars(e, bound, out);
            }
            collect_free_vars(r, bound, out);
        }
        Type::Eff(s, e, x) => {
            collect_row_vars(s, bound, out);
            collect_row_vars(e, bound, out);
            collect_free_vars(x, bound, out);
        }
        Type::EffOf(s, e) => {
            collect_row_vars(s, bound, out);
            collect_row_vars(e, bound, out);
        }
        Type::Layer(i, e, o) => {
            collect_row_vars(i, bound, out);
            collect_row_vars(e, bound, out);
            collect_row_vars(o, bound, out);
        }
        Type::Errors(r) | Type::Tag(r) | Type::Env(r) => {
            collect_row_vars(r, bound, out);
        }
        Type::Impl(ri, r) => {
            collect_row_vars(ri, bound, out);
            collect_row_vars(r, bound, out);
        }
        Type::Caps(c) => collect_caps_vars(c, bound, out),
        Type::Ref(x) | Type::Exists(_, _, x) | Type::OpenedExists(_, _, x) => {
            collect_free_vars(x, bound, out);
        }
        Type::Captured(x, c) | Type::Bounded(x, c) => {
            collect_free_vars(x, bound, out);
            collect_caps_vars(c, bound, out);
        }
        Type::Record(f) => {
            if let Some(Var::Named(n)) = &f.tail
                && !bound.contains(n)
            {
                out.insert(n.clone());
            }
            for ty in f.fields.values() {
                collect_free_vars(ty, bound, out);
            }
        }
        Type::Tuple(ts) | Type::Dict(_, ts) => {
            for ty in ts.iter() {
                collect_free_vars(ty, bound, out);
            }
        }
        Type::Stuck(f, ts) => {
            for ty in f.env().iter().chain(ts.iter()) {
                collect_free_vars(ty, bound, out);
            }
        }
        Type::Forall(s) => {
            let mut inner = bound.clone();
            for (v, _) in &s.vars {
                inner.insert(v.clone());
            }
            collect_free_vars(&s.body, &inner, out);
            for (c, ty) in &s.outlives {
                collect_caps_vars(c, &inner, out);
                collect_free_vars(ty, &inner, out);
            }
            for ov in &s.overlays {
                for ty in ov {
                    collect_free_vars(ty, &inner, out);
                }
            }
        }
        Type::Var(Var::Meta(_)) | Type::Con(_) | Type::Module(_) | Type::OpenedModule(..) => {}
    }
}

fn collect_row_vars(r: &Row, bound: &HashSet<Name>, out: &mut HashSet<Name>) {
    for v in &r.vars {
        if let Var::Named(n) = v
            && !bound.contains(n)
        {
            out.insert(n.clone());
        }
    }
    for (v, _) in &r.less {
        if let Var::Named(n) = v
            && !bound.contains(n)
        {
            out.insert(n.clone());
        }
    }
    for ts in r.elems.values() {
        for t in ts.iter() {
            collect_free_vars(t, bound, out);
        }
    }
}

fn collect_caps_vars(c: &Caps, bound: &HashSet<Name>, out: &mut HashSet<Name>) {
    for v in c.atoms.iter().chain(c.vars.iter()) {
        if let Var::Named(n) = v
            && !bound.contains(n)
        {
            out.insert(n.clone());
        }
    }
}

pub(super) fn normalize_constraint_foralls(
    decls: &Decls,
    c: &Constraint,
    free: &HashSet<Name>,
    prefix: &str,
    next_q: &mut usize,
) -> Constraint {
    Constraint::new(
        c.class.clone(),
        c.args
            .iter()
            .map(|a| normalize_type_foralls(decls, a, free, prefix, next_q))
            .collect(),
    )
}

fn normalize_type_foralls(
    decls: &Decls,
    t: &Type,
    free: &HashSet<Name>,
    prefix: &str,
    next_q: &mut usize,
) -> Type {
    match t {
        Type::App(h, a) => Type::app(
            normalize_type_foralls(decls, h, free, prefix, next_q),
            normalize_type_foralls(decls, a, free, prefix, next_q),
        ),
        Type::Fun(p, stage, r) => Type::fun(
            normalize_type_foralls(decls, p, free, prefix, next_q),
            stage.clone(),
            normalize_type_foralls(decls, r, free, prefix, next_q),
        ),
        Type::Eff(s, e, x) => Type::Eff(
            s.clone(),
            e.clone(),
            Rc::new(normalize_type_foralls(decls, x, free, prefix, next_q)),
        ),
        Type::Ref(x) => Type::Ref(Rc::new(normalize_type_foralls(
            decls, x, free, prefix, next_q,
        ))),
        Type::Tuple(ts) => Type::Tuple(
            ts.iter()
                .map(|x| normalize_type_foralls(decls, x, free, prefix, next_q))
                .collect(),
        ),
        Type::Dict(cls, ts) => Type::Dict(
            cls.clone(),
            ts.iter()
                .map(|x| normalize_type_foralls(decls, x, free, prefix, next_q))
                .collect(),
        ),
        Type::Record(f) => Type::Record(Fields {
            fields: f
                .fields
                .iter()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        normalize_type_foralls(decls, v, free, prefix, next_q),
                    )
                })
                .collect(),
            tail: f.tail.clone(),
            excluded: f.excluded.clone(),
        }),
        Type::Captured(x, c) => Type::Captured(
            Rc::new(normalize_type_foralls(decls, x, free, prefix, next_q)),
            c.clone(),
        ),
        Type::Bounded(x, c) => Type::Bounded(
            Rc::new(normalize_type_foralls(decls, x, free, prefix, next_q)),
            c.clone(),
        ),
        Type::Exists(b, p, x) => Type::Exists(
            b.clone(),
            p.clone(),
            Rc::new(normalize_type_foralls(decls, x, free, prefix, next_q)),
        ),
        Type::OpenedExists(p, id, x) => Type::OpenedExists(
            p.clone(),
            *id,
            Rc::new(normalize_type_foralls(decls, x, free, prefix, next_q)),
        ),
        Type::Forall(s) => normalize_forall_scheme(decls, s, free, prefix, next_q),
        _ => t.clone(),
    }
}

fn normalize_forall_scheme(
    decls: &Decls,
    s: &Scheme,
    free: &HashSet<Name>,
    prefix: &str,
    next_q: &mut usize,
) -> Type {
    let mut sigma = TypeSubst::new();
    let mut next_vars = Vec::with_capacity(s.vars.len());
    for (v, k) in &s.vars {
        let fresh = alloc_canon(prefix, next_q, free);
        let val = match k {
            Kind::Services | Kind::Errors => SubstVal::Row(Row::var(Var::Named(fresh.clone()))),
            Kind::Captures => SubstVal::Caps(Caps::var(Var::Named(fresh.clone()))),
            _ => SubstVal::Type(Type::Var(Var::Named(fresh.clone()))),
        };
        sigma.insert(v.clone(), val);
        next_vars.push((fresh, k.clone()));
    }
    let renamed_body = subst_type(decls, &s.body, &sigma);
    let norm_body = normalize_type_foralls(decls, &renamed_body, free, prefix, next_q);
    let outlives = s
        .outlives
        .iter()
        .map(|(c, ty)| {
            let c_ty = subst_type(decls, &Type::Caps(c.clone()), &sigma);
            let next_c = match c_ty {
                Type::Caps(next) => next,
                _ => c.clone(),
            };
            let next_ty =
                normalize_type_foralls(decls, &subst_type(decls, ty, &sigma), free, prefix, next_q);
            (next_c, next_ty)
        })
        .collect();
    let mut overlays = Vec::with_capacity(s.overlays.len());
    for [a, b, out] in &s.overlays {
        overlays.push([
            normalize_type_foralls(decls, &subst_type(decls, a, &sigma), free, prefix, next_q),
            normalize_type_foralls(decls, &subst_type(decls, b, &sigma), free, prefix, next_q),
            normalize_type_foralls(decls, &subst_type(decls, out, &sigma), free, prefix, next_q),
        ]);
    }
    Type::Forall(Rc::new(Scheme {
        vars: next_vars,
        body: norm_body,
        outlives,
        overlays,
    }))
}

/// Two-pass discovery of bound variables occurring in `c`:
/// 1. Rigid/structural positions first (skipping `Row.vars`/`Row.less` and
///    `Caps.atoms`/`Caps.vars` `BTreeSet`s because they sort by surface spelling).
/// 2. Set-valued row/capture positions second.
pub(super) fn discover_constraint_vars(
    c: &Constraint,
    bound: &HashSet<Name>,
    order: &mut Vec<Name>,
) {
    for a in &c.args {
        discover_rigid(a, bound, order);
    }
    for a in &c.args {
        discover_sets(a, bound, order);
    }
}

fn push_bound(n: &Name, bound: &HashSet<Name>, order: &mut Vec<Name>) {
    if bound.contains(n) && !order.contains(n) {
        order.push(n.clone());
    }
}

fn discover_rigid(t: &Type, bound: &HashSet<Name>, order: &mut Vec<Name>) {
    match t {
        Type::Var(Var::Named(n)) => push_bound(n, bound, order),
        Type::App(h, a) => {
            discover_rigid(h, bound, order);
            discover_rigid(a, bound, order);
        }
        Type::Fun(p, stage, r) => {
            discover_rigid(p, bound, order);
            if let Stage::Runtime(s, e) = stage {
                discover_row_elems(s, bound, order);
                discover_row_elems(e, bound, order);
            }
            discover_rigid(r, bound, order);
        }
        Type::Eff(s, e, x) => {
            discover_row_elems(s, bound, order);
            discover_row_elems(e, bound, order);
            discover_rigid(x, bound, order);
        }
        Type::EffOf(s, e) => {
            discover_row_elems(s, bound, order);
            discover_row_elems(e, bound, order);
        }
        Type::Layer(i, e, o) => {
            discover_row_elems(i, bound, order);
            discover_row_elems(e, bound, order);
            discover_row_elems(o, bound, order);
        }
        Type::Errors(r) | Type::Tag(r) | Type::Env(r) => {
            discover_row_elems(r, bound, order);
        }
        Type::Impl(ri, r) => {
            discover_row_elems(ri, bound, order);
            discover_row_elems(r, bound, order);
        }
        Type::Ref(x)
        | Type::Captured(x, _)
        | Type::Bounded(x, _)
        | Type::Exists(_, _, x)
        | Type::OpenedExists(_, _, x) => discover_rigid(x, bound, order),
        Type::Record(f) => {
            for ty in f.fields.values() {
                discover_rigid(ty, bound, order);
            }
            if let Some(Var::Named(n)) = &f.tail {
                push_bound(n, bound, order);
            }
        }
        Type::Tuple(ts) | Type::Dict(_, ts) => {
            for ty in ts.iter() {
                discover_rigid(ty, bound, order);
            }
        }
        Type::Stuck(f, ts) => {
            for ty in f.env().iter().chain(ts.iter()) {
                discover_rigid(ty, bound, order);
            }
        }
        Type::Forall(s) => {
            let mut inner = bound.clone();
            for (v, _) in &s.vars {
                inner.remove(v);
            }
            discover_rigid(&s.body, &inner, order);
        }
        _ => {}
    }
}

fn discover_row_elems(r: &Row, bound: &HashSet<Name>, order: &mut Vec<Name>) {
    for ts in r.elems.values() {
        for t in ts.iter() {
            discover_rigid(t, bound, order);
        }
    }
}

fn discover_sets(t: &Type, bound: &HashSet<Name>, order: &mut Vec<Name>) {
    match t {
        Type::App(h, a) => {
            discover_sets(h, bound, order);
            discover_sets(a, bound, order);
        }
        Type::Fun(p, stage, r) => {
            discover_sets(p, bound, order);
            if let Stage::Runtime(s, e) = stage {
                discover_row_sets(s, bound, order);
                discover_row_sets(e, bound, order);
            }
            discover_sets(r, bound, order);
        }
        Type::Eff(s, e, x) => {
            discover_row_sets(s, bound, order);
            discover_row_sets(e, bound, order);
            discover_sets(x, bound, order);
        }
        Type::EffOf(s, e) => {
            discover_row_sets(s, bound, order);
            discover_row_sets(e, bound, order);
        }
        Type::Layer(i, e, o) => {
            discover_row_sets(i, bound, order);
            discover_row_sets(e, bound, order);
            discover_row_sets(o, bound, order);
        }
        Type::Errors(r) | Type::Tag(r) | Type::Env(r) => {
            discover_row_sets(r, bound, order);
        }
        Type::Impl(ri, r) => {
            discover_row_sets(ri, bound, order);
            discover_row_sets(r, bound, order);
        }
        Type::Caps(c) => discover_caps_sets(c, bound, order),
        Type::Captured(x, c) | Type::Bounded(x, c) => {
            discover_sets(x, bound, order);
            discover_caps_sets(c, bound, order);
        }
        Type::Ref(x) | Type::Exists(_, _, x) | Type::OpenedExists(_, _, x) => {
            discover_sets(x, bound, order);
        }
        Type::Record(f) => {
            for ty in f.fields.values() {
                discover_sets(ty, bound, order);
            }
        }
        Type::Tuple(ts) | Type::Dict(_, ts) => {
            for ty in ts.iter() {
                discover_sets(ty, bound, order);
            }
        }
        Type::Stuck(f, ts) => {
            for ty in f.env().iter().chain(ts.iter()) {
                discover_sets(ty, bound, order);
            }
        }
        Type::Forall(s) => {
            let mut inner = bound.clone();
            for (v, _) in &s.vars {
                inner.remove(v);
            }
            discover_sets(&s.body, &inner, order);
        }
        _ => {}
    }
}

fn discover_row_sets(r: &Row, bound: &HashSet<Name>, order: &mut Vec<Name>) {
    for ts in r.elems.values() {
        for t in ts.iter() {
            discover_sets(t, bound, order);
        }
    }
    for v in &r.vars {
        if let Var::Named(n) = v {
            push_bound(n, bound, order);
        }
    }
    for (v, _) in &r.less {
        if let Var::Named(n) = v {
            push_bound(n, bound, order);
        }
    }
}

fn discover_caps_sets(c: &Caps, bound: &HashSet<Name>, order: &mut Vec<Name>) {
    for v in c.atoms.iter().chain(c.vars.iter()) {
        if let Var::Named(n) = v {
            push_bound(n, bound, order);
        }
    }
}
