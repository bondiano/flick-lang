//! Capture-avoiding variable collection, discovery, renaming, and nested
//! `Type::Forall` alpha-normalization helpers for quantified rules.

use std::collections::{HashMap, HashSet};

use super::order::cmp_type;
use crate::types::elem::{Atom, Elem};
use crate::types::ty::{Binder, Effects, Row, Type};

enum ForallMode<'a> {
    /// Capture-avoiding renaming of outer variables, preserving untouched inner
    /// binder names unless they would capture a renamed outer variable.
    Rename,
    /// Alpha-canonicalizing inner `Type::Forall` binders to fresh names
    /// avoiding `free` and outer binders.
    AlphaCanon {
        free: &'a HashSet<String>,
        prefix: &'a str,
        next_q: &'a mut usize,
    },
}

pub(super) fn alloc_canon(prefix: &str, counter: &mut usize, free: &HashSet<String>) -> String {
    loop {
        let cand = format!("{prefix}{}", *counter);
        *counter += 1;
        if !free.contains(&cand) && !free.contains(&format!("{cand}$Dict")) {
            return cand;
        }
    }
}

/// Capture-avoiding variable renaming across `Type`, including `Atom::Var`
/// inside `Row`/`Record` labels and `Without::gone`, re-sorting affected rows.
pub(in crate::types::classes::solve) fn rename_quant_type(
    ty: &Type,
    map: &HashMap<String, String>,
) -> Type {
    if map.is_empty() {
        return ty.clone();
    }
    transform_type(ty, map, &mut ForallMode::Rename)
}

/// Normalizes `ty` using outer `map` and alpha-normalizes any nested
/// `Type::Forall` binders to fresh names avoiding `free` and outer binders.
pub(super) fn normalize_type_body(
    ty: &Type,
    map: &HashMap<String, String>,
    free: &HashSet<String>,
    prefix: &str,
    next_q: &mut usize,
) -> Type {
    transform_type(
        ty,
        map,
        &mut ForallMode::AlphaCanon {
            free,
            prefix,
            next_q,
        },
    )
}

fn transform_type(ty: &Type, map: &HashMap<String, String>, mode: &mut ForallMode<'_>) -> Type {
    match ty {
        Type::Var(name) => {
            if let Some(target) = map.get(name) {
                return Type::Var(target.clone());
            }
            if let Some(base) = name.strip_suffix("$Dict")
                && let Some(target) = map.get(base)
            {
                return Type::Var(format!("{target}$Dict"));
            }
            ty.clone()
        }
        Type::App { head, arg } => Type::app(
            transform_type(head, map, mode),
            transform_type(arg, map, mode),
        ),
        Type::Fun {
            param_name,
            param,
            effects,
            stage,
            result,
        } => Type::Fun {
            param_name: param_name.clone(),
            param: Box::new(transform_type(param, map, mode)),
            effects: effects.as_ref().map(|e| {
                Box::new(Effects {
                    services: transform_type(&e.services, map, mode),
                    errors: transform_type(&e.errors, map, mode),
                    sync: e.sync,
                    direct: e.direct,
                    provides: e.provides.as_ref().map(|p| transform_type(p, map, mode)),
                    widened_from_pure: e.widened_from_pure,
                    written: e.written.clone(),
                })
            }),
            stage: *stage,
            result: Box::new(transform_type(result, map, mode)),
        },
        Type::Tuple(items) => {
            Type::Tuple(items.iter().map(|t| transform_type(t, map, mode)).collect())
        }
        Type::Record(row) => Type::Record(transform_row(row, map, mode)),
        Type::Row(row) => Type::Row(transform_row(row, map, mode)),
        Type::Union(a, b) => Type::Union(
            Box::new(transform_type(a, map, mode)),
            Box::new(transform_type(b, map, mode)),
        ),
        Type::Without { row, gone } => {
            let mut next_gone: Vec<Elem> = gone.iter().map(|e| rename_elem(e, map)).collect();
            next_gone.sort();
            next_gone.dedup();
            Type::Without {
                row: Box::new(transform_type(row, map, mode)),
                gone: next_gone,
            }
        }
        Type::Captured {
            ty,
            captures,
            value,
            elided,
        } => Type::Captured {
            ty: Box::new(transform_type(ty, map, mode)),
            captures: Box::new(transform_type(captures, map, mode)),
            value: *value,
            elided: *elided,
        },
        Type::Bounded { ty, captures } => Type::Bounded {
            ty: Box::new(transform_type(ty, map, mode)),
            captures: Box::new(transform_type(captures, map, mode)),
        },
        Type::Erased(inner) => Type::Erased(Box::new(transform_type(inner, map, mode))),
        Type::Forall {
            vars,
            constraints,
            body,
        } => transform_forall(vars, constraints, body, map, mode),
        Type::Exists {
            scope,
            binder,
            contract,
            body,
        } => Type::Exists {
            scope: *scope,
            binder: binder.clone(),
            contract: Box::new(transform_type(contract, map, mode)),
            body: Box::new(transform_type(body, map, mode)),
        },
        Type::Index(idx) => Type::Index(Box::new(
            idx.map_types(&mut |t| transform_type(t, map, mode)),
        )),
        Type::Con { .. } | Type::Symbol(_) | Type::Meta(_) | Type::Skolem(_) | Type::Error => {
            ty.clone()
        }
    }
}

fn transform_forall(
    vars: &[Binder],
    constraints: &[Type],
    body: &Type,
    map: &HashMap<String, String>,
    mode: &mut ForallMode<'_>,
) -> Type {
    match mode {
        ForallMode::Rename => rename_inner_forall(vars, constraints, body, map),
        ForallMode::AlphaCanon {
            free,
            prefix,
            next_q,
        } => {
            let mut inner_map = map.clone();
            let mut inner_vars = Vec::with_capacity(vars.len());
            for b in vars {
                let fresh = alloc_canon(prefix, next_q, free);
                inner_map.insert(b.name.clone(), fresh.clone());
                inner_vars.push(Binder::with_ownership(fresh, b.kind.clone(), b.ownership));
            }
            let mut inner_mode = ForallMode::AlphaCanon {
                free,
                prefix,
                next_q,
            };
            Type::Forall {
                vars: inner_vars,
                constraints: constraints
                    .iter()
                    .map(|c| transform_type(c, &inner_map, &mut inner_mode))
                    .collect(),
                body: Box::new(transform_type(body, &inner_map, &mut inner_mode)),
            }
        }
    }
}

fn transform_row(row: &Row, map: &HashMap<String, String>, mode: &mut ForallMode<'_>) -> Row {
    let mut entries: Vec<(Elem, Type)> = row
        .entries
        .iter()
        .map(|(e, t)| (rename_elem(e, map), transform_type(t, map, mode)))
        .collect();
    Row::sort_entries(&mut entries);
    Row {
        entries,
        tail: row
            .tail
            .as_ref()
            .map(|t| Box::new(transform_type(t, map, mode))),
        optional: None,
        written: row.written.clone(),
    }
}

fn rename_inner_forall(
    vars: &[Binder],
    constraints: &[Type],
    body: &Type,
    map: &HashMap<String, String>,
) -> Type {
    let mut inner_map: HashMap<String, String> = map
        .iter()
        .filter(|(k, _)| !vars.iter().any(|v| &v.name == *k))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let mut free_in_body = HashSet::new();
    let bound_inner: HashSet<&str> = vars.iter().map(|b| b.name.as_str()).collect();
    for part in constraints.iter().chain([body]) {
        collect_free_vars(part, &bound_inner, &mut free_in_body);
    }
    let mut avoid = HashSet::new();
    for b in vars {
        avoid.insert(b.name.clone());
    }
    for (k, v) in &inner_map {
        avoid.insert(k.clone());
        avoid.insert(v.clone());
    }
    for part in constraints.iter().chain([body]) {
        collect_all_var_names(part, &mut avoid);
    }
    let mut next_vars = vars.to_vec();
    for binder in &mut next_vars {
        let captured = inner_map
            .iter()
            .any(|(from, to)| to == &binder.name && free_in_body.contains(from));
        if !captured {
            continue;
        }
        let mut suffix = 1usize;
        let fresh = loop {
            let cand = format!("{}{suffix}", binder.name);
            if !avoid.contains(&cand) && !avoid.contains(&format!("{cand}$Dict")) {
                break cand;
            }
            suffix += 1;
        };
        avoid.insert(fresh.clone());
        inner_map.insert(binder.name.clone(), fresh.clone());
        binder.name = fresh;
    }
    Type::Forall {
        vars: next_vars,
        constraints: constraints
            .iter()
            .map(|c| rename_quant_type(c, &inner_map))
            .collect(),
        body: Box::new(rename_quant_type(body, &inner_map)),
    }
}

pub(super) fn collect_free_vars(ty: &Type, bound: &HashSet<&str>, out: &mut HashSet<String>) {
    match ty {
        Type::Var(name) => {
            let base = name.strip_suffix("$Dict").unwrap_or(name.as_str());
            if !bound.contains(name.as_str()) && !bound.contains(base) {
                out.insert(name.clone());
                if base != name {
                    out.insert(base.to_owned());
                }
            }
        }
        Type::Row(row) | Type::Record(row) => {
            for (elem, val) in &row.entries {
                if let Some(name) = elem_var_name(elem)
                    && !bound.contains(name)
                {
                    out.insert(name.to_owned());
                }
                collect_free_vars(val, bound, out);
            }
            if let Some(tail) = &row.tail {
                collect_free_vars(tail, bound, out);
            }
        }
        Type::Without { row, gone } => {
            collect_free_vars(row, bound, out);
            for elem in gone {
                if let Some(name) = elem_var_name(elem)
                    && !bound.contains(name)
                {
                    out.insert(name.to_owned());
                }
            }
        }
        Type::Forall {
            vars,
            constraints,
            body,
        } => {
            let mut inner = bound.clone();
            for b in vars {
                inner.insert(b.name.as_str());
            }
            for c in constraints {
                collect_free_vars(c, &inner, out);
            }
            collect_free_vars(body, &inner, out);
        }
        _ => ty.for_each_child(&mut |child| collect_free_vars(child, bound, out)),
    }
}

pub(super) fn collect_all_var_names(ty: &Type, out: &mut HashSet<String>) {
    match ty {
        Type::Var(name) => {
            out.insert(name.clone());
            if let Some(base) = name.strip_suffix("$Dict") {
                out.insert(base.to_owned());
            }
        }
        Type::Row(row) | Type::Record(row) => {
            for (elem, val) in &row.entries {
                if let Some(name) = elem_var_name(elem) {
                    out.insert(name.to_owned());
                }
                collect_all_var_names(val, out);
            }
            if let Some(tail) = &row.tail {
                collect_all_var_names(tail, out);
            }
        }
        Type::Without { row, gone } => {
            collect_all_var_names(row, out);
            for elem in gone {
                if let Some(name) = elem_var_name(elem) {
                    out.insert(name.to_owned());
                }
            }
        }
        Type::Forall {
            vars,
            constraints,
            body,
        } => {
            for b in vars {
                out.insert(b.name.clone());
            }
            for c in constraints {
                collect_all_var_names(c, out);
            }
            collect_all_var_names(body, out);
        }
        _ => ty.for_each_child(&mut |child| collect_all_var_names(child, out)),
    }
}

/// Two-pass discovery of bound variables occurring in `ty`:
/// 1. Rigid/structural positions first (skipping row entries whose label is a
///    bound variable, because `Row::entries` is sorted by surface spelling).
/// 2. Bound-var-labeled row entries and `Without::gone` items second, sorted by
///    a bound-var-erased shape key so surface spellings cannot bias numbering.
pub(super) fn discover_bound_vars(ty: &Type, bound: &HashSet<&str>, order: &mut Vec<String>) {
    discover_rigid(ty, bound, order);
    discover_bound_labels(ty, bound, order);
}

fn push_if_bound(name: &str, bound: &HashSet<&str>, order: &mut Vec<String>) {
    let base = name.strip_suffix("$Dict").unwrap_or(name);
    let target = if bound.contains(name) {
        Some(name)
    } else if bound.contains(base) {
        Some(base)
    } else {
        None
    };
    if let Some(t) = target
        && !order.iter().any(|existing| existing == t)
    {
        order.push(t.to_owned());
    }
}

fn discover_rigid(ty: &Type, bound: &HashSet<&str>, order: &mut Vec<String>) {
    match ty {
        Type::Var(name) => push_if_bound(name, bound, order),
        Type::Row(row) | Type::Record(row) => {
            for (elem, val) in &row.entries {
                if elem_var_name(elem).is_some_and(|n| bound.contains(n)) {
                    continue;
                }
                discover_rigid(val, bound, order);
            }
            if let Some(tail) = &row.tail {
                discover_rigid(tail, bound, order);
            }
        }
        Type::Without { row, .. } => discover_rigid(row, bound, order),
        Type::Forall {
            vars,
            constraints,
            body,
        } => {
            let mut inner = bound.clone();
            for b in vars {
                inner.remove(b.name.as_str());
            }
            for c in constraints {
                discover_rigid(c, &inner, order);
            }
            discover_rigid(body, &inner, order);
        }
        _ => ty.for_each_child(&mut |child| discover_rigid(child, bound, order)),
    }
}

fn discover_bound_labels(ty: &Type, bound: &HashSet<&str>, order: &mut Vec<String>) {
    match ty {
        Type::Row(row) | Type::Record(row) => {
            let mut deferred: Vec<(&Elem, &Type)> = Vec::new();
            for (elem, val) in &row.entries {
                if elem_var_name(elem).is_some_and(|n| bound.contains(n)) {
                    deferred.push((elem, val));
                } else {
                    discover_bound_labels(val, bound, order);
                }
            }
            deferred.sort_by(|(ea, va), (eb, vb)| {
                elem_kind_rank(ea)
                    .cmp(&elem_kind_rank(eb))
                    .then_with(|| cmp_type(&erase_bound(va, bound), &erase_bound(vb, bound)))
            });
            for (elem, val) in deferred {
                if let Some(name) = elem_var_name(elem) {
                    push_if_bound(name, bound, order);
                }
                discover_rigid(val, bound, order);
                discover_bound_labels(val, bound, order);
            }
            if let Some(tail) = &row.tail {
                discover_bound_labels(tail, bound, order);
            }
        }
        Type::Without { row, gone } => {
            discover_bound_labels(row, bound, order);
            let mut deferred: Vec<&Elem> = gone
                .iter()
                .filter(|e| elem_var_name(e).is_some_and(|n| bound.contains(n)))
                .collect();
            deferred.sort_by_key(|e| elem_kind_rank(e));
            for elem in deferred {
                if let Some(name) = elem_var_name(elem) {
                    push_if_bound(name, bound, order);
                }
            }
        }
        Type::Forall {
            vars,
            constraints,
            body,
        } => {
            let mut inner = bound.clone();
            for b in vars {
                inner.remove(b.name.as_str());
            }
            for c in constraints {
                discover_bound_labels(c, &inner, order);
            }
            discover_bound_labels(body, &inner, order);
        }
        _ => ty.for_each_child(&mut |child| discover_bound_labels(child, bound, order)),
    }
}

fn erase_bound(ty: &Type, bound: &HashSet<&str>) -> Type {
    let map: HashMap<String, String> = bound
        .iter()
        .map(|&name| (name.to_owned(), "$erase".to_owned()))
        .collect();
    rename_quant_type(ty, &map)
}

fn elem_kind_rank(elem: &Elem) -> u8 {
    match elem {
        Elem::Named(_) => 0,
        Elem::Capture(_) => 1,
        Elem::Error(_) => 2,
        Elem::Service(_) => 3,
        Elem::Live => 4,
        Elem::Owner => 5,
        Elem::Provided(inner) => 10 + elem_kind_rank(inner),
        Elem::ProvidedAny => 9,
    }
}

fn elem_var_name(elem: &Elem) -> Option<&str> {
    match elem {
        Elem::Capture(Atom::Var(n)) | Elem::Error(Atom::Var(n)) | Elem::Service(Atom::Var(n)) => {
            Some(n.as_str())
        }
        Elem::Provided(inner) => elem_var_name(inner),
        _ => None,
    }
}

fn rename_atom(atom: &Atom, map: &HashMap<String, String>) -> Atom {
    match atom {
        Atom::Var(name) => Atom::Var(map.get(name).cloned().unwrap_or_else(|| name.clone())),
        Atom::Skolem(s) => Atom::Skolem(*s),
        Atom::Meta(m) => Atom::Meta(m.clone()),
    }
}

fn rename_elem(elem: &Elem, map: &HashMap<String, String>) -> Elem {
    match elem {
        Elem::Named(n) => Elem::Named(n.clone()),
        Elem::Capture(a) => Elem::Capture(rename_atom(a, map)),
        Elem::Error(a) => Elem::Error(rename_atom(a, map)),
        Elem::Service(a) => Elem::Service(rename_atom(a, map)),
        Elem::Live => Elem::Live,
        Elem::Owner => Elem::Owner,
        Elem::Provided(inner) => Elem::Provided(Box::new(rename_elem(inner, map))),
        Elem::ProvidedAny => Elem::ProvidedAny,
    }
}
