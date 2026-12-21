//! Alpha-normalization of free skolems across types, rows, indices, and
//! effect rows for [`super::ScopedCache`] keys.

use crate::types::elem::{Atom, Elem};
use crate::types::ty::{Effects, Index, Row, Type};

fn intern_skolem(skolems: &mut Vec<u32>, id: u32) -> u32 {
    if let Some(pos) = skolems.iter().position(|&s| s == id) {
        u32::try_from(pos).expect("skolem count fits in u32")
    } else {
        let pos = skolems.len();
        skolems.push(id);
        u32::try_from(pos).expect("skolem count fits in u32")
    }
}

fn remap_atom(atom: &Atom, skolems: &mut Vec<u32>) -> Option<Atom> {
    match atom {
        Atom::Meta(_) => None,
        Atom::Var(name) => Some(Atom::Var(name.clone())),
        Atom::Skolem(id) => Some(Atom::Skolem(intern_skolem(skolems, *id))),
    }
}

fn remap_elem(elem: &Elem, skolems: &mut Vec<u32>) -> Option<Elem> {
    match elem {
        Elem::Named(name) => Some(Elem::Named(name.clone())),
        Elem::Live => Some(Elem::Live),
        Elem::Owner => Some(Elem::Owner),
        Elem::ProvidedAny => Some(Elem::ProvidedAny),
        Elem::Provided(inner) => Some(Elem::Provided(Box::new(remap_elem(inner, skolems)?))),
        Elem::Capture(atom) => Some(Elem::Capture(remap_atom(atom, skolems)?)),
        Elem::Error(atom) => Some(Elem::Error(remap_atom(atom, skolems)?)),
        Elem::Service(atom) => Some(Elem::Service(remap_atom(atom, skolems)?)),
    }
}

// Keep large Type temporaries out of each recursive frame. A deeply nested
// goal must reach the node budget even in an unoptimized checker.
fn remap_boxed(ty: &Type, skolems: &mut Vec<u32>, budget: &mut usize) -> Option<Box<Type>> {
    remap_skolems(ty, skolems, budget).map(Box::new)
}

fn remap_row(row: &Row, skolems: &mut Vec<u32>, budget: &mut usize) -> Option<Row> {
    let mut entries = Vec::with_capacity(row.entries.len());
    for (elem, ty) in &row.entries {
        let e = remap_elem(elem, skolems)?;
        let t = remap_skolems(ty, skolems, budget)?;
        entries.push((e, t));
    }
    Row::sort_entries(&mut entries);
    let tail = match row.tail.as_deref() {
        Some(t) => Some(remap_boxed(t, skolems, budget)?),
        None => None,
    };
    let mut optional = Vec::with_capacity(row.optional_slice().len());
    for elem in row.optional_slice() {
        optional.push(remap_elem(elem, skolems)?);
    }
    Some(Row {
        entries,
        tail,
        optional: Row::box_optional(optional),
        written: row.written.clone(),
    })
}

fn remap_many(items: &[Type], skolems: &mut Vec<u32>, budget: &mut usize) -> Option<Vec<Type>> {
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        out.push(remap_skolems(item, skolems, budget)?);
    }
    Some(out)
}

fn remap_index(idx: &Index, skolems: &mut Vec<u32>, budget: &mut usize) -> Option<Index> {
    match idx {
        Index::Int(n) => Some(Index::Int(*n)),
        Index::Char(c) => Some(Index::Char(*c)),
        Index::List(items) => remap_many(items, skolems, budget).map(Index::List),
        Index::Cons(h, t) => Some(Index::Cons(
            remap_boxed(h, skolems, budget)?,
            remap_boxed(t, skolems, budget)?,
        )),
        Index::Succ(n) => Some(Index::Succ(remap_boxed(n, skolems, budget)?)),
        Index::Apply { .. } => None,
    }
}

fn remap_effects(e: &Effects, skolems: &mut Vec<u32>, budget: &mut usize) -> Option<Effects> {
    let services = remap_skolems(&e.services, skolems, budget)?;
    let errors = remap_skolems(&e.errors, skolems, budget)?;
    let provides = match &e.provides {
        Some(p) => Some(remap_skolems(p, skolems, budget)?),
        None => None,
    };
    Some(Effects {
        services,
        errors,
        sync: e.sync,
        direct: e.direct,
        provides,
        widened_from_pure: e.widened_from_pure,
        written: e.written.clone(),
    })
}

/// Alpha-normalizes free `Type::Skolem(id)` occurrences (including inside row
/// labels and `Without::gone`) into deterministic indices `0, 1, 2, ...`,
/// rejecting metas, `Type::Error`, `Index::Apply`, or types exceeding `budget`.
pub(super) fn remap_skolems(ty: &Type, skolems: &mut Vec<u32>, budget: &mut usize) -> Option<Type> {
    *budget = budget.checked_sub(1)?;
    match ty {
        Type::Meta(_) | Type::Error => None,
        Type::Skolem(id) => Some(Type::Skolem(intern_skolem(skolems, *id))),
        Type::Con { .. } | Type::Var(_) | Type::Symbol(_) => Some(ty.clone()),
        Type::Index(idx) => Some(Type::Index(Box::new(remap_index(idx, skolems, budget)?))),
        Type::App { head, arg } => Some(Type::App {
            head: remap_boxed(head, skolems, budget)?,
            arg: remap_boxed(arg, skolems, budget)?,
        }),
        Type::Fun {
            param_name,
            param,
            effects,
            stage,
            result,
        } => {
            let param = remap_boxed(param, skolems, budget)?;
            let effects = match effects.as_deref() {
                Some(e) => Some(Box::new(remap_effects(e, skolems, budget)?)),
                None => None,
            };
            let result = remap_boxed(result, skolems, budget)?;
            Some(Type::Fun {
                param_name: param_name.clone(),
                param,
                effects,
                stage: *stage,
                result,
            })
        }
        Type::Erased(inner) => Some(Type::Erased(remap_boxed(inner, skolems, budget)?)),
        Type::Tuple(items) => remap_many(items, skolems, budget).map(Type::Tuple),
        Type::Record(row) => Some(Type::Record(remap_row(row, skolems, budget)?)),
        Type::Row(row) => Some(Type::Row(remap_row(row, skolems, budget)?)),
        Type::Union(a, b) => Some(Type::Union(
            remap_boxed(a, skolems, budget)?,
            remap_boxed(b, skolems, budget)?,
        )),
        Type::Without { row, gone } => {
            let row = remap_boxed(row, skolems, budget)?;
            let mut remapped_gone = Vec::with_capacity(gone.len());
            for e in gone {
                remapped_gone.push(remap_elem(e, skolems)?);
            }
            Some(Type::Without {
                row,
                gone: remapped_gone,
            })
        }
        Type::Captured {
            ty,
            captures,
            value,
            elided,
        } => Some(Type::Captured {
            ty: remap_boxed(ty, skolems, budget)?,
            captures: remap_boxed(captures, skolems, budget)?,
            value: *value,
            elided: *elided,
        }),
        Type::Bounded { ty, captures } => Some(Type::Bounded {
            ty: remap_boxed(ty, skolems, budget)?,
            captures: remap_boxed(captures, skolems, budget)?,
        }),
        Type::Forall {
            vars,
            constraints,
            body,
        } => Some(Type::Forall {
            vars: vars.clone(),
            constraints: remap_many(constraints, skolems, budget)?,
            body: remap_boxed(body, skolems, budget)?,
        }),
        Type::Exists {
            scope,
            binder,
            contract,
            body,
        } => Some(Type::Exists {
            scope: *scope,
            binder: binder.clone(),
            contract: remap_boxed(contract, skolems, budget)?,
            body: remap_boxed(body, skolems, budget)?,
        }),
    }
}
