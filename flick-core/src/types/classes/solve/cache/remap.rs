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
        Elem::ProvidedAny => Some(Elem::ProvidedAny),
        Elem::Provided(inner) => Some(Elem::Provided(Box::new(remap_elem(inner, skolems)?))),
        Elem::Capture(atom) => Some(Elem::Capture(remap_atom(atom, skolems)?)),
        Elem::Error(atom) => Some(Elem::Error(remap_atom(atom, skolems)?)),
        Elem::Service(atom) => Some(Elem::Service(remap_atom(atom, skolems)?)),
    }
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
        Some(t) => Some(Box::new(remap_skolems(t, skolems, budget)?)),
        None => None,
    };
    Some(Row {
        entries,
        tail,
        written: row.written,
    })
}

fn remap_index(idx: &Index, skolems: &mut Vec<u32>, budget: &mut usize) -> Option<Index> {
    match idx {
        Index::Int(n) => Some(Index::Int(*n)),
        Index::Char(c) => Some(Index::Char(*c)),
        Index::List(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(remap_skolems(item, skolems, budget)?);
            }
            Some(Index::List(out))
        }
        Index::Cons(h, t) => Some(Index::Cons(
            Box::new(remap_skolems(h, skolems, budget)?),
            Box::new(remap_skolems(t, skolems, budget)?),
        )),
        Index::Succ(n) => Some(Index::Succ(Box::new(remap_skolems(n, skolems, budget)?))),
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
        written: e.written,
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
        Type::Erased(inner) => Some(Type::Erased(Box::new(remap_skolems(
            inner, skolems, budget,
        )?))),
        Type::Con { .. } | Type::Var(_) | Type::Symbol(_) => Some(ty.clone()),
        Type::Index(idx) => Some(Type::Index(Box::new(remap_index(idx, skolems, budget)?))),
        Type::App { head, arg } => Some(Type::App {
            head: Box::new(remap_skolems(head, skolems, budget)?),
            arg: Box::new(remap_skolems(arg, skolems, budget)?),
        }),
        Type::Fun {
            param,
            effects,
            result,
        } => {
            let param = Box::new(remap_skolems(param, skolems, budget)?);
            let effects = match effects.as_deref() {
                Some(e) => Some(Box::new(remap_effects(e, skolems, budget)?)),
                None => None,
            };
            let result = Box::new(remap_skolems(result, skolems, budget)?);
            Some(Type::Fun {
                param,
                effects,
                result,
            })
        }
        Type::Tuple(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(remap_skolems(item, skolems, budget)?);
            }
            Some(Type::Tuple(out))
        }
        Type::Record(row) => Some(Type::Record(remap_row(row, skolems, budget)?)),
        Type::Row(row) => Some(Type::Row(remap_row(row, skolems, budget)?)),
        Type::Union(a, b) => Some(Type::Union(
            Box::new(remap_skolems(a, skolems, budget)?),
            Box::new(remap_skolems(b, skolems, budget)?),
        )),
        Type::Without { row, gone } => {
            let row = Box::new(remap_skolems(row, skolems, budget)?);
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
            ty: Box::new(remap_skolems(ty, skolems, budget)?),
            captures: Box::new(remap_skolems(captures, skolems, budget)?),
            value: *value,
            elided: *elided,
        }),
        Type::Bounded { ty, captures } => Some(Type::Bounded {
            ty: Box::new(remap_skolems(ty, skolems, budget)?),
            captures: Box::new(remap_skolems(captures, skolems, budget)?),
        }),
        Type::Forall {
            vars,
            constraints,
            body,
        } => {
            let mut out = Vec::with_capacity(constraints.len());
            for c in constraints {
                out.push(remap_skolems(c, skolems, budget)?);
            }
            let body = Box::new(remap_skolems(body, skolems, budget)?);
            Some(Type::Forall {
                vars: vars.clone(),
                constraints: out,
                body,
            })
        }
        Type::Exists {
            scope,
            binder,
            contract,
            body,
        } => Some(Type::Exists {
            scope: *scope,
            binder: binder.clone(),
            contract: Box::new(remap_skolems(contract, skolems, budget)?),
            body: Box::new(remap_skolems(body, skolems, budget)?),
        }),
    }
}
