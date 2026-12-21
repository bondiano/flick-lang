//! Substitution of types, rows and captures in polymorphic schemes.

use std::collections::HashMap;
use std::rc::Rc;

use super::Inst;
use crate::syntax::Name;
use crate::types::{Caps, Fields, Kind, Row, Scheme, Stage, Type, Var};

pub(in crate::check) fn substitute_all(t: &Type, vars: &[(Name, Kind)], insts: &[Inst]) -> Type {
    substitute(t, &names(vars, insts))
}

pub(in crate::check) fn names(vars: &[(Name, Kind)], insts: &[Inst]) -> HashMap<Name, Inst> {
    vars.iter()
        .map(|(n, _)| n.clone())
        .zip(insts.iter().cloned())
        .collect()
}

/// `C[ᾱ := τ̄, c̄ := C̄, ē := ρ̄]`: an atom or tail that becomes a type or
/// a row of errors is what that type or row names.
pub(in crate::check) fn substitute_caps(c: &Caps, map: &HashMap<Name, Inst>) -> Caps {
    let mut out = Caps {
        owner: c.owner,
        ..Caps::default()
    };
    let all = c.atoms.iter().map(|v| (v, true));
    for (v, atom) in all.chain(c.vars.iter().map(|v| (v, false))) {
        let inst = match v {
            Var::Named(n) => map.get(n),
            Var::Meta(_) => None,
        };
        match inst {
            Some(Inst::Caps(more)) => out = out.union(more),
            Some(Inst::Type(t)) => free_atoms(t, &mut out),
            Some(Inst::Row(r)) => row_atoms(r, &mut out),
            _ if atom => {
                out.atoms.insert(v.clone());
            }
            _ => {
                out.vars.insert(v.clone());
            }
        }
    }
    out
}

/// The variables of `t` as atoms, its qualifiers as they are: `⌈t⌉` of a
/// type without hidden storage.
fn free_atoms(t: &Type, out: &mut Caps) {
    match t {
        Type::Var(v) => {
            out.atoms.insert(v.clone());
        }
        Type::App(a, b) | Type::Fun(a, _, b) => {
            free_atoms(a, out);
            free_atoms(b, out);
        }
        Type::Eff(_, _, x) | Type::Ref(x) => free_atoms(x, out),
        Type::Captured(x, c) | Type::Bounded(x, c) => {
            *out = out.union(c);
            free_atoms(x, out);
        }
        Type::Tuple(ts) => ts.iter().for_each(|t| free_atoms(t, out)),
        Type::Stuck(f, ts) => f
            .env()
            .iter()
            .chain(ts.iter())
            .for_each(|t| free_atoms(t, out)),
        Type::Record(f) => f.fields.values().for_each(|t| free_atoms(t, out)),
        Type::Errors(r) => row_atoms(r, out),
        Type::Caps(c) => *out = out.union(c),
        Type::Exists(_, _, b) | Type::OpenedExists(_, _, b) => free_atoms(b, out),
        _ => {}
    }
}

/// `⌈Errors ρ⌉`: what the errors of `ρ` name and its variables.
fn row_atoms(r: &Row, out: &mut Caps) {
    for args in r.elems.values() {
        args.iter().for_each(|t| free_atoms(t, out));
    }
    out.atoms.extend(r.vars.iter().cloned());
}

/// `σ[s̄ := ϱ̄]`: `s` with each region of `renamed` in place of its name, but
/// for a name the signature binds itself.
pub(crate) fn in_regions(s: &Scheme, renamed: &[(Name, Name)]) -> Scheme {
    let map: HashMap<Name, Inst> = renamed
        .iter()
        .filter(|(n, r)| n != r && !s.vars.iter().any(|(v, _)| v == n))
        .map(|(n, r)| (n.clone(), Inst::Type(Type::Var(Var::Named(r.clone())))))
        .collect();
    if map.is_empty() {
        return s.clone();
    }
    Scheme {
        overlays: s.map_overlays(|t| substitute(t, &map)),
        vars: s.vars.clone(),
        body: substitute(&s.body, &map),
        outlives: (s.outlives.iter())
            .map(|(c, r)| (substitute_caps(c, &map), substitute(r, &map)))
            .collect(),
    }
}

/// `τ[ᾱ := τ̄]`.
pub(crate) fn substitute(t: &Type, map: &HashMap<Name, Inst>) -> Type {
    if map.is_empty() {
        return t.clone();
    }
    let s = |t: &Rc<Type>| Rc::new(substitute(t, map));
    match t {
        Type::Var(Var::Named(n)) => match map.get(n) {
            Some(Inst::Type(t)) => t.clone(),
            // a row as the argument of a type: `Fiber e a`, `Failure e`
            Some(Inst::Row(r)) => Type::Errors(r.clone()),
            Some(Inst::Caps(c)) => Type::Caps(c.clone()),
            _ => t.clone(),
        },
        Type::Captured(x, c) => Type::Captured(s(x), substitute_caps(c, map)),
        Type::Bounded(x, c) => Type::Bounded(s(x), substitute_caps(c, map)),
        Type::Var(_) | Type::Con(_) | Type::Module(_) | Type::OpenedModule(..) => t.clone(),
        Type::App(h, a) => Type::app(substitute(h, map), substitute(a, map)),
        Type::Fun(p, st, r) => Type::Fun(s(p), substitute_stage(st, map), s(r)),
        Type::Eff(r, e, x) => Type::Eff(substitute_row(r, map), substitute_row(e, map), s(x)),
        Type::EffOf(r, e) => Type::EffOf(substitute_row(r, map), substitute_row(e, map)),
        Type::Ref(x) => Type::Ref(s(x)),
        Type::Layer(i, e, o) => Type::Layer(
            substitute_row(i, map),
            substitute_row(e, map),
            substitute_row(o, map),
        ),
        Type::Record(f) => Type::Record(Fields {
            excluded: f.excluded.clone(),
            fields: f
                .fields
                .iter()
                .map(|(l, t)| (l.clone(), substitute(t, map)))
                .collect(),
            tail: match &f.tail {
                Some(Var::Named(n)) => match map.get(n) {
                    Some(Inst::Tail(v)) => Some(v.clone()),
                    _ => f.tail.clone(),
                },
                other => other.clone(),
            },
        }),
        Type::Tuple(ts) => Type::Tuple(ts.iter().map(|t| substitute(t, map)).collect()),
        Type::Errors(r) => Type::Errors(substitute_row(r, map)),
        Type::Caps(c) => Type::Caps(substitute_caps(c, map)),
        Type::Impl(ri, r) => Type::Impl(substitute_row(ri, map), substitute_row(r, map)),
        Type::Tag(r) => Type::Tag(substitute_row(r, map)),
        Type::Dict(c, ts) => Type::Dict(c.clone(), ts.iter().map(|t| substitute(t, map)).collect()),
        Type::Stuck(f, ts) => Type::Stuck(
            f.map_env(|t| substitute(t, map)),
            ts.iter().map(|t| substitute(t, map)).collect(),
        ),
        Type::Env(r) => Type::Env(substitute_row(r, map)),
        Type::Forall(sc) => {
            let inner: HashMap<Name, Inst> = map
                .iter()
                .filter(|(n, _)| !sc.vars.iter().any(|(v, _)| v == *n))
                .map(|(n, i)| (n.clone(), i.clone()))
                .collect();
            Type::Forall(Rc::new(Scheme {
                overlays: sc.map_overlays(|t| substitute(t, &inner)),
                vars: sc.vars.clone(),
                body: substitute(&sc.body, &inner),
                outlives: sc
                    .outlives
                    .iter()
                    .map(|(c, r)| (substitute_caps(c, &inner), substitute(r, &inner)))
                    .collect(),
            }))
        }
        Type::Exists(k, sig, b) => Type::Exists(k.clone(), sig.clone(), s(b)),
        Type::OpenedExists(sig, w, b) => Type::OpenedExists(sig.clone(), *w, s(b)),
    }
}

fn substitute_stage(s: &Stage, map: &HashMap<Name, Inst>) -> Stage {
    match s {
        Stage::Pure => Stage::Pure,
        Stage::Runtime(r, e) => Stage::Runtime(substitute_row(r, map), substitute_row(e, map)),
    }
}

pub(in crate::check) fn substitute_row(r: &Row, map: &HashMap<Name, Inst>) -> Row {
    let mut out = Row {
        elems: r
            .elems
            .iter()
            .map(|(n, args)| (n.clone(), args.iter().map(|a| substitute(a, map)).collect()))
            .collect(),
        ..Row::default()
    };
    for v in &r.vars {
        let gone = r.less_of(v).cloned().collect();
        match v {
            Var::Named(n) => match map.get(n) {
                Some(Inst::Row(inner)) => out.add_less(inner, &gone),
                _ => out.add_var(v, &gone),
            },
            Var::Meta(_) => out.add_var(v, &gone),
        }
    }
    out
}

/// The parameters of a class as `args`.
pub(in crate::check) fn params(params: &[Name], args: &[Type]) -> HashMap<Name, Inst> {
    params
        .iter()
        .cloned()
        .zip(args.iter().map(|a| Inst::Type(a.clone())))
        .collect()
}
