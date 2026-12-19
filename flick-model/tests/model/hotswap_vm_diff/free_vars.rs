//! Free variables of the λFlick terms the hot-swap diff compiler lowers.

use std::collections::BTreeSet;

use flick_model::syntax::{Pat, Term};

pub(super) fn free_vars_in(term: &Term, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match term {
        Term::Var(v) => {
            if !bound.contains(v.as_ref()) {
                out.insert(v.to_string());
            }
        }
        Term::Lam(p, body) => {
            let mut inner = bound.clone();
            inner.insert(p.to_string());
            free_vars_in(body, &inner, out);
        }
        Term::App(f, a) => {
            free_vars_in(f, bound, out);
            free_vars_in(a, bound, out);
        }
        Term::Let(x, _, rhs, body) => {
            free_vars_in(rhs, bound, out);
            let mut inner = bound.clone();
            inner.insert(x.to_string());
            free_vars_in(body, &inner, out);
        }
        Term::LetRec(f, _, rhs, body) => {
            let mut inner = bound.clone();
            inner.insert(f.to_string());
            free_vars_in(rhs, &inner, out);
            free_vars_in(body, &inner, out);
        }
        Term::Tuple(es) => {
            for e in es.iter() {
                free_vars_in(e, bound, out);
            }
        }
        Term::Record(fs) => {
            for (_, e) in fs.iter() {
                free_vars_in(e, bound, out);
            }
        }
        Term::Match(scrut, arms) => {
            free_vars_in(scrut, bound, out);
            for arm in arms.iter() {
                let mut inner = bound.clone();
                collect_pat_vars(&arm.pat, &mut inner);
                free_vars_in(&arm.body, &inner, out);
            }
        }
        Term::Apply(_, args) => {
            for arg in args.iter() {
                free_vars_in(arg, bound, out);
            }
        }
        Term::Lit(_) | Term::Global(_) | Term::Loc(_) | Term::Die(_) => {}
        other => panic!("unexpected term in free_vars_in: {other:?}"),
    }
}

fn collect_pat_vars(pat: &Pat, out: &mut BTreeSet<String>) {
    match pat {
        Pat::Var(v) => {
            out.insert(v.to_string());
        }
        Pat::Tuple(ps) => {
            for p in ps.iter() {
                collect_pat_vars(p, out);
            }
        }
        Pat::Wild | Pat::Lit(_) => {}
        other => panic!("unexpected pattern in hot-swap diff test: {other:?}"),
    }
}
