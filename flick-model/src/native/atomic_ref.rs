//! Reference-model natives for versioned `AtomicRef` snapshot publication (`#1288`).
//!
//! - `AtomicRef a` is a `Ref (Int64, a)` storing `(version, value)`.
//! - `Snapshot a` is a 3-tuple `(cell, version, value)`.

use std::rc::Rc;

use flick_ir::{Arith, Num};

use crate::syntax::{Arm, Const, Lit, Pat, Prim, Term};

use super::cond;

fn tuple2(a: Term, b: Term) -> Term {
    Term::Tuple(Rc::from([a, b]))
}

fn tuple3(a: Term, b: Term, c: Term) -> Term {
    Term::Tuple(Rc::from([a, b, c]))
}

fn add_i64(a: Term, b: i64) -> Term {
    Term::apps(
        Term::prim(Prim::Arith(Arith::Add, Num::Int64)),
        [a, Term::Lit(Lit::Int64(b))],
    )
}

pub(super) fn make(args: &[Term], _: &mut String) -> Result<Term, String> {
    let state = tuple2(Term::Lit(Lit::Int64(0)), args[0].clone());
    Ok(Term::app(Term::konst(Const::RefMake), state))
}

pub(super) fn load(args: &[Term], _: &mut String) -> Result<Term, String> {
    let cell = args[0].clone();
    let get = Term::app(Term::konst(Const::RefGet), cell.clone());
    let arm = Arm {
        pat: Pat::Tuple(Rc::from([Pat::Var("$ver".into()), Pat::Var("$val".into())])),
        guard: None,
        body: tuple3(cell, Term::Var("$ver".into()), Term::Var("$val".into())),
    };
    Ok(Term::Match(Rc::new(get), Rc::from([arm])))
}

pub(super) fn value(args: &[Term], _: &mut String) -> Result<Term, String> {
    match &args[0] {
        Term::Tuple(items) if items.len() == 3 => Ok(items[2].clone()),
        other => Err(format!("expected AtomicRef snapshot tuple, got {other:?}")),
    }
}

pub(super) fn version(args: &[Term], _: &mut String) -> Result<Term, String> {
    match &args[0] {
        Term::Tuple(items) if items.len() == 3 => Ok(items[1].clone()),
        other => Err(format!("expected AtomicRef snapshot tuple, got {other:?}")),
    }
}

pub(super) fn same_publication(args: &[Term], _: &mut String) -> Result<Term, String> {
    match (&args[0], &args[1]) {
        (Term::Tuple(a), Term::Tuple(b)) if a.len() == 3 && b.len() == 3 => {
            let same_cell = match (&a[0], &b[0]) {
                (Term::Loc(l1), Term::Loc(l2)) => l1 == l2,
                _ => false,
            };
            let same_ver = match (&a[1], &b[1]) {
                (Term::Lit(Lit::Int64(v1)), Term::Lit(Lit::Int64(v2))) => v1 == v2,
                _ => false,
            };
            Ok(Term::bool(same_cell && same_ver))
        }
        _ => Err(format!("expected two AtomicRef snapshots, got {args:?}")),
    }
}

pub(super) fn store(args: &[Term], _: &mut String) -> Result<Term, String> {
    store_or_swap(args, false)
}

pub(super) fn swap(args: &[Term], _: &mut String) -> Result<Term, String> {
    store_or_swap(args, true)
}

fn store_or_swap(args: &[Term], return_previous: bool) -> Result<Term, String> {
    let next_val = args[0].clone();
    let cell = args[1].clone();
    let get = Term::app(Term::konst(Const::RefGet), cell.clone());
    let next_ver = add_i64(Term::Var("$ver".into()), 1);
    let set = Term::apps(
        Term::konst(Const::RefSet),
        [
            cell.clone(),
            tuple2(Term::Var("$nver".into()), next_val.clone()),
        ],
    );
    let result = if return_previous {
        tuple3(cell, Term::Var("$ver".into()), Term::Var("$old".into()))
    } else {
        tuple3(cell, Term::Var("$nver".into()), next_val)
    };
    let arm = Arm {
        pat: Pat::Tuple(Rc::from([Pat::Var("$ver".into()), Pat::Var("$old".into())])),
        guard: None,
        body: Term::Let(
            "$nver".into(),
            None,
            Rc::new(next_ver),
            Rc::new(Term::Let("_".into(), None, Rc::new(set), Rc::new(result))),
        ),
    };
    Ok(Term::Match(Rc::new(get), Rc::from([arm])))
}

pub(super) fn compare_exchange(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (exp_cell, exp_ver) = match &args[0] {
        Term::Tuple(items) if items.len() == 3 => (items[0].clone(), items[1].clone()),
        other => return Err(format!("expected AtomicRef snapshot tuple, got {other:?}")),
    };
    let desired = args[1].clone();
    let cell = args[2].clone();
    let same_cell = match (&cell, &exp_cell) {
        (Term::Loc(l1), Term::Loc(l2)) => l1 == l2,
        _ => false,
    };
    let get = Term::app(Term::konst(Const::RefGet), cell.clone());
    let cur_snap = tuple3(
        cell.clone(),
        Term::Var("$ver".into()),
        Term::Var("$val".into()),
    );
    let conflict = tuple2(Term::bool(false), cur_snap);
    let body = if same_cell {
        let ver_eq = Term::apps(Term::prim(Prim::Eq), [Term::Var("$ver".into()), exp_ver]);
        let next_ver = add_i64(Term::Var("$ver".into()), 1);
        let set = Term::apps(
            Term::konst(Const::RefSet),
            [
                cell.clone(),
                tuple2(Term::Var("$nver".into()), desired.clone()),
            ],
        );
        let commit = Term::Let(
            "$nver".into(),
            None,
            Rc::new(next_ver),
            Rc::new(Term::Let(
                "_".into(),
                None,
                Rc::new(set),
                Rc::new(tuple2(
                    Term::bool(true),
                    tuple3(cell, Term::Var("$nver".into()), desired),
                )),
            )),
        );
        cond(ver_eq, commit, conflict)
    } else {
        conflict
    };
    let arm = Arm {
        pat: Pat::Tuple(Rc::from([Pat::Var("$ver".into()), Pat::Var("$val".into())])),
        guard: None,
        body,
    };
    Ok(Term::Match(Rc::new(get), Rc::from([arm])))
}
