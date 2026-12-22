//! Reference-model natives for typed scalar atomic record fields (`#1285`).

use std::rc::Rc;

use crate::syntax::{Const, Head, Lit, Name, Storage, StorageOwner, Term};

use super::cond;

fn label_name(term: &Term) -> Result<Name, String> {
    match term {
        Term::Apply(Head::Const(Const::Label(name)), args) if args.is_empty() => Ok(name.clone()),
        Term::Lit(Lit::String(name)) => Ok(name.clone()),
        other => Err(format!("expected record label, got {other:?}")),
    }
}

fn atomic_load_term(field: Name, rec: Term) -> Term {
    Term::app(
        Term::konst(Const::Storage(Storage::AtomicLoad(
            StorageOwner::Confined,
            field,
        ))),
        rec,
    )
}

fn atomic_store_term(field: Name, rec: Term, value: Term) -> Term {
    Term::apps(
        Term::konst(Const::Storage(Storage::Store(
            StorageOwner::Confined,
            field,
        ))),
        [rec, value],
    )
}

pub(super) fn field_load(args: &[Term], _: &mut String) -> Result<Term, String> {
    let field = label_name(&args[1])?;
    Ok(atomic_load_term(field, args[2].clone()))
}

pub(super) fn field_store(args: &[Term], _: &mut String) -> Result<Term, String> {
    let field = label_name(&args[1])?;
    Ok(atomic_store_term(field, args[3].clone(), args[2].clone()))
}

pub(super) fn field_swap(args: &[Term], _: &mut String) -> Result<Term, String> {
    let field = label_name(&args[1])?;
    let val = args[2].clone();
    let rec = args[3].clone();
    let load = atomic_load_term(field.clone(), rec.clone());
    let store = atomic_store_term(field, rec, val);
    Ok(Term::Let(
        "$prev".into(),
        None,
        Rc::new(load),
        Rc::new(Term::Let(
            "_".into(),
            None,
            Rc::new(store),
            Rc::new(Term::Var("$prev".into())),
        )),
    ))
}

fn operands(term: &Term) -> Result<&[Term], String> {
    match term {
        Term::Tuple(items) => Ok(items),
        other => Err(format!("expected atomic operands, got {other:?}")),
    }
}

pub(super) fn field_fetch_binop(args: &[Term], _: &mut String) -> Result<Term, String> {
    let field = label_name(&args[1])?;
    let [op, delta] = operands(&args[2])? else {
        return Err("expected an operation and a delta".into());
    };
    let rec = args[3].clone();
    let load = atomic_load_term(field.clone(), rec.clone());
    let next = Term::apps(op.clone(), [Term::Var("$prev".into()), delta.clone()]);
    let store = atomic_store_term(field, rec, Term::Var("$next".into()));
    Ok(Term::Let(
        "$prev".into(),
        None,
        Rc::new(load),
        Rc::new(Term::Let(
            "$next".into(),
            None,
            Rc::new(next),
            Rc::new(Term::Let(
                "_".into(),
                None,
                Rc::new(store),
                Rc::new(Term::Var("$prev".into())),
            )),
        )),
    ))
}

pub(super) fn field_compare_exchange(args: &[Term], _: &mut String) -> Result<Term, String> {
    let field = label_name(&args[1])?;
    let [eq, expected, desired] = operands(&args[2])? else {
        return Err("expected equality, expected and desired values".into());
    };
    let rec = args[3].clone();
    let load = atomic_load_term(field.clone(), rec.clone());
    let store = atomic_store_term(field, rec, desired.clone());
    let matched = Term::apps(eq.clone(), [Term::Var("$prev".into()), expected.clone()]);
    let then_branch = Term::Let(
        "_".into(),
        None,
        Rc::new(store),
        Rc::new(Term::Tuple(Rc::from([
            Term::bool(true),
            Term::Var("$prev".into()),
        ]))),
    );
    let else_branch = Term::Tuple(Rc::from([Term::bool(false), Term::Var("$prev".into())]));
    Ok(Term::Let(
        "$prev".into(),
        None,
        Rc::new(load),
        Rc::new(cond(matched, then_branch, else_branch)),
    ))
}
