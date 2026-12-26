//! Reference-model natives for `Effect`, `Layer`, `Ref.modify`, and `todo`/`defect`.

use std::rc::Rc;

use crate::syntax::{Arm, Const, Head, Lit, Pat, Path, Term};

use super::of;

pub(super) fn succeed(args: &[Term], _: &mut String) -> Result<Term, String> {
    Ok(Term::Task(Rc::new(args[0].clone())))
}

pub(super) fn await_(t: &Term) -> Term {
    Term::Await(Rc::new(t.clone()))
}

pub(super) fn map_eff(args: &[Term], _: &mut String) -> Result<Term, String> {
    Ok(Term::Task(Rc::new(Term::app(
        args[0].clone(),
        await_(&args[1]),
    ))))
}

pub(super) fn flat_map_eff(args: &[Term], _: &mut String) -> Result<Term, String> {
    let next = Term::app(args[0].clone(), await_(&args[1]));
    Ok(Term::Task(Rc::new(Term::Await(Rc::new(next)))))
}

/// The first, then the second: `map2` runs its arguments in order.
pub(super) fn map2_eff(args: &[Term], _: &mut String) -> Result<Term, String> {
    let both = Term::Let(
        "$a".into(),
        None,
        Rc::new(await_(&args[1])),
        Rc::new(Term::Let(
            "$b".into(),
            None,
            Rc::new(await_(&args[2])),
            Rc::new(Term::apps(
                args[0].clone(),
                [Term::Var("$a".into()), Term::Var("$b".into())],
            )),
        )),
    );
    Ok(Term::Task(Rc::new(both)))
}

/// `from_result r` of §1.4: `raise v` for `Err v`, `v` for `Ok v`.
pub(super) fn from_result(args: &[Term], _: &mut String) -> Result<Term, String> {
    match (of(&args[0], "Ok"), of(&args[0], "Err")) {
        (Some([v]), _) => Ok(v.clone()),
        (_, Some([e])) => Ok(Term::Raise(Rc::new(e.clone()))),
        _ => Err(format!("{args:?}")),
    }
}

/// `match f (Ref.get c) with (b, a) → let _ = Ref.set c a in b`.
pub(super) fn ref_modify(args: &[Term], _: &mut String) -> Result<Term, String> {
    let cell = args[0].clone();
    let get = Term::app(Term::konst(Const::RefGet), cell.clone());
    let set = Term::apps(
        Term::konst(Const::RefSet),
        [cell, Term::Var("$next".into())],
    );
    let arm = Arm {
        pat: Pat::Tuple(Rc::from([
            Pat::Var("$out".into()),
            Pat::Var("$next".into()),
        ])),
        guard: None,
        body: Term::Let(
            "_".into(),
            None,
            Rc::new(set),
            Rc::new(Term::Var("$out".into())),
        ),
    };
    Ok(Term::Match(
        Rc::new(Term::app(args[1].clone(), get)),
        Rc::from([arm]),
    ))
}

fn tag(t: &Term) -> Result<Path, String> {
    match t {
        Term::Tag(s) => Ok(s.clone()),
        other => Err(format!("not a service: {other:?}")),
    }
}

/// `Layer.succeed S impl` is `Layer.succeed_S impl` (§1.4).
pub(super) fn layer_succeed(args: &[Term], _: &mut String) -> Result<Term, String> {
    let s = tag(&args[0])?;
    Ok(Term::Apply(
        Head::Const(Const::LayerSucceed(s)),
        Rc::from([args[1].clone()]),
    ))
}

pub(super) fn layer_effect(args: &[Term], _: &mut String) -> Result<Term, String> {
    let s = tag(&args[0])?;
    Ok(Term::Apply(
        Head::Const(Const::LayerEffect(s)),
        Rc::from([args[1].clone()]),
    ))
}

pub(super) fn layer_merge(args: &[Term], _: &mut String) -> Result<Term, String> {
    Ok(Term::Apply(Head::Const(Const::LayerMerge), args.into()))
}

/// Lends the owner to the callback for the time of its call.
pub(super) fn borrow_owned(args: &[Term], _: &mut String) -> Result<Term, String> {
    Ok(Term::app(args[1].clone(), args[0].clone()))
}

pub(super) fn todo(args: &[Term], _: &mut String) -> Result<Term, String> {
    match args {
        [Term::Lit(Lit::String(s))] => Ok(Term::Die(s.clone())),
        _ => Err(format!("{args:?}")),
    }
}
