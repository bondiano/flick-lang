//! Strict list operations used when splitting and joining encoded fields.

use std::rc::Rc;

use super::{cond, list, model, prelude};
use crate::syntax::{Arm, Lit, Pat, Prim, Term};

pub(super) fn reverse(args: &[Term], _: &mut String) -> Result<Term, String> {
    Ok(Term::List(list(&args[0])?.iter().rev().cloned().collect()))
}

pub(super) fn fold(args: &[Term], _: &mut String) -> Result<Term, String> {
    let xs = list(&args[2])?;
    Ok(xs.iter().fold(args[1].clone(), |acc, x| {
        Term::apps(args[0].clone(), [acc, x.clone()])
    }))
}

pub(super) fn fold_right(args: &[Term], _: &mut String) -> Result<Term, String> {
    let xs = list(&args[2])?;
    Ok(xs.iter().rev().fold(args[1].clone(), |acc, x| {
        Term::apps(args[0].clone(), [x.clone(), acc])
    }))
}

pub(super) fn concat(args: &[Term], _: &mut String) -> Result<Term, String> {
    let mut result = Vec::new();
    for xs in list(&args[0])? {
        result.extend_from_slice(list(xs)?);
    }
    Ok(Term::List(result.into()))
}

fn count(value: &Term) -> Result<usize, String> {
    match value {
        Term::Lit(Lit::Int(n)) => Ok(usize::try_from(*n).unwrap_or(0)),
        _ => Err(format!("expected a length, got {value:?}")),
    }
}

pub(super) fn repeat(args: &[Term], _: &mut String) -> Result<Term, String> {
    Ok(Term::List(vec![args[1].clone(); count(&args[0])?].into()))
}

pub(super) fn take(args: &[Term], _: &mut String) -> Result<Term, String> {
    let xs = list(&args[1])?;
    Ok(Term::List(Rc::from(&xs[..count(&args[0])?.min(xs.len())])))
}

pub(super) fn drop(args: &[Term], _: &mut String) -> Result<Term, String> {
    let xs = list(&args[1])?;
    Ok(Term::List(Rc::from(&xs[count(&args[0])?.min(xs.len())..])))
}

pub(super) fn all(args: &[Term], _: &mut String) -> Result<Term, String> {
    Ok(list(&args[1])?
        .iter()
        .rev()
        .fold(Term::bool(true), |rest, x| {
            cond(
                Term::app(args[0].clone(), x.clone()),
                rest,
                Term::bool(false),
            )
        }))
}

pub(super) fn any(args: &[Term], _: &mut String) -> Result<Term, String> {
    Ok(list(&args[1])?
        .iter()
        .rev()
        .fold(Term::bool(false), |rest, x| {
            cond(
                Term::app(args[0].clone(), x.clone()),
                Term::bool(true),
                rest,
            )
        }))
}

pub(super) fn filter(args: &[Term], _: &mut String) -> Result<Term, String> {
    Ok(list(&args[1])?
        .iter()
        .rev()
        .fold(Term::List(Rc::from([])), |rest, x| {
            let keep = Term::apps(
                Term::prim(Prim::ListConcat),
                [Term::List(Rc::from([x.clone()])), rest.clone()],
            );
            cond(Term::app(args[0].clone(), x.clone()), keep, rest)
        }))
}

pub(super) fn sort_by(args: &[Term], _: &mut String) -> Result<Term, String> {
    let order = &args[0];
    Ok(list(&args[1])?
        .iter()
        .rev()
        .fold(Term::List(Rc::from([])), |acc, x| {
            Term::apps(model("listSortInsert"), [order.clone(), x.clone(), acc])
        }))
}

pub(super) fn sort_insert(args: &[Term], _: &mut String) -> Result<Term, String> {
    let order = &args[0];
    let elem = &args[1];
    let sorted = list(&args[2])?;
    let Some((head, tail)) = sorted.split_first() else {
        return Ok(Term::List(Rc::from([elem.clone()])));
    };
    let tail_term = Term::List(Rc::from(tail));
    let after = Term::apps(
        Term::prim(Prim::ListConcat),
        [
            Term::List(Rc::from([head.clone()])),
            Term::apps(
                model("listSortInsert"),
                [order.clone(), elem.clone(), tail_term],
            ),
        ],
    );
    let mut before_items = Vec::with_capacity(sorted.len() + 1);
    before_items.push(elem.clone());
    before_items.extend_from_slice(sorted);
    let before = Term::List(before_items.into());
    Ok(Term::Match(
        Rc::new(Term::apps(order.clone(), [elem.clone(), head.clone()])),
        Rc::from([
            Arm {
                pat: Pat::Con(prelude("Ordering", "GT", 0), Rc::from([])),
                guard: None,
                body: after,
            },
            Arm {
                pat: Pat::Wild,
                guard: None,
                body: before,
            },
        ]),
    ))
}
