//! Strict list operations used when splitting and joining encoded fields.

use std::rc::Rc;

use super::{cond, data, list, model, prelude};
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

pub(super) fn find(args: &[Term], _: &mut String) -> Result<Term, String> {
    let none = data(prelude("Option", "None", 0), Vec::new());
    Ok(list(&args[1])?.iter().rev().fold(none, |rest, x| {
        let found = data(prelude("Option", "Some", 1), vec![x.clone()]);
        cond(Term::app(args[0].clone(), x.clone()), found, rest)
    }))
}

/// The predicate is pure, so nobody sees that it runs twice.
pub(super) fn partition(args: &[Term], out: &mut String) -> Result<Term, String> {
    let kept = Term::app(args[0].clone(), Term::Var("x".into()));
    let dropped = Term::lam("x", cond(kept, Term::bool(false), Term::bool(true)));
    let dropped = filter(&[dropped, args[1].clone()], out)?;
    Ok(Term::Tuple([filter(args, out)?, dropped].into()))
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

pub(super) fn length(args: &[Term], _: &mut String) -> Result<Term, String> {
    let values = list(&args[0])?;
    Ok(Term::Lit(Lit::Int(
        values.iter().fold(0_i32, |n, _| n.wrapping_add(1)),
    )))
}

/// `Some` of the element at the index, or `None` out of range.
pub(super) fn get(args: &[Term], _: &mut String) -> Result<Term, String> {
    let Term::Lit(Lit::Int(i)) = &args[0] else {
        return Err(format!("{args:?}"));
    };
    let values = list(&args[1])?;
    Ok(match usize::try_from(*i).ok().and_then(|i| values.get(i)) {
        Some(x) => data(prelude("Option", "Some", 1), vec![x.clone()]),
        None => data(prelude("Option", "None", 0), Vec::new()),
    })
}

/// `eq x₁ y₁ && (eq x₂ y₂ && …)`, when the lengths agree.
pub(super) fn equals(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (xs, ys) = (list(&args[1])?, list(&args[2])?);
    if xs.len() != ys.len() {
        return Ok(Term::bool(false));
    }
    let pairs = xs.iter().zip(ys).rev();
    Ok(pairs.fold(Term::bool(true), |rest, (x, y)| {
        cond(
            Term::apps(args[0].clone(), [x.clone(), y.clone()]),
            rest,
            Term::bool(false),
        )
    }))
}

pub(super) fn map(args: &[Term], _: &mut String) -> Result<Term, String> {
    let calls = list(&args[1])?
        .iter()
        .map(|x| Term::app(args[0].clone(), x.clone()));
    Ok(Term::List(calls.collect()))
}

pub(super) fn map_indexed(args: &[Term], _: &mut String) -> Result<Term, String> {
    let calls = (0..)
        .zip(list(&args[1])?.iter())
        .map(|(i, x)| Term::apps(args[0].clone(), [Term::Lit(Lit::Int(i)), x.clone()]));
    Ok(Term::List(calls.collect()))
}

/// `f` on each element, one after another, for what it does.
pub(super) fn each(args: &[Term], _: &mut String) -> Result<Term, String> {
    let xs = list(&args[1])?;
    Ok(xs.iter().rev().fold(Term::unit(), |rest, x| {
        let call = Term::app(args[0].clone(), x.clone());
        Term::Let("_".into(), None, Rc::new(call), Rc::new(rest))
    }))
}

pub(super) fn flat_map(args: &[Term], _: &mut String) -> Result<Term, String> {
    let calls = list(&args[1])?
        .iter()
        .map(|x| Term::app(args[0].clone(), x.clone()));
    Ok(calls
        .rev()
        .reduce(|acc, x| Term::apps(Term::prim(Prim::ListConcat), [x, acc]))
        .unwrap_or_else(|| Term::List(Rc::from([]))))
}

/// Every pair, the first list outermost.
pub(super) fn map2(args: &[Term], _: &mut String) -> Result<Term, String> {
    let (xs, ys) = (list(&args[1])?, list(&args[2])?);
    let calls = xs.iter().flat_map(|x| {
        ys.iter()
            .map(|y| Term::apps(args[0].clone(), [x.clone(), y.clone()]))
    });
    Ok(Term::List(calls.collect()))
}

pub(super) fn range(args: &[Term], _: &mut String) -> Result<Term, String> {
    match args {
        [Term::Lit(Lit::Int(from)), Term::Lit(Lit::Int(until))] => Ok(Term::List(
            (*from..*until).map(|x| Term::Lit(Lit::Int(x))).collect(),
        )),
        _ => Err(format!("{args:?}")),
    }
}
