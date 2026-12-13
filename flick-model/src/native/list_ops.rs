//! Strict list operations used when splitting and joining encoded fields.

use std::rc::Rc;

use super::{cond, list};
use crate::syntax::{Lit, Term};

pub(super) fn reverse(args: &[Term], _: &mut String) -> Result<Term, String> {
    Ok(Term::List(list(&args[0])?.iter().rev().cloned().collect()))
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
