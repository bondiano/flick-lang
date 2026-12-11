//! `List.initialize`, which has no Flick body.

use crate::syntax::{Lit, Term};

/// `f 0`, …, `f (n - 1)`, evaluated in order; none for `n` below 1.
pub(super) fn initialize(args: &[Term], _: &mut String) -> Result<Term, String> {
    let n = match &args[0] {
        Term::Lit(Lit::Int(n)) => usize::try_from(*n).unwrap_or(0),
        other => return Err(format!("not a length: {other:?}")),
    };
    let calls = (0..n).map(|i| {
        let i = i32::try_from(i).map_err(|e| e.to_string())?;
        Ok(Term::app(args[1].clone(), Term::Lit(Lit::Int(i))))
    });
    Ok(Term::List(calls.collect::<Result<_, String>>()?))
}
