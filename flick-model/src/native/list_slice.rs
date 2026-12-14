use std::rc::Rc;

use super::list;
use crate::syntax::{Lit, Term};

/// Half-open slice. Negative endpoints count from the end of the list.
pub(super) fn slice(args: &[Term], _: &mut String) -> Result<Term, String> {
    let [Term::Lit(Lit::Int(start)), Term::Lit(Lit::Int(end)), xs] = args else {
        return Err(format!("{args:?}"));
    };
    let values = list(xs)?;
    let bound = |i: i32| {
        let n = usize::try_from(i.unsigned_abs()).unwrap_or(usize::MAX);
        if i < 0 {
            values.len().saturating_sub(n)
        } else {
            n.min(values.len())
        }
    };
    let start = bound(*start);
    Ok(Term::List(Rc::from(&values[start..bound(*end).max(start)])))
}
