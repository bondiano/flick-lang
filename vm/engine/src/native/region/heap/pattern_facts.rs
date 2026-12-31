//! What is known about a pattern before it is tested.

use std::collections::BTreeMap;

use flick_core::ir::{Lit, Pat, Rep};

use super::bigs::is_number;
use super::patterns::constant;
use crate::opcode::{CompiledFunction, Instr};

/// Whether there is code for `pattern`.
pub(super) fn is_covered(pattern: &Pat) -> bool {
    is_tested(pattern) && names(pattern).is_some()
}

fn is_tested(pattern: &Pat) -> bool {
    match pattern {
        Pat::Wild | Pat::Bind(_) => true,
        Pat::As(inner, _) => is_tested(inner),
        Pat::Lit(Lit::BigInt(text)) => is_number(text),
        Pat::Lit(lit) => {
            matches!(lit, Lit::String(_) | Lit::Int64(_) | Lit::UInt64(_))
                || constant(lit).is_some()
        }
        Pat::Or(items) | Pat::Tuple(items) => items.iter().all(is_tested),
        Pat::List(items, rest) => {
            let is_whole = |rest: &Pat| matches!(rest, Pat::Wild | Pat::Bind(_));
            items.iter().all(is_tested) && rest.as_deref().is_none_or(is_whole)
        }
        Pat::Record(fields) => fields.iter().all(|(_, field)| is_tested(field)),
        Pat::Con(con, items) => {
            let fits = match con.rep {
                Rep::Tagged => items.len() == con.arity + con.dicts,
                Rep::Unboxed => con.arity == 1 && con.dicts == 0 && items.len() == 1,
                Rep::Literal(_) => items.is_empty(),
                Rep::Typeof(_) => false,
            };
            fits && items.iter().all(is_tested)
        }
    }
}

/// What a name stands for.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Bound {
    Value,
    /// The last items of a list.
    Rest,
}

/// The names `pattern` binds, in order; `None` when it binds one twice, or the
/// alternatives of a choice bind different ones.
pub(super) fn names(pattern: &Pat) -> Option<BTreeMap<&str, Bound>> {
    let mut found = BTreeMap::new();
    match pattern {
        Pat::Wild | Pat::Lit(_) => {}
        Pat::Bind(name) => {
            found.insert(name.as_str(), Bound::Value);
        }
        Pat::As(inner, name) => {
            found = names(inner)?;
            if found.insert(name, Bound::Value).is_some() {
                return None;
            }
        }
        Pat::Or(alternatives) => {
            let mut all = alternatives.iter().map(names);
            found = all.next()??;
            if !all.all(|other| other.as_ref() == Some(&found)) {
                return None;
            }
        }
        Pat::Tuple(items) | Pat::Con(_, items) => join_names(&mut found, items)?,
        Pat::Record(fields) => join_names(&mut found, fields.iter().map(|(_, field)| field))?,
        Pat::List(items, rest) => {
            join_names(&mut found, items)?;
            if let Some(Pat::Bind(name)) = rest.as_deref()
                && found.insert(name, Bound::Rest).is_some()
            {
                return None;
            }
        }
    }
    Some(found)
}

fn join_names<'p>(
    found: &mut BTreeMap<&'p str, Bound>,
    patterns: impl IntoIterator<Item = &'p Pat>,
) -> Option<()> {
    for pattern in patterns {
        for (name, bound) in names(pattern)? {
            if found.insert(name, bound).is_some() {
                return None;
            }
        }
    }
    Some(())
}

/// Whether a value that matches `pattern` has a list with items inside.
pub(super) fn finds_items(pattern: &Pat) -> bool {
    match pattern {
        Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => false,
        Pat::As(inner, _) => finds_items(inner),
        Pat::List(items, _) => !items.is_empty(),
        Pat::Or(items) | Pat::Tuple(items) | Pat::Con(_, items) => items.iter().any(finds_items),
        Pat::Record(fields) => fields.iter().any(|(_, field)| finds_items(field)),
    }
}

/// The numbers `function` needs locals for to run its tests.
pub(super) fn locals(function: &CompiledFunction) -> usize {
    let patterns = function
        .instructions
        .iter()
        .filter_map(|instr| match instr {
            Instr::Match { pattern, .. }
            | Instr::MatchFlag { pattern, .. }
            | Instr::MatchBranch { pattern, .. } => Some(&**pattern),
            _ => None,
        });
    patterns.map(most_locals).max().unwrap_or(0)
}

/// A local for each value inside, one more for an item of a list, and two for each
/// name.
fn most_locals(pattern: &Pat) -> usize {
    let inside = |patterns: &[Pat]| patterns.iter().map(|item| 1 + most_locals(item)).sum();
    match pattern {
        Pat::Wild | Pat::Lit(_) => 0,
        Pat::Bind(_) => 2,
        Pat::As(inner, _) => 2 + most_locals(inner),
        Pat::Or(items) | Pat::Tuple(items) | Pat::Con(_, items) => inside(items),
        Pat::List(items, rest) => {
            let rest = rest.as_deref().map_or(0, |rest| 1 + most_locals(rest));
            items.len() + inside(items) + rest
        }
        Pat::Record(fields) => fields.iter().map(|(_, field)| 1 + most_locals(field)).sum(),
    }
}

/// How many items of lists a test of `pattern` can read.
pub(super) fn read_items(pattern: &Pat) -> u32 {
    let inside = |patterns: &[Pat]| patterns.iter().map(read_items).sum();
    match pattern {
        Pat::Wild | Pat::Lit(_) | Pat::Bind(_) => 0,
        Pat::As(inner, _) => read_items(inner),
        Pat::Or(items) | Pat::Tuple(items) | Pat::Con(_, items) => inside(items),
        Pat::List(items, _) => (items.iter())
            .filter(|item| !matches!(item, Pat::Wild))
            .map(|item| 1 + read_items(item))
            .sum(),
        Pat::Record(fields) => fields.iter().map(|(_, field)| read_items(field)).sum(),
    }
}

#[cfg(test)]
mod tests {
    use super::super::bigs::makes_big;
    use super::*;

    /// A file can hold such code: the interpreter reports it, and native code
    /// has no answer to it.
    #[test]
    fn a_literal_that_is_no_number_is_left_to_the_interpreter() {
        for (text, is_number) in [("12", true), ("-0x1f", true), ("", false), ("b", false)] {
            let value = text.to_owned();
            assert_eq!(makes_big(&Instr::BigInt { dst: 0, value }), is_number);
            let pattern = Pat::Or(vec![Pat::Lit(Lit::BigInt(text.into()))]);
            assert_eq!(is_covered(&pattern), is_number, "{text}");
        }
    }
}
