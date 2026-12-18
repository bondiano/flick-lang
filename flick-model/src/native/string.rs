//! String foreign bindings for the reference model (UTF-16 code unit
//! semantics matching JS, Go, and the VM).

use crate::syntax::{Lit, Term};

use super::{data, prelude};

/// `text.includes(part)`, called `includes part text`.
pub(super) fn includes(args: &[Term], _: &mut String) -> Result<Term, String> {
    match args {
        [Term::Lit(Lit::String(part)), Term::Lit(Lit::String(text))] => {
            Ok(Term::bool(text.contains(&**part)))
        }
        _ => Err(format!("{args:?}")),
    }
}

/// `text.startsWith(prefix)`, called `startsWith prefix text`.
pub(super) fn starts_with(args: &[Term], _: &mut String) -> Result<Term, String> {
    match args {
        [Term::Lit(Lit::String(prefix)), Term::Lit(Lit::String(text))] => {
            Ok(Term::bool(text.starts_with(&**prefix)))
        }
        _ => Err(format!("{args:?}")),
    }
}

/// UTF-16 code unit count (`String.length`).
pub(super) fn length(args: &[Term], _: &mut String) -> Result<Term, String> {
    match args {
        [Term::Lit(Lit::String(s))] => {
            let count = s.encode_utf16().fold(0_i32, |n, _| n.wrapping_add(1));
            Ok(Term::Lit(Lit::Int(count)))
        }
        _ => Err(format!("{args:?}")),
    }
}

/// UTF-16 code unit at `index` (`String.char_code_at`).
pub(super) fn char_code_at(args: &[Term], _: &mut String) -> Result<Term, String> {
    match args {
        [Term::Lit(Lit::Int(index)), Term::Lit(Lit::String(s))] => {
            let unit = usize::try_from(*index)
                .ok()
                .and_then(|i| s.encode_utf16().nth(i));
            Ok(match unit {
                Some(c) => data(
                    prelude("Option", "Some", 1),
                    vec![Term::Lit(Lit::Int(i32::from(c)))],
                ),
                None => data(prelude("Option", "None", 0), Vec::new()),
            })
        }
        _ => Err(format!("{args:?}")),
    }
}
