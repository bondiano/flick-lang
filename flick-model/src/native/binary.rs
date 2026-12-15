//! Word operations and the immutable byte sequence used by binary codecs.

use std::rc::Rc;

use super::{data, list, prelude};
use crate::syntax::{Lit, Term};

fn binary(args: &[Term], f: fn(i32, i32) -> i32) -> Result<Term, String> {
    match args {
        [Term::Lit(Lit::Int(a)), Term::Lit(Lit::Int(b))] => Ok(Term::Lit(Lit::Int(f(*a, *b)))),
        _ => Err(format!("expected two Ints, got {args:?}")),
    }
}

pub(super) fn bit_and(args: &[Term], _: &mut String) -> Result<Term, String> {
    binary(args, |a, b| a & b)
}

pub(super) fn bit_or(args: &[Term], _: &mut String) -> Result<Term, String> {
    binary(args, |a, b| a | b)
}

pub(super) fn bit_xor(args: &[Term], _: &mut String) -> Result<Term, String> {
    binary(args, |a, b| a ^ b)
}

pub(super) fn bit_not(args: &[Term], _: &mut String) -> Result<Term, String> {
    match args {
        [Term::Lit(Lit::Int(a))] => Ok(Term::Lit(Lit::Int(!*a))),
        _ => Err(format!("expected one Int, got {args:?}")),
    }
}

pub(super) fn shift_left(args: &[Term], _: &mut String) -> Result<Term, String> {
    binary(args, |word, n| word.wrapping_shl(n.cast_unsigned()))
}

pub(super) fn shift_right(args: &[Term], _: &mut String) -> Result<Term, String> {
    binary(args, |word, n| word.wrapping_shr(n.cast_unsigned()))
}

pub(super) fn shift_right_unsigned(args: &[Term], _: &mut String) -> Result<Term, String> {
    binary(args, |word, n| {
        word.cast_unsigned()
            .wrapping_shr(n.cast_unsigned())
            .cast_signed()
    })
}

/// The model represents opaque `Bytes` by a validated immutable list of integers.
/// The public Flick wrapper maps the first invalid pair to `ByteOutOfRange`.
pub(super) fn bytes_from_list(args: &[Term], _: &mut String) -> Result<Term, String> {
    for (index, item) in list(&args[0])?.iter().enumerate() {
        let Term::Lit(Lit::Int(value)) = item else {
            return Err(format!("expected a byte value, got {item:?}"));
        };
        if u8::try_from(*value).is_err() {
            let index = i32::try_from(index).map_err(|e| e.to_string())?;
            let pair = Term::Tuple(Rc::from([Term::Lit(Lit::Int(index)), item.clone()]));
            return Ok(data(prelude("Result", "Err", 1), vec![pair]));
        }
    }
    Ok(data(prelude("Result", "Ok", 1), vec![args[0].clone()]))
}

pub(super) fn bytes_to_list(args: &[Term], _: &mut String) -> Result<Term, String> {
    list(&args[0])?;
    Ok(args[0].clone())
}

#[cfg(test)]
mod tests {
    use super::{Lit, Rc, Term, bytes_from_list, shift_left, shift_right_unsigned};
    use crate::native::of;

    fn int(n: i32) -> Term {
        Term::Lit(Lit::Int(n))
    }

    #[test]
    fn bytes_reject_the_first_out_of_range_value() {
        let bytes = Term::List(Rc::from([int(0), int(255), int(-1), int(256)]));
        let result = bytes_from_list(&[bytes], &mut String::new()).expect("validated bytes");
        assert!(matches!(of(&result, "Err"), Some([Term::Tuple(pair)])
            if matches!(pair.as_ref(), [Term::Lit(Lit::Int(2)), Term::Lit(Lit::Int(-1))])));
    }

    #[test]
    fn shifts_mask_the_count_and_zero_fill_from_the_left() {
        let mut output = String::new();
        assert!(matches!(
            shift_left(&[int(1), int(-1)], &mut output),
            Ok(Term::Lit(Lit::Int(i32::MIN)))
        ));
        assert!(matches!(
            shift_right_unsigned(&[int(-1), int(33)], &mut output),
            Ok(Term::Lit(Lit::Int(i32::MAX)))
        ));
    }
}
