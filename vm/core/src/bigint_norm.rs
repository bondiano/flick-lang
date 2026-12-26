//! `BigInt` lexical normalization and ordering shared by pattern matching and
//! standard-library numeric primitives.

use std::borrow::Cow;
use std::cmp::Ordering;

use crate::accounting::{Fuel, charge};
use crate::heap::Error;

/// Converts a checked radix literal without imposing a machine-word bound.
pub fn bigint_text(text: &str) -> Result<String, Error> {
    normalize_bigint(text, &mut |_| Ok(()))
}

/// Whether `text` is what [`bigint_text`] makes of it, found in one pass.
#[must_use]
pub fn is_plain(text: &str) -> bool {
    let digits = text.strip_prefix('-').unwrap_or(text);
    digits.bytes().all(|digit| digit.is_ascii_digit())
        && (text == "0" || !digits.is_empty() && !digits.starts_with('0'))
}

/// The work of [`normalize_bigint`] on a text that [`is_plain`].
#[must_use]
pub fn plain_work(text: &str) -> usize {
    let digits = text.strip_prefix('-').unwrap_or(text).len();
    (digits.saturating_mul(digits - 1) / 2)
        .saturating_add(3 * digits)
        .saturating_add(text.len())
}

/// [`bigint_text`], which most texts are already.
pub fn plain_text(text: &str) -> Result<Cow<'_, str>, Error> {
    if is_plain(text) {
        return Ok(text.into());
    }
    bigint_text(text).map(Cow::Owned)
}

/// Pattern literals use numerical equality, with every normalization step
/// charged before it runs (including the quadratic radix conversion).
pub fn bigint_pattern_eq(left: &str, right: &str, fuel: Fuel<'_>) -> Result<bool, Error> {
    let left = normalize_bigint(left, &mut |work| charge(fuel, work))?;
    let right = normalize_bigint(right, &mut |work| charge(fuel, work))?;
    charge(fuel, left.len().saturating_add(right.len()))?;
    Ok(left == right)
}

/// The canonical digits of a literal. `charge` is told of all work before it is done.
pub fn normalize_bigint(
    text: &str,
    charge: &mut dyn FnMut(usize) -> Result<(), Error>,
) -> Result<String, Error> {
    charge(text.len())?;
    let (negative, unsigned) = text
        .strip_prefix('-')
        .map_or((false, text), |value| (true, value));
    let (base, digits) = if let Some(digits) = unsigned
        .strip_prefix("0x")
        .or_else(|| unsigned.strip_prefix("0X"))
    {
        (16, digits)
    } else if let Some(digits) = unsigned
        .strip_prefix("0o")
        .or_else(|| unsigned.strip_prefix("0O"))
    {
        (8, digits)
    } else if let Some(digits) = unsigned
        .strip_prefix("0b")
        .or_else(|| unsigned.strip_prefix("0B"))
    {
        (2, digits)
    } else {
        (10, unsigned)
    };
    if digits.is_empty() {
        return Err(Error::InvalidBigInt(text.into()));
    }
    let mut decimal = vec![0_u32];
    for digit in digits.chars() {
        charge(1)?;
        let digit = digit
            .to_digit(base)
            .ok_or_else(|| Error::InvalidBigInt(text.into()))?;
        let mut carry = digit;
        charge(decimal.len())?;
        for place in &mut decimal {
            let next = *place * base + carry;
            *place = next % 10;
            carry = next / 10;
        }
        while carry != 0 {
            charge(1)?;
            decimal.push(carry % 10);
            carry /= 10;
        }
    }
    while decimal.len() > 1 && decimal.last() == Some(&0) {
        charge(1)?;
        decimal.pop();
    }
    charge(decimal.len())?;
    let mut result = String::new();
    if negative && decimal != [0] {
        result.push('-');
    }
    result.extend(
        decimal
            .into_iter()
            .rev()
            .map(|digit| char::from_digit(digit, 10).expect("decimal digit")),
    );
    Ok(result)
}

#[must_use]
pub fn bigint_order(left: &str, right: &str) -> Ordering {
    match (left.strip_prefix('-'), right.strip_prefix('-')) {
        (Some(a), Some(b)) => b.len().cmp(&a.len()).then_with(|| b.cmp(a)),
        (Some(_), None) => Ordering::Less,
        (None, Some(_)) => Ordering::Greater,
        (None, None) => left.len().cmp(&right.len()).then_with(|| left.cmp(right)),
    }
}

#[cfg(test)]
mod tests {
    use super::{bigint_text, is_plain, normalize_bigint, plain_work};

    #[test]
    fn the_work_of_a_plain_text_is_known() {
        let long = "9".repeat(300);
        for text in ["0", "7", "10", "-1", "-9007199254740993", "1000000", &long] {
            let mut work = 0;
            let counted = normalize_bigint(text, &mut |more| {
                work += more;
                Ok(())
            });
            assert_eq!(counted, bigint_text(text));
            assert!(is_plain(text), "{text}");
            assert_eq!(plain_work(text), work, "{text}");
        }
    }
}
