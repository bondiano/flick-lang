//! Canonical literal pattern keys for exhaustiveness and redundancy checks.

use crate::numeric;
use crate::syntax::literal;

/// Canonical pattern key for a numeric literal matching runtime pattern
/// equality: `-0.0` collapses to `0.0` (`SameValueZero` / IEEE-754 `==`), and
/// integer spellings matched against `Float`/`Float32` round to that target
/// precision before comparison.
pub(super) fn number_pattern_key(text: &str, negative: bool, num: Option<numeric::Num>) -> String {
    match literal::split_number_suffix(text).1.or(num) {
        Some(numeric::Num::Float32) => {
            let value = literal::float32_value(text).unwrap_or_default();
            let canonical = (if negative { -value } else { value }) + 0.0_f32;
            format!("{canonical}")
        }
        Some(numeric::Num::Float) => {
            let value = literal::number_value(text).unwrap_or_default();
            let canonical = (if negative { -value } else { value }) + 0.0_f64;
            format!("{canonical}")
        }
        _ => {
            if let Some(value) = numeric::integer_value(text) {
                format!("{}", if negative { -value } else { value })
            } else {
                let value = literal::number_value(text).unwrap_or_default();
                let canonical = (if negative { -value } else { value }) + 0.0_f64;
                format!("{canonical}")
            }
        }
    }
}

/// Canonical signed base-10 key for a `BigInt` pattern literal of arbitrary
/// precision, collapsing equivalent spellings (radices, underscores, leading
/// zeros, and `-0n`) while preserving exact values beyond 128 bits.
pub(super) fn bigint_pattern_key(text: &str, negative: bool) -> String {
    let digits = literal::bigint_digits(text);
    let Some(decimal) = literal::bigint_to_decimal(&digits) else {
        return if negative {
            format!("-{text}")
        } else {
            text.to_owned()
        };
    };
    if negative && decimal != "0" {
        format!("-{decimal}n")
    } else {
        format!("{decimal}n")
    }
}
