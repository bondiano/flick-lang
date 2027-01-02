//! How the names and the numbers of the IR are written: a backend prints them as
//! they are, so another character in one would be code.

/// Whether `name` has only letters, digits, `_` and `$`, and no digit first.
pub fn is_name(name: &str) -> bool {
    let plain = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '$');
    !name.starts_with(|c: char| c.is_ascii_digit()) && !name.is_empty() && name.chars().all(plain)
}

/// Whether `digits` is the text of a [`Lit::BigInt`](crate::Lit). `007` is none,
/// as in a source and in JavaScript.
pub fn is_big_integer(digits: &str) -> bool {
    let digits = digits.strip_prefix('-').unwrap_or(digits);
    let prefixes = [("0x", 16), ("0o", 8), ("0b", 2)];
    let (radix, digits) = (prefixes.into_iter())
        .find_map(|(prefix, radix)| Some((radix, digits.strip_prefix(prefix)?)))
        .unwrap_or((10, digits));
    let leading = radix == 10 && digits.len() > 1 && digits.starts_with('0');
    !digits.is_empty() && !leading && digits.chars().all(|c| c.is_digit(radix))
}

#[cfg(test)]
mod tests {
    use super::{is_big_integer, is_name};

    #[test]
    fn nothing_but_a_name_or_a_number_is_one() {
        for name in ["x", "_", "$q0", "seen$1", "Red", "a1"] {
            assert!(is_name(name), "{name}");
        }
        for name in ["", "1a", "a b", "a-b", "é", "x = 1, y", "a\n"] {
            assert!(!is_name(name), "{name}");
        }
        for digits in ["0", "-12", "0x00Ff", "-0b10", "0o17"] {
            assert!(is_big_integer(digits), "{digits}");
        }
        for digits in [
            "", "-", "--1", "+1", "007", "-00", "1_0", "0x", "0b2", "0o8", "1n, 2", "x",
        ] {
            assert!(!is_big_integer(digits), "{digits}");
        }
    }
}
