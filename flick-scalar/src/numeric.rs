//! `Int` (`Int32`) arithmetic under the numeric policy
//! (`docs/backends/numeric-policy.md`): results wrap modulo 2^32, division
//! truncates toward zero, and division and remainder never trap.

/// `a + b`, wrapping.
#[inline]
#[must_use]
pub const fn int_add(a: i32, b: i32) -> i32 {
    a.wrapping_add(b)
}

/// `a - b`, wrapping.
#[inline]
#[must_use]
pub const fn int_sub(a: i32, b: i32) -> i32 {
    a.wrapping_sub(b)
}

/// `a * b`, wrapping.
#[inline]
#[must_use]
pub const fn int_mul(a: i32, b: i32) -> i32 {
    a.wrapping_mul(b)
}

/// `a / b`, truncated toward zero: `a / 0 = 0` and `MIN / -1 = MIN`.
#[inline]
#[must_use]
#[allow(clippy::cast_possible_truncation, reason = "`-MIN` wraps to `MIN`")]
pub const fn int_div(a: i32, b: i32) -> i32 {
    if b == 0 {
        0
    } else if b == -1 {
        // `a / -1` is `-a`, which wraps only for `MIN`; negating in `i64` never
        // overflows and needs no call, which keeps the body in Anneal's reach
        (0 - a as i64) as i32
    } else {
        a / b
    }
}

/// `a % b`, with the sign of `a`: `a % 0 = 0` and `a % -1 = 0`.
#[inline]
#[must_use]
pub const fn int_rem(a: i32, b: i32) -> i32 {
    if b == 0 || b == -1 { 0 } else { a % b }
}

#[cfg(test)]
mod tests {
    use super::{int_add, int_div, int_mul, int_rem, int_sub};

    #[test]
    fn wraps_and_never_traps() {
        assert_eq!(int_add(i32::MAX, 1), i32::MIN);
        assert_eq!(int_sub(i32::MIN, 1), i32::MAX);
        assert_eq!(int_mul(65_536, 65_536), 0);
        assert_eq!(int_div(7, 2), 3);
        assert_eq!(int_div(-7, 2), -3);
        assert_eq!(int_div(5, 0), 0);
        assert_eq!(int_div(i32::MIN, -1), i32::MIN);
        assert_eq!(int_div(5, -1), -5);
        assert_eq!(int_div(i32::MAX, -1), -i32::MAX);
        assert_eq!(int_rem(-7, 2), -1);
        assert_eq!(int_rem(7, -2), 1);
        assert_eq!(int_rem(5, 0), 0);
        assert_eq!(int_rem(i32::MIN, -1), 0);
    }
}
