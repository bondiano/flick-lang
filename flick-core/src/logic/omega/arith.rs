//! Checked integer arithmetic helpers for the Omega test search.

use super::Linear;

/// `f` at the values `m`, without its `x` term; a free variable is zero.
pub(super) fn eval_without(f: &Linear, x: usize, m: &[Option<i128>]) -> Option<i128> {
    let mut sum = f.constant;
    for (y, a) in &f.coeffs {
        if *y != x {
            let v = m.get(*y).copied().flatten().unwrap_or(0);
            sum = sum.checked_add(a.checked_mul(v)?)?;
        }
    }
    Some(sum)
}

/// `a` modulo `m`, in `[-floor(m/2), floor((m-1)/2)]`, without intermediate
/// overflow for any `a: i128` and `m > 0`.
pub(super) fn mod_hat(a: i128, m: i128) -> i128 {
    debug_assert!(m > 0);
    let r = a.rem_euclid(m);
    if r >= m - r { r - m } else { r }
}

/// Dark-shadow reach `ceil((a - 1) * (b - 1) / b) - 1`, or `None` on overflow.
pub(super) fn dark_shadow_reach(a: i128, b: i128) -> Option<i128> {
    let prod = (a - 1).checked_mul(b - 1)?;
    prod.checked_add(b - 1)?.div_euclid(b).checked_sub(1)
}
