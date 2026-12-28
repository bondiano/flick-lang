//! Bounded difference-logic solver (`x - y <= c`) with verified signed 32-bit
//! `Int` arithmetic transfer rules (`docs/formal/refinements.md` §10, `#2761`).
//!
//! Variable `0` is the zero anchor `Z = 0`; every tracked `Int` value `x` has
//! an index `i >= 1` and starts within `[I32_MIN, I32_MAX]`. `dist[a * STRIDE + b] = c`
//! (`c < INF`) means `val(a) - val(b) <= c`. Every arithmetic transfer proves
//! signed 32-bit representability before asserting exact mathematical bounds so
//! wrapping expressions such as `(low + high) / 2` never discharge a proof.

use super::arith::exact_i32_from_bits;
use super::formula::{Literal, Value};
use super::interval::Op;

pub(super) const I32_MIN: i64 = i32::MIN as i64;
pub(super) const I32_MAX: i64 = i32::MAX as i64;

/// Maximum integer variables tracked in one relational query.
const MAX_VARS: usize = 64;
/// Fixed matrix row stride (`Z = 0` plus `MAX_VARS`).
const STRIDE: usize = MAX_VARS + 1;
/// Sentinel representing absence of a difference bound (`>> MAX_COEFF`).
const INF: i64 = 1 << 60;
/// Maximum alternating closure + transfer rounds.
const MAX_ROUNDS: usize = 8;
/// Maximum absolute difference weight retained in the matrix.
const MAX_COEFF: i64 = 4 * I32_MAX;
/// Default relaxation step budget per query.
pub(super) const DEFAULT_BUDGET: u32 = 10_000;

/// Flat three-address verified primitive `Int` operation over solver variables.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub(super) enum RelOp {
    Add {
        dst: usize,
        lhs: usize,
        rhs: usize,
    },
    Sub {
        dst: usize,
        lhs: usize,
        rhs: usize,
    },
    DivConst {
        dst: usize,
        lhs: usize,
        divisor: i64,
    },
}

/// Bounded difference-bound matrix over signed 32-bit `Int` values.
pub(super) struct RelDomain {
    /// Tracked values: `vars[k]` has matrix index `k + 1` (index `0` is `Z = 0`).
    vars: Vec<Value>,
    /// Flat row-major matrix of `STRIDE * STRIDE` entries (`INF` = unbounded).
    dist: Vec<i64>,
    /// Verified non-wrapping exact differences `(d, b, a)` meaning `d == b - a`.
    exact_diffs: Vec<(usize, usize, usize)>,
    /// Primitive `Int` operations to propagate during closure.
    ops: Vec<RelOp>,
    next_temp: u32,
    steps: u32,
    budget: u32,
    exhausted: bool,
    inconsistent: bool,
}

impl RelDomain {
    pub(super) fn new() -> Self {
        Self::with_budget(DEFAULT_BUDGET)
    }

    pub(super) fn with_budget(budget: u32) -> Self {
        let mut dist = vec![INF; STRIDE * STRIDE];
        dist[0] = 0;
        Self {
            vars: Vec::new(),
            dist,
            exact_diffs: Vec::new(),
            ops: Vec::new(),
            next_temp: 0,
            steps: 0,
            budget,
            exhausted: false,
            inconsistent: false,
        }
    }

    #[inline]
    fn get(&self, a: usize, b: usize) -> i64 {
        self.dist[a * STRIDE + b]
    }

    pub(super) fn var_count(&self) -> usize {
        self.vars.len()
    }

    pub(super) fn var_value(&self, idx: usize) -> &Value {
        &self.vars[idx]
    }

    /// Interns `value`, returning its matrix index `>= 1` if within `MAX_VARS`.
    pub(super) fn intern(&mut self, value: &Value) -> Option<usize> {
        if let Some(pos) = self.vars.iter().position(|v| v == value) {
            return Some(pos + 1);
        }
        let idx = self.alloc_var(value.clone())?;
        let (lo, hi) = match value {
            Value::Lit(Literal::Number(bits)) => {
                if let Some(k) = exact_i32_from_bits(*bits) {
                    (i64::from(k), i64::from(k))
                } else {
                    (I32_MIN, I32_MAX)
                }
            }
            // Trusted length bridge (#2622): 0 <= length <= I32_MAX.
            Value::Length(_, _) => (0, I32_MAX),
            _ => (I32_MIN, I32_MAX),
        };
        self.add_ge_const(idx, lo);
        self.add_le_const(idx, hi);
        Some(idx)
    }

    /// Interns a constant signed 32-bit literal.
    pub(super) fn intern_lit(&mut self, value: i32) -> Option<usize> {
        self.intern(&Value::Lit(Literal::Number(f64::from(value).to_bits())))
    }

    /// Allocates a fresh synthetic intermediate variable for a nested arithmetic node.
    pub(super) fn fresh_temp(&mut self) -> Option<usize> {
        let id = self.next_temp;
        self.next_temp = self.next_temp.saturating_add(1);
        let idx = self.alloc_var(Value::Once((u32::MAX, id)))?;
        self.add_ge_const(idx, I32_MIN);
        self.add_le_const(idx, I32_MAX);
        Some(idx)
    }

    fn alloc_var(&mut self, value: Value) -> Option<usize> {
        if self.vars.len() >= MAX_VARS {
            self.exhausted = true;
            return None;
        }
        self.vars.push(value);
        let idx = self.vars.len();
        self.dist[idx * STRIDE + idx] = 0;
        Some(idx)
    }

    pub(super) fn lookup(&self, value: &Value) -> Option<usize> {
        self.vars.iter().position(|v| v == value).map(|p| p + 1)
    }

    pub(super) fn add_op(&mut self, op: RelOp) {
        self.ops.push(op);
    }

    /// Learns that `a - b <= c`. Returns `true` if the constraint tightened.
    pub(super) fn add_diff(&mut self, a: usize, b: usize, c: i64) -> bool {
        if a == b {
            if c < 0 {
                self.inconsistent = true;
            }
            return false;
        }
        if c.abs() > MAX_COEFF {
            return false;
        }
        let slot = &mut self.dist[a * STRIDE + b];
        if *slot <= c {
            false
        } else {
            *slot = c;
            true
        }
    }

    pub(super) fn add_le_const(&mut self, x: usize, c: i64) -> bool {
        self.add_diff(x, 0, c)
    }

    pub(super) fn add_ge_const(&mut self, x: usize, c: i64) -> bool {
        self.add_diff(0, x, -c)
    }

    /// Learns `value op bound == result` for primitive `Int`.
    pub(super) fn learn_compare(&mut self, value: &Value, op: Op, bound: i32, result: bool) {
        let Some(v) = self.intern(value) else {
            return;
        };
        let c = i64::from(bound);
        match (op, result) {
            (Op::Ge, true) | (Op::Lt, false) => {
                self.add_ge_const(v, c);
            }
            (Op::Gt, true) | (Op::Le, false) => {
                self.add_ge_const(v, c + 1);
            }
            (Op::Le, true) | (Op::Gt, false) => {
                self.add_le_const(v, c);
            }
            (Op::Lt, true) | (Op::Ge, false) => {
                self.add_le_const(v, c - 1);
            }
        }
    }

    /// Learns `(left < right) == result` for primitive `Int`.
    pub(super) fn learn_order(&mut self, left: &Value, right: &Value, result: bool) {
        let (Some(l), Some(r)) = (self.intern(left), self.intern(right)) else {
            return;
        };
        if result {
            self.add_diff(l, r, -1);
        } else {
            self.add_diff(r, l, 0);
        }
    }

    /// Runs bounded shortest-path closure alternating with arithmetic transfer rules.
    #[inline(never)]
    pub(super) fn close(&mut self) {
        for _ in 0..MAX_ROUNDS {
            self.floyd_warshall();
            if self.exhausted || self.inconsistent {
                return;
            }
            let mut changed = false;
            for i in 0..self.ops.len() {
                if self.steps >= self.budget {
                    self.exhausted = true;
                    return;
                }
                if self.inconsistent {
                    return;
                }
                self.steps += 1;
                let op = self.ops[i];
                changed |= match op {
                    RelOp::Sub { dst, lhs, rhs } => self.apply_sub(dst, lhs, rhs),
                    RelOp::DivConst { dst, lhs, divisor } => {
                        self.apply_div_const(dst, lhs, divisor)
                    }
                    RelOp::Add { dst, lhs, rhs } => self.apply_add(dst, lhs, rhs),
                };
            }
            if !changed {
                return;
            }
        }
        self.floyd_warshall();
    }

    fn floyd_warshall(&mut self) {
        let n = self.vars.len() + 1;
        for k in 0..n {
            for i in 0..n {
                let dik = self.get(i, k);
                if dik >= INF {
                    continue;
                }
                for j in 0..n {
                    if self.steps >= self.budget {
                        self.exhausted = true;
                        return;
                    }
                    self.steps += 1;
                    let dkj = self.get(k, j);
                    if dkj < INF {
                        self.add_diff(i, j, dik + dkj);
                        if self.inconsistent {
                            return;
                        }
                    }
                }
            }
        }
    }

    fn min_of(&self, x: usize) -> i64 {
        let d = self.get(0, x);
        if d < INF { -d } else { -INF }
    }

    fn max_of(&self, x: usize) -> i64 {
        self.get(x, 0)
    }

    /// `dst = wrap32(b - a)`: exact when `I32_MIN <= b - a <= I32_MAX`.
    fn apply_sub(&mut self, dst: usize, b: usize, a: usize) -> bool {
        let (b_lo, b_hi, a_lo, a_hi) = (
            self.min_of(b),
            self.max_of(b),
            self.min_of(a),
            self.max_of(a),
        );
        let d_ab = self.get(a, b);
        let d_ba = self.get(b, a);
        let lo = if d_ab < INF {
            (-d_ab).max(b_lo - a_hi)
        } else {
            b_lo - a_hi
        };
        let hi = if d_ba < INF {
            d_ba.min(b_hi - a_lo)
        } else {
            b_hi - a_lo
        };
        if lo > hi {
            self.inconsistent = true;
            return false;
        }
        if lo < I32_MIN || hi > I32_MAX {
            return false;
        }
        let mut changed = self.add_ge_const(dst, lo) | self.add_le_const(dst, hi);
        if !self.exact_diffs.contains(&(dst, b, a)) {
            self.exact_diffs.push((dst, b, a));
            changed = true;
        }
        if a_lo == a_hi {
            changed |= self.add_diff(dst, b, -a_lo) | self.add_diff(b, dst, a_lo);
        } else {
            if a_lo >= 0 {
                changed |= self.add_diff(dst, b, -a_lo);
            }
            if a_hi <= 0 {
                changed |= self.add_diff(b, dst, a_hi);
            }
        }
        changed
    }

    /// `dst = safeDiv32(x, k)` for constant `k >= 1`.
    fn apply_div_const(&mut self, dst: usize, x: usize, k: i64) -> bool {
        if k < 1 {
            return false;
        }
        let (lo, hi) = (self.min_of(x), self.max_of(x));
        if lo > hi {
            self.inconsistent = true;
            return false;
        }
        let mut changed = self.add_ge_const(dst, lo / k) | self.add_le_const(dst, hi / k);
        if k == 1 {
            changed |= self.add_diff(dst, x, 0) | self.add_diff(x, dst, 0);
        } else if lo >= 0 {
            changed |=
                self.add_ge_const(dst, 0) | self.add_diff(dst, x, if lo >= 1 { -1 } else { 0 });
        }
        changed
    }

    /// `dst = wrap32(a + b)`: proves representability via interval bounds or
    /// difference cancellation against a verified `d == hi - base`.
    fn apply_add(&mut self, dst: usize, a: usize, b: usize) -> bool {
        self.apply_add_interval(dst, a, b)
            | self.apply_add_diff_bounded(dst, a, b)
            | self.apply_add_diff_bounded(dst, b, a)
    }

    fn apply_add_interval(&mut self, dst: usize, a: usize, b: usize) -> bool {
        let (a_lo, a_hi, b_lo, b_hi) = (
            self.min_of(a),
            self.max_of(a),
            self.min_of(b),
            self.max_of(b),
        );
        if a_lo > a_hi || b_lo > b_hi {
            self.inconsistent = true;
            return false;
        }
        let (lo, hi) = (a_lo + b_lo, a_hi + b_hi);
        if lo < I32_MIN || hi > I32_MAX {
            return false;
        }
        self.add_ge_const(dst, lo)
            | self.add_le_const(dst, hi)
            | self.add_diff(a, dst, -b_lo)
            | self.add_diff(dst, a, b_hi)
            | self.add_diff(b, dst, -a_lo)
            | self.add_diff(dst, b, a_hi)
    }

    /// Proves `dst = base + offset` is representable and bounded relative to `hi`
    /// when a verified difference `d == hi - base` exists and `offset - d <= c_hi`.
    fn apply_add_diff_bounded(&mut self, dst: usize, base: usize, offset: usize) -> bool {
        let mut changed = false;
        for idx in 0..self.exact_diffs.len() {
            let (d, hi, lo_var) = self.exact_diffs[idx];
            if base != lo_var && !(self.get(base, lo_var) == 0 && self.get(lo_var, base) == 0) {
                continue;
            }
            let c_hi = self.get(offset, d);
            if c_hi >= INF {
                continue;
            }
            let upper = self.max_of(hi) + c_hi;
            let lo1 = self.min_of(base) + self.min_of(offset);
            let c_lo = self.get(d, offset);
            let lower = if c_lo < INF {
                lo1.max(self.min_of(hi) - c_lo)
            } else {
                lo1
            };
            if lower > upper {
                self.inconsistent = true;
                return false;
            }
            if lower < I32_MIN || upper > I32_MAX {
                continue;
            }
            changed |= self.add_ge_const(dst, lower)
                | self.add_le_const(dst, upper)
                | self.add_diff(dst, hi, c_hi)
                | self.add_diff(base, dst, -self.min_of(offset))
                | self.add_diff(dst, base, self.max_of(offset));
            if c_lo < INF {
                changed |= self.add_diff(hi, dst, c_lo);
            }
        }
        changed
    }

    /// Decides `value op bound` from the closed difference constraints.
    pub(super) fn decide_compare(&self, value: &Value, op: Op, bound: i32) -> Option<bool> {
        if self.inconsistent {
            return None;
        }
        let v = self.lookup(value)?;
        let c = i64::from(bound);
        let (lo, hi) = (self.min_of(v), self.max_of(v));
        let (is_true, is_false) = match op {
            Op::Ge => (lo >= c, hi < c),
            Op::Gt => (lo > c, hi <= c),
            Op::Le => (hi <= c, lo > c),
            Op::Lt => (hi < c, lo >= c),
        };
        if is_true {
            Some(true)
        } else if is_false {
            Some(false)
        } else {
            None
        }
    }

    /// Decides `left < right` from the closed difference constraints.
    pub(super) fn decide_order(&self, left: &Value, right: &Value) -> Option<bool> {
        if self.inconsistent {
            return None;
        }
        let (l, r) = (self.lookup(left)?, self.lookup(right)?);
        if self.get(l, r) <= -1 {
            Some(true)
        } else if self.get(r, l) <= 0 {
            Some(false)
        } else {
            None
        }
    }

    #[cfg(test)]
    pub(super) fn is_exhausted(&self) -> bool {
        self.exhausted
    }
}
