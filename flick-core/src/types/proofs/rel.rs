//! Bounded difference-logic solver (`x - y <= c`) with verified signed 32-bit
//! `Int` arithmetic transfer rules (`docs/formal/refinements.md` §10, `#2761`).
//!
//! Variable `0` is the zero anchor `Z = 0`; every tracked `Int` value `x` has
//! an index `i >= 1` and starts within `[I32_MIN, I32_MAX]`. `dist[a][b] = Some(c)`
//! means `val(a) - val(b) <= c`. Every arithmetic transfer proves signed 32-bit
//! representability before asserting exact mathematical bounds so wrapping
//! expressions such as `(low + high) / 2` never discharge a proof.

use super::arith::exact_i32_from_bits;
use super::formula::{Literal, Value};
use super::interval::Op;

pub(super) const I32_MIN: i64 = i32::MIN as i64;
pub(super) const I32_MAX: i64 = i32::MAX as i64;

/// Maximum integer variables tracked in one relational query.
const MAX_VARS: usize = 64;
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
    /// `dist[a][b] = Some(c)` means `val(a) - val(b) <= c`.
    dist: Vec<Vec<Option<i64>>>,
    /// Verified non-wrapping exact differences `(d, b, a)` meaning `d == b - a`.
    exact_diffs: Vec<(usize, usize, usize)>,
    /// Primitive `Int` operations to propagate during closure.
    ops: Vec<RelOp>,
    /// Number of synthetic temporary variables created for intermediate AST nodes.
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
        Self {
            vars: Vec::new(),
            dist: vec![vec![Some(0)]],
            exact_diffs: Vec::new(),
            ops: Vec::new(),
            next_temp: 0,
            steps: 0,
            budget,
            exhausted: false,
            inconsistent: false,
        }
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
        match value {
            Value::Lit(Literal::Number(bits)) => {
                if let Some(k) = exact_i32_from_bits(*bits) {
                    let k = i64::from(k);
                    self.add_ge_const(idx, k);
                    self.add_le_const(idx, k);
                }
            }
            Value::Length(_, _) => {
                // Trusted length bridge (#2622): 0 <= length <= I32_MAX.
                self.add_ge_const(idx, 0);
                self.add_le_const(idx, I32_MAX);
            }
            _ => {
                self.add_ge_const(idx, I32_MIN);
                self.add_le_const(idx, I32_MAX);
            }
        }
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
        let new_len = self.vars.len() + 1;
        for row in &mut self.dist {
            row.push(None);
        }
        let mut row = vec![None; new_len];
        row[new_len - 1] = Some(0);
        self.dist.push(row);
        Some(new_len - 1)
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
        match self.dist[a][b] {
            Some(old) if old <= c => false,
            _ => {
                self.dist[a][b] = Some(c);
                true
            }
        }
    }

    pub(super) fn add_le_const(&mut self, x: usize, c: i64) -> bool {
        self.add_diff(x, 0, c)
    }

    pub(super) fn add_ge_const(&mut self, x: usize, c: i64) -> bool {
        c.checked_neg().is_some_and(|neg| self.add_diff(0, x, neg))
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
            // left < right  <=>  left - right <= -1
            self.add_diff(l, r, -1);
        } else {
            // !(left < right)  <=>  right <= left  <=>  right - left <= 0
            self.add_diff(r, l, 0);
        }
    }

    /// Runs bounded shortest-path closure alternating with arithmetic transfer rules.
    pub(super) fn close(&mut self) {
        for _ in 0..MAX_ROUNDS {
            self.floyd_warshall();
            if self.exhausted || self.inconsistent {
                return;
            }
            let mut changed = false;
            let op_count = self.ops.len();
            for i in 0..op_count {
                if self.steps >= self.budget {
                    self.exhausted = true;
                    return;
                }
                if self.inconsistent {
                    return;
                }
                self.steps += 1;
                let op = self.ops[i];
                changed |= self.apply_op(op);
            }
            if !changed {
                return;
            }
        }
        self.floyd_warshall();
    }

    fn floyd_warshall(&mut self) {
        let n = self.dist.len();
        for k in 0..n {
            for i in 0..n {
                let Some(dik) = self.dist[i][k] else {
                    continue;
                };
                for j in 0..n {
                    if self.steps >= self.budget {
                        self.exhausted = true;
                        return;
                    }
                    self.steps += 1;
                    let Some(dkj) = self.dist[k][j] else {
                        continue;
                    };
                    let Some(sum) = dik.checked_add(dkj) else {
                        continue;
                    };
                    self.add_diff(i, j, sum);
                    if self.inconsistent {
                        return;
                    }
                }
            }
        }
    }

    fn min_of(&self, x: usize) -> Option<i64> {
        self.dist[0][x].and_then(i64::checked_neg)
    }

    fn max_of(&self, x: usize) -> Option<i64> {
        self.dist[x][0]
    }

    fn apply_op(&mut self, op: RelOp) -> bool {
        match op {
            RelOp::Sub { dst, lhs, rhs } => self.apply_sub(dst, lhs, rhs),
            RelOp::DivConst { dst, lhs, divisor } => self.apply_div_const(dst, lhs, divisor),
            RelOp::Add { dst, lhs, rhs } => self.apply_add(dst, lhs, rhs),
        }
    }

    /// `dst = wrap32(b - a)`: exact when `I32_MIN <= b - a <= I32_MAX`.
    fn apply_sub(&mut self, dst: usize, b: usize, a: usize) -> bool {
        let lo_rel = self.dist[a][b].and_then(i64::checked_neg);
        let lo_iv = self
            .min_of(b)
            .and_then(|mb| self.max_of(a).and_then(|ma| mb.checked_sub(ma)));
        let hi_rel = self.dist[b][a];
        let hi_iv = self
            .max_of(b)
            .and_then(|mb| self.min_of(a).and_then(|ma| mb.checked_sub(ma)));
        let (Some(lo), Some(hi)) = (max_opt(lo_rel, lo_iv), min_opt(hi_rel, hi_iv)) else {
            return false;
        };
        if lo > hi {
            self.inconsistent = true;
            return false;
        }
        if lo < I32_MIN || hi > I32_MAX {
            return false;
        }
        let mut changed = false;
        changed |= self.add_ge_const(dst, lo);
        changed |= self.add_le_const(dst, hi);
        if !self.exact_diffs.contains(&(dst, b, a)) {
            self.exact_diffs.push((dst, b, a));
            changed = true;
        }
        if let (Some(a_lo), Some(a_hi)) = (self.min_of(a), self.max_of(a)) {
            if a_lo == a_hi {
                if let Some(neg_c) = a_lo.checked_neg() {
                    changed |= self.add_diff(dst, b, neg_c);
                }
                changed |= self.add_diff(b, dst, a_lo);
            } else {
                if a_lo >= 0
                    && let Some(neg) = a_lo.checked_neg()
                {
                    changed |= self.add_diff(dst, b, neg);
                }
                if a_hi <= 0 {
                    changed |= self.add_diff(b, dst, a_hi);
                }
            }
        }
        changed
    }

    /// `dst = safeDiv32(x, k)` for constant `k >= 1`: exact truncated division
    /// (`Int.tdiv`), monotone, and strictly shrinking on positive dividends when `k >= 2`.
    fn apply_div_const(&mut self, dst: usize, x: usize, k: i64) -> bool {
        if k < 1 {
            return false;
        }
        if let (Some(lo), Some(hi)) = (self.min_of(x), self.max_of(x))
            && lo > hi
        {
            self.inconsistent = true;
            return false;
        }
        let mut changed = false;
        if let Some(lo) = self.min_of(x) {
            changed |= self.add_ge_const(dst, lo / k);
        }
        if let Some(hi) = self.max_of(x) {
            changed |= self.add_le_const(dst, hi / k);
        }
        if k == 1 {
            changed |= self.add_diff(dst, x, 0);
            changed |= self.add_diff(x, dst, 0);
        } else if let Some(lo) = self.min_of(x)
            && lo >= 0
        {
            changed |= self.add_ge_const(dst, 0);
            if lo >= 1 {
                changed |= self.add_diff(dst, x, -1);
            } else {
                changed |= self.add_diff(dst, x, 0);
            }
        }
        changed
    }

    /// `dst = wrap32(a + b)`: proves representability via interval bounds or
    /// difference cancellation against a verified `d == hi - base`.
    fn apply_add(&mut self, dst: usize, a: usize, b: usize) -> bool {
        let mut changed = self.apply_add_interval(dst, a, b);
        changed |= self.apply_add_diff_bounded(dst, a, b);
        changed |= self.apply_add_diff_bounded(dst, b, a);
        changed
    }

    fn apply_add_interval(&mut self, dst: usize, a: usize, b: usize) -> bool {
        let (Some(a_lo), Some(a_hi), Some(b_lo), Some(b_hi)) = (
            self.min_of(a),
            self.max_of(a),
            self.min_of(b),
            self.max_of(b),
        ) else {
            return false;
        };
        if a_lo > a_hi || b_lo > b_hi {
            self.inconsistent = true;
            return false;
        }
        let (Some(lo), Some(hi)) = (a_lo.checked_add(b_lo), a_hi.checked_add(b_hi)) else {
            return false;
        };
        if lo < I32_MIN || hi > I32_MAX {
            return false;
        }
        let mut changed = false;
        changed |= self.add_ge_const(dst, lo);
        changed |= self.add_le_const(dst, hi);
        if b_lo == b_hi {
            changed |= self.add_diff(dst, a, b_lo);
            if let Some(neg) = b_lo.checked_neg() {
                changed |= self.add_diff(a, dst, neg);
            }
        } else {
            if let Some(neg) = b_lo.checked_neg() {
                changed |= self.add_diff(a, dst, neg);
            }
            changed |= self.add_diff(dst, a, b_hi);
        }
        if a_lo == a_hi {
            changed |= self.add_diff(dst, b, a_lo);
            if let Some(neg) = a_lo.checked_neg() {
                changed |= self.add_diff(b, dst, neg);
            }
        } else {
            if let Some(neg) = a_lo.checked_neg() {
                changed |= self.add_diff(b, dst, neg);
            }
            changed |= self.add_diff(dst, b, a_hi);
        }
        changed
    }

    /// Proves `dst = base + offset` is representable and bounded relative to `hi`
    /// when a verified difference `d == hi - base` exists and `offset - d <= c_hi`.
    fn apply_add_diff_bounded(&mut self, dst: usize, base: usize, offset: usize) -> bool {
        let mut changed = false;
        let diff_count = self.exact_diffs.len();
        for idx in 0..diff_count {
            let (d, hi, lo_var) = self.exact_diffs[idx];
            let same_base = base == lo_var
                || (self.dist[base][lo_var] == Some(0) && self.dist[lo_var][base] == Some(0));
            if !same_base {
                continue;
            }
            let Some(c_hi) = self.dist[offset][d] else {
                continue;
            };
            let Some(hi_max) = self.max_of(hi) else {
                continue;
            };
            let Some(upper) = hi_max.checked_add(c_hi) else {
                continue;
            };
            let lo1 = self
                .min_of(base)
                .and_then(|mb| self.min_of(offset).and_then(|mo| mb.checked_add(mo)));
            let lo2 = self.dist[d][offset]
                .and_then(|c_lo| self.min_of(hi).and_then(|mh| mh.checked_sub(c_lo)));
            let Some(lower) = max_opt(lo1, lo2) else {
                continue;
            };
            if lower > upper {
                self.inconsistent = true;
                return false;
            }
            if lower < I32_MIN || upper > I32_MAX {
                continue;
            }
            // `base + offset = hi + (offset - d)` fits signed 32-bit Int.
            changed |= self.add_ge_const(dst, lower);
            changed |= self.add_le_const(dst, upper);
            changed |= self.add_diff(dst, hi, c_hi);
            if let Some(c_lo) = self.dist[d][offset] {
                changed |= self.add_diff(hi, dst, c_lo);
            }
            if let Some(off_lo) = self.min_of(offset)
                && let Some(neg) = off_lo.checked_neg()
            {
                changed |= self.add_diff(base, dst, neg);
            }
            if let Some(off_hi) = self.max_of(offset) {
                changed |= self.add_diff(dst, base, off_hi);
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
        let lo = self.min_of(v);
        let hi = self.max_of(v);
        match op {
            Op::Ge => {
                if lo.is_some_and(|l| l >= c) {
                    Some(true)
                } else if hi.is_some_and(|h| h < c) {
                    Some(false)
                } else {
                    None
                }
            }
            Op::Gt => {
                if lo.is_some_and(|l| l > c) {
                    Some(true)
                } else if hi.is_some_and(|h| h <= c) {
                    Some(false)
                } else {
                    None
                }
            }
            Op::Le => {
                if hi.is_some_and(|h| h <= c) {
                    Some(true)
                } else if lo.is_some_and(|l| l > c) {
                    Some(false)
                } else {
                    None
                }
            }
            Op::Lt => {
                if hi.is_some_and(|h| h < c) {
                    Some(true)
                } else if lo.is_some_and(|l| l >= c) {
                    Some(false)
                } else {
                    None
                }
            }
        }
    }

    /// Decides `left < right` from the closed difference constraints.
    pub(super) fn decide_order(&self, left: &Value, right: &Value) -> Option<bool> {
        if self.inconsistent {
            return None;
        }
        let (l, r) = (self.lookup(left)?, self.lookup(right)?);
        if self.dist[l][r].is_some_and(|d| d <= -1) {
            Some(true)
        } else if self.dist[r][l].is_some_and(|d| d <= 0) {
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

fn max_opt(a: Option<i64>, b: Option<i64>) -> Option<i64> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.max(y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

fn min_opt(a: Option<i64>, b: Option<i64>) -> Option<i64> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.min(y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}
