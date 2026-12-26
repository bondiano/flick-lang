//! Closed-interval `i128` arithmetic and AST scans for `#2535` bounded `Int` loops.

use std::collections::BTreeSet;

use flick_ir::{Arith, BinOp, Lit, Num};

use super::loop_range::NoWrapFlags;
use super::{SpecExpr, SpecExprKind, SpecStmt};

pub(super) const I32_MIN: i128 = i32::MIN as i128;
pub(super) const I32_MAX: i128 = i32::MAX as i128;

/// Exact closed integer interval `[lo, hi]` evaluated in arbitrary-headroom `i128`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntInterval {
    pub lo: i128,
    pub hi: i128,
}

impl IntInterval {
    #[must_use]
    pub const fn exact(v: i32) -> Self {
        let w = v as i128;
        Self { lo: w, hi: w }
    }

    #[must_use]
    pub const fn range(lo: i128, hi: i128) -> Option<Self> {
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    #[must_use]
    pub const fn fits_i32(self) -> bool {
        self.lo >= I32_MIN && self.hi <= I32_MAX
    }

    #[must_use]
    pub const fn is_non_negative(self) -> bool {
        self.lo >= 0
    }

    #[must_use]
    pub const fn contains(self, other: Self) -> bool {
        other.lo >= self.lo && other.hi <= self.hi
    }

    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        let lo = if self.lo < other.lo {
            self.lo
        } else {
            other.lo
        };
        let hi = if self.hi > other.hi {
            self.hi
        } else {
            other.hi
        };
        Self { lo, hi }
    }

    #[must_use]
    pub fn checked_add(self, rhs: Self) -> Option<(Self, NoWrapFlags)> {
        let lo = self.lo.checked_add(rhs.lo)?;
        let hi = self.hi.checked_add(rhs.hi)?;
        let out = Self { lo, hi };
        if !out.fits_i32() {
            return None;
        }
        let nuw = self.is_non_negative() && rhs.is_non_negative();
        Some((out, NoWrapFlags { nsw: true, nuw }))
    }

    #[must_use]
    pub fn checked_sub(self, rhs: Self) -> Option<(Self, NoWrapFlags)> {
        let lo = self.lo.checked_sub(rhs.hi)?;
        let hi = self.hi.checked_sub(rhs.lo)?;
        let out = Self { lo, hi };
        if !out.fits_i32() {
            return None;
        }
        let nuw = self.is_non_negative() && rhs.is_non_negative() && out.is_non_negative();
        Some((out, NoWrapFlags { nsw: true, nuw }))
    }

    #[must_use]
    pub fn checked_mul(self, rhs: Self) -> Option<(Self, NoWrapFlags)> {
        let products = [
            self.lo.checked_mul(rhs.lo)?,
            self.lo.checked_mul(rhs.hi)?,
            self.hi.checked_mul(rhs.lo)?,
            self.hi.checked_mul(rhs.hi)?,
        ];
        let lo = *products.iter().min()?;
        let hi = *products.iter().max()?;
        let out = Self { lo, hi };
        if !out.fits_i32() {
            return None;
        }
        let nuw = self.is_non_negative() && rhs.is_non_negative();
        Some((out, NoWrapFlags { nsw: true, nuw }))
    }

    /// Soundness condition for replacing signed wrapping `%` with `urem`:
    /// `0 <= dividend <= i32::MAX` and constant divisor `0 < d <= i32::MAX`.
    #[must_use]
    pub const fn rem_unsigned_safe(self, rhs: Self) -> Option<Self> {
        if !self.is_non_negative() || !self.fits_i32() {
            return None;
        }
        if rhs.lo != rhs.hi || rhs.lo <= 0 || rhs.hi > I32_MAX {
            return None;
        }
        let d = rhs.lo;
        let max_rem = if self.hi < d - 1 { self.hi } else { d - 1 };
        Some(Self { lo: 0, hi: max_rem })
    }
}

pub(super) fn strip_wrappers(mut expr: &SpecExpr) -> &SpecExpr {
    loop {
        match &expr.kind {
            SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. }
            | SpecExprKind::Lift(inner, _) => expr = inner,
            _ => return expr,
        }
    }
}

pub(super) fn int_const(expr: &SpecExpr) -> Option<i32> {
    match &strip_wrappers(expr).kind {
        SpecExprKind::Lit(Lit::Int(k)) => Some(*k),
        _ => None,
    }
}

pub(super) fn collect_rem_candidates(body: &SpecExpr) -> Vec<(String, i32)> {
    let mut vars = BTreeSet::new();
    let mut divisors = BTreeSet::new();
    collect_assigns_and_rems(body, &mut vars, &mut divisors);
    let mut out = Vec::new();
    for v in vars {
        for &d in &divisors {
            out.push((v.clone(), d));
        }
    }
    out
}

fn collect_assigns_and_rems(
    expr: &SpecExpr,
    vars: &mut BTreeSet<String>,
    divisors: &mut BTreeSet<i32>,
) {
    match &expr.kind {
        SpecExprKind::Binary(BinOp::Arith(Arith::Rem, Num::Int), lhs, rhs) => {
            if let Some(d) = int_const(rhs)
                && d > 0
            {
                divisors.insert(d);
            }
            collect_assigns_and_rems(lhs, vars, divisors);
            collect_assigns_and_rems(rhs, vars, divisors);
        }
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        } => {
            collect_assigns_and_rems(l, vars, divisors);
            collect_assigns_and_rems(r, vars, divisors);
        }
        SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e) => collect_assigns_and_rems(e, vars, divisors),
        SpecExprKind::If(c, t, e) => {
            collect_assigns_and_rems(c, vars, divisors);
            collect_assigns_and_rems(t, vars, divisors);
            collect_assigns_and_rems(e, vars, divisors);
        }
        SpecExprKind::Block(stmts, tail) => {
            for s in stmts {
                match s {
                    SpecStmt::Assign(name, v) => {
                        vars.insert(name.clone());
                        collect_assigns_and_rems(v, vars, divisors);
                    }
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Expr(value)
                    | SpecStmt::Fun { value, .. } => {
                        collect_assigns_and_rems(value, vars, divisors);
                    }
                }
            }
            collect_assigns_and_rems(tail, vars, divisors);
        }
        _ => {}
    }
}

pub(super) fn expr_assigns_var(expr: &SpecExpr, target: &str) -> bool {
    match &expr.kind {
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        } => expr_assigns_var(l, target) || expr_assigns_var(r, target),
        SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e) => expr_assigns_var(e, target),
        SpecExprKind::If(c, t, e) => {
            expr_assigns_var(c, target)
                || expr_assigns_var(t, target)
                || expr_assigns_var(e, target)
        }
        SpecExprKind::Block(stmts, tail) => {
            stmts.iter().any(|s| match s {
                SpecStmt::Assign(name, v) => name == target || expr_assigns_var(v, target),
                SpecStmt::Let { value, .. }
                | SpecStmt::Var { value, .. }
                | SpecStmt::Expr(value)
                | SpecStmt::Fun { value, .. } => expr_assigns_var(value, target),
            }) || expr_assigns_var(tail, target)
        }
        SpecExprKind::Loop { condition, body } => {
            expr_assigns_var(condition, target) || expr_assigns_var(body, target)
        }
        _ => false,
    }
}

pub(super) fn count_expr_nodes(expr: &SpecExpr) -> usize {
    match &expr.kind {
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        } => 1 + count_expr_nodes(l) + count_expr_nodes(r),
        SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e) => 1 + count_expr_nodes(e),
        SpecExprKind::If(c, t, e) => {
            1 + count_expr_nodes(c) + count_expr_nodes(t) + count_expr_nodes(e)
        }
        SpecExprKind::Block(stmts, tail) => {
            let s_nodes: usize = stmts
                .iter()
                .map(|s| match s {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Expr(value)
                    | SpecStmt::Fun { value, .. } => 1 + count_expr_nodes(value),
                })
                .sum();
            1 + s_nodes + count_expr_nodes(tail)
        }
        SpecExprKind::Loop { condition, body } => {
            1 + count_expr_nodes(condition) + count_expr_nodes(body)
        }
        _ => 1,
    }
}
