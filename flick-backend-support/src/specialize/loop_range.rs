//! Bounded `Int` loop invariant proof for safe unsigned remainder (`urem`) and
//! individually justified LLVM no-wrap flags (`#2535`).
//!
//! Proves inductive closed intervals `[lo, hi]` over exact `i128` arithmetic on
//! specialized IR (`SpecExpr`), including closed pure scalar inline effect arms.
//! Any overflow, negative dividend, unknown/non-positive divisor, broken branch
//! bound, or excessive loop body size fails closed (`None`).
//!
//! Contiguous dense collection loop bounds, aliasing, alignment, and SIMD
//! vectorization proofs extend this loop-proof layer in [`super::dense_loop`] (`#2562`).

use std::collections::{BTreeMap, BTreeSet};
use std::ptr;

use flick_ir::{Arith, BinOp, Lit, Num};

pub use super::loop_range_interval::IntInterval;
use super::loop_range_interval::{
    I32_MAX, I32_MIN, collect_rem_candidates, count_expr_nodes, expr_assigns_var, int_const,
    strip_wrappers,
};
pub use super::loop_range_tail::prove_self_tail_invariant;
use super::{SpecExpr, SpecExprKind, SpecPat, SpecStmt};

/// Upper bound on AST nodes in a specialized loop body to prevent unbounded code growth.
pub const MAX_SPECIALIZE_LOOP_NODES: usize = 64;

/// Separately justified LLVM no-wrap flags for a single 32-bit arithmetic node.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NoWrapFlags {
    pub nsw: bool,
    pub nuw: bool,
}

/// Active pure inline effect arm supplied by the caller (`effect.op(param) -> body`).
#[derive(Debug, Clone, Copy)]
pub struct InlineOpBody<'a> {
    pub param: &'a str,
    pub body: &'a SpecExpr,
}

/// Verified inductive loop range invariant and exact per-node proof certificates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoopRangeProof {
    /// Mutable `Int` loop state variable guarded once before entering the loop.
    pub var_name: String,
    /// Proven inductive invariant `0 <= var_name <= hi` (`hi < i32::MAX`).
    pub invariant: IntInterval,
    /// `SpecExpr` pointer IDs of signed `Int` remainder nodes proven equivalent to `urem`.
    pub urem_nodes: BTreeSet<usize>,
    /// `SpecExpr` pointer IDs of `Add`/`Sub`/`Mul` nodes with individually justified flags.
    pub no_wrap_nodes: BTreeMap<usize, NoWrapFlags>,
    /// AST node count of the proven loop body (always `<= MAX_SPECIALIZE_LOOP_NODES`).
    pub body_nodes: usize,
}

/// Attempts to prove a bounded non-negative `Int` loop invariant for `while cond do body`.
///
/// Returns `Some(proof)` only when a single entry check `invariant.lo <= var <= invariant.hi`
/// inductively preserves `invariant` across every loop iteration without signed overflow,
/// negative dividends, or unknown/zero divisors, and authorizes at least one `urem`.
#[must_use]
pub fn prove_while_loop_invariant(
    cond: &SpecExpr,
    body: &SpecExpr,
    inline_arms: &BTreeMap<(String, String), InlineOpBody<'_>>,
) -> Option<LoopRangeProof> {
    let body_nodes = count_expr_nodes(body);
    if body_nodes > MAX_SPECIALIZE_LOOP_NODES {
        return None;
    }

    let candidates = collect_rem_candidates(body);
    for (var_name, divisor) in candidates {
        if expr_assigns_var(cond, &var_name) {
            continue;
        }
        let invariant = IntInterval::range(0, i128::from(divisor) - 1)?;
        if let Some(proof) = verify_candidate(body, &var_name, invariant, inline_arms, body_nodes) {
            return Some(proof);
        }
    }
    None
}

fn verify_candidate(
    body: &SpecExpr,
    var_name: &str,
    invariant: IntInterval,
    inline_arms: &BTreeMap<(String, String), InlineOpBody<'_>>,
    body_nodes: usize,
) -> Option<LoopRangeProof> {
    let mut ctx = ProofCtx {
        target_var: var_name,
        invariant,
        inline_arms,
        var_env: BTreeMap::from([(var_name.to_owned(), invariant)]),
        local_env: BTreeMap::new(),
        urem_nodes: BTreeSet::new(),
        no_wrap_nodes: BTreeMap::new(),
        target_updates: 0,
    };
    ctx.check_loop_body(body)?;
    if ctx.target_updates == 0 || ctx.urem_nodes.is_empty() {
        return None;
    }
    Some(LoopRangeProof {
        var_name: var_name.to_owned(),
        invariant,
        urem_nodes: ctx.urem_nodes,
        no_wrap_nodes: ctx.no_wrap_nodes,
        body_nodes,
    })
}

pub(super) struct ProofCtx<'a> {
    pub(super) target_var: &'a str,
    pub(super) invariant: IntInterval,
    inline_arms: &'a BTreeMap<(String, String), InlineOpBody<'a>>,
    var_env: BTreeMap<String, IntInterval>,
    pub(super) local_env: BTreeMap<String, IntInterval>,
    pub(super) urem_nodes: BTreeSet<usize>,
    pub(super) no_wrap_nodes: BTreeMap<usize, NoWrapFlags>,
    pub(super) target_updates: usize,
}

impl<'a> ProofCtx<'a> {
    pub(super) fn new_local(
        target_var: &'a str,
        invariant: IntInterval,
        inline_arms: &'a BTreeMap<(String, String), InlineOpBody<'a>>,
    ) -> Self {
        Self {
            target_var,
            invariant,
            inline_arms,
            var_env: BTreeMap::new(),
            local_env: BTreeMap::from([(target_var.to_owned(), invariant)]),
            urem_nodes: BTreeSet::new(),
            no_wrap_nodes: BTreeMap::new(),
            target_updates: 0,
        }
    }

    fn check_loop_body(&mut self, expr: &SpecExpr) -> Option<()> {
        if let SpecExprKind::Block(stmts, tail) = &expr.kind {
            for stmt in stmts {
                self.check_stmt(stmt)?;
            }
            if expr_assigns_var(tail, self.target_var) {
                return None;
            }
            Some(())
        } else if expr_assigns_var(expr, self.target_var) {
            None
        } else {
            Some(())
        }
    }

    fn check_stmt(&mut self, stmt: &SpecStmt) -> Option<()> {
        match stmt {
            SpecStmt::Let {
                pat: SpecPat::Bind(name),
                value,
                ..
            } => {
                if expr_assigns_var(value, self.target_var) {
                    return None;
                }
                let mut temp_urem = BTreeSet::new();
                let mut temp_nw = BTreeMap::new();
                if let Some(iv) = self.eval_expr(value, &mut temp_urem, &mut temp_nw) {
                    self.urem_nodes.extend(temp_urem);
                    self.no_wrap_nodes.extend(temp_nw);
                    self.local_env.insert(name.clone(), iv);
                } else {
                    self.local_env.remove(name);
                }
                Some(())
            }
            SpecStmt::Assign(name, value) if name == self.target_var => {
                if expr_assigns_var(value, self.target_var) {
                    return None;
                }
                let mut temp_urem = BTreeSet::new();
                let mut temp_nw = BTreeMap::new();
                let out = self.eval_expr(value, &mut temp_urem, &mut temp_nw)?;
                if !self.invariant.contains(out) {
                    return None;
                }
                self.urem_nodes.extend(temp_urem);
                self.no_wrap_nodes.extend(temp_nw);
                self.var_env.insert(name.clone(), out);
                self.target_updates += 1;
                Some(())
            }
            SpecStmt::Assign(name, value) => {
                if expr_assigns_var(value, self.target_var) {
                    return None;
                }
                self.var_env.remove(name);
                Some(())
            }
            SpecStmt::Expr(value)
            | SpecStmt::Var { value, .. }
            | SpecStmt::Fun { value, .. }
            | SpecStmt::Let { value, .. } => {
                if expr_assigns_var(value, self.target_var) {
                    return None;
                }
                Some(())
            }
        }
    }

    pub(super) fn eval_expr(
        &self,
        expr: &SpecExpr,
        urem_out: &mut BTreeSet<usize>,
        nw_out: &mut BTreeMap<usize, NoWrapFlags>,
    ) -> Option<IntInterval> {
        let node_id = ptr::from_ref(expr) as usize;
        match &expr.kind {
            SpecExprKind::Lit(Lit::Int(n)) => Some(IntInterval::exact(*n)),
            SpecExprKind::Local(name) => self.local_env.get(name).copied(),
            SpecExprKind::Var(name) => self.var_env.get(name).copied(),
            SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. }
            | SpecExprKind::Lift(inner, _) => self.eval_expr(inner, urem_out, nw_out),
            SpecExprKind::Binary(BinOp::Arith(arith, Num::Int), lhs, rhs) => {
                let l = self.eval_expr(lhs, urem_out, nw_out)?;
                let r = self.eval_expr(rhs, urem_out, nw_out)?;
                match arith {
                    Arith::Add => {
                        let (out, flags) = l.checked_add(r)?;
                        nw_out.insert(node_id, flags);
                        Some(out)
                    }
                    Arith::Sub => {
                        let (out, flags) = l.checked_sub(r)?;
                        nw_out.insert(node_id, flags);
                        Some(out)
                    }
                    Arith::Mul => {
                        let (out, flags) = l.checked_mul(r)?;
                        nw_out.insert(node_id, flags);
                        Some(out)
                    }
                    Arith::Rem => {
                        let out = l.rem_unsigned_safe(r)?;
                        urem_out.insert(node_id);
                        Some(out)
                    }
                    Arith::Div | Arith::Pow => None,
                }
            }
            SpecExprKind::If(cond, then_br, else_br) => {
                let (then_ref, else_ref) = extract_branch_refinement(cond);
                let mut then_ctx = self.clone_envs();
                let mut else_ctx = self.clone_envs();
                let then_live = apply_refinement(&mut then_ctx, then_ref);
                let else_live = apply_refinement(&mut else_ctx, else_ref);

                let t_iv = if then_live {
                    Some(then_ctx.eval_expr(then_br, urem_out, nw_out)?)
                } else {
                    None
                };
                let e_iv = if else_live {
                    Some(else_ctx.eval_expr(else_br, urem_out, nw_out)?)
                } else {
                    None
                };
                match (t_iv, e_iv) {
                    (Some(a), Some(b)) => Some(a.join(b)),
                    (Some(a), None) | (None, Some(a)) => Some(a),
                    (None, None) => None,
                }
            }
            SpecExprKind::App {
                func,
                arg,
                arg_first: false,
                ..
            } => {
                let SpecExprKind::Perform { effect, op, .. } = &strip_wrappers(func).kind else {
                    return None;
                };
                let arm = self.inline_arms.get(&(effect.clone(), op.clone()))?;
                let arg_iv = self.eval_expr(arg, urem_out, nw_out)?;
                let mut arm_ctx = self.clone_envs();
                arm_ctx.local_env.insert(arm.param.to_owned(), arg_iv);
                arm_ctx.eval_expr(arm.body, urem_out, nw_out)
            }
            SpecExprKind::Block(stmts, tail) => {
                let mut sub = self.clone_envs();
                for s in stmts {
                    if let SpecStmt::Let {
                        pat: SpecPat::Bind(name),
                        value,
                        ..
                    } = s
                    {
                        if let Some(iv) = sub.eval_expr(value, urem_out, nw_out) {
                            sub.local_env.insert(name.clone(), iv);
                        } else {
                            sub.local_env.remove(name);
                        }
                    } else {
                        return None;
                    }
                }
                sub.eval_expr(tail, urem_out, nw_out)
            }
            _ => None,
        }
    }

    pub(super) fn clone_envs(&self) -> Self {
        Self {
            target_var: self.target_var,
            invariant: self.invariant,
            inline_arms: self.inline_arms,
            var_env: self.var_env.clone(),
            local_env: self.local_env.clone(),
            urem_nodes: BTreeSet::new(),
            no_wrap_nodes: BTreeMap::new(),
            target_updates: self.target_updates,
        }
    }
}

#[derive(Debug, Clone)]
enum BinderRef {
    Local(String),
    Var(String),
}

#[derive(Debug, Clone)]
pub(super) struct Refinement {
    binder: BinderRef,
    lo: i128,
    hi: i128,
}

pub(super) fn extract_branch_refinement(
    cond: &SpecExpr,
) -> (Option<Refinement>, Option<Refinement>) {
    let SpecExprKind::Binary(op, lhs, rhs) = &strip_wrappers(cond).kind else {
        return (None, None);
    };
    let (binder, c, norm_op) = if let (Some(b), Some(k)) = (binder_of(lhs), int_const(rhs)) {
        (b, i128::from(k), *op)
    } else if let (Some(k), Some(b)) = (int_const(lhs), binder_of(rhs)) {
        let flipped = match op {
            BinOp::Lt => BinOp::Gt,
            BinOp::Le => BinOp::Ge,
            BinOp::Gt => BinOp::Lt,
            BinOp::Ge => BinOp::Le,
            BinOp::Eq => BinOp::Eq,
            BinOp::NotEq => BinOp::NotEq,
            _ => return (None, None),
        };
        (b, i128::from(k), flipped)
    } else {
        return (None, None);
    };

    let mk = |lo, hi| Refinement {
        binder: binder.clone(),
        lo,
        hi,
    };
    match norm_op {
        BinOp::Lt => (Some(mk(I32_MIN, c - 1)), Some(mk(c, I32_MAX))),
        BinOp::Le => (Some(mk(I32_MIN, c)), Some(mk(c + 1, I32_MAX))),
        BinOp::Gt => (Some(mk(c + 1, I32_MAX)), Some(mk(I32_MIN, c))),
        BinOp::Ge => (Some(mk(c, I32_MAX)), Some(mk(I32_MIN, c - 1))),
        BinOp::Eq => (Some(mk(c, c)), None),
        BinOp::NotEq => (None, Some(mk(c, c))),
        _ => (None, None),
    }
}

pub(super) fn apply_refinement(ctx: &mut ProofCtx<'_>, r: Option<Refinement>) -> bool {
    let Some(r) = r else {
        return true;
    };
    let map = match &r.binder {
        BinderRef::Local(_) => &mut ctx.local_env,
        BinderRef::Var(_) => &mut ctx.var_env,
    };
    let name = match &r.binder {
        BinderRef::Local(n) | BinderRef::Var(n) => n,
    };
    let Some(cur) = map.get(name).copied() else {
        return true;
    };
    let lo = cur.lo.max(r.lo);
    let hi = cur.hi.min(r.hi);
    if lo > hi {
        return false;
    }
    map.insert(name.clone(), IntInterval { lo, hi });
    true
}

fn binder_of(expr: &SpecExpr) -> Option<BinderRef> {
    match &strip_wrappers(expr).kind {
        SpecExprKind::Local(n) => Some(BinderRef::Local(n.clone())),
        SpecExprKind::Var(n) => Some(BinderRef::Var(n.clone())),
        _ => None,
    }
}
