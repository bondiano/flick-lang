//! Single-guard bounded `Int` loop emission for `#2535`.
//!
//! When `prove_while_loop_invariant` proves an inductive `0 <= x <= hi` range
//! over the actual loop bindings and active inline handler arms, emits a single
//! entry check selecting between:
//! 1. a specialized fast loop using proven non-trapping `urem` and justified `nsw`/`nuw`, and
//! 2. a reachable signed wrapping fallback loop preserving full Flick numeric semantics.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::arena_infer::FnArenaPlan;
use flick_backend_support::specialize::loop_range::{
    InlineOpBody, LoopRangeProof, prove_self_tail_invariant, prove_while_loop_invariant,
};
use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecPat, SpecStmt, SpecializedDef, SymbolId,
};

/// Returns `true` if `expr` contains a `LoopExit` (`break`/`continue`), which needs
/// the full `ControlLoop` jump table rather than a simple range-guarded `while`.
pub(super) fn expr_has_loop_exit(expr: &SpecExpr) -> bool {
    match &expr.kind {
        SpecExprKind::LoopExit { .. } => true,
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        } => expr_has_loop_exit(l) || expr_has_loop_exit(r),
        SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e) => expr_has_loop_exit(e),
        SpecExprKind::If(c, t, e) => {
            expr_has_loop_exit(c) || expr_has_loop_exit(t) || expr_has_loop_exit(e)
        }
        SpecExprKind::Block(stmts, tail) => {
            stmts.iter().any(|s| match s {
                SpecStmt::Let { value, .. }
                | SpecStmt::Var { value, .. }
                | SpecStmt::Assign(_, value)
                | SpecStmt::Expr(value)
                | SpecStmt::Fun { value, .. } => expr_has_loop_exit(value),
            }) || expr_has_loop_exit(tail)
        }
        SpecExprKind::Match(scrut, arms) => {
            expr_has_loop_exit(scrut)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_has_loop_exit) || expr_has_loop_exit(&a.body)
                })
        }
        SpecExprKind::Loop { condition, body } => {
            expr_has_loop_exit(condition) || expr_has_loop_exit(body)
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => condition.as_ref().is_some_and(|c| expr_has_loop_exit(c)) || expr_has_loop_exit(body),
        _ => false,
    }
}

use super::CodegenError;
use super::expr::{FnLower, TailContext};
use super::expr_pat_bind::bind_def_params;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::tail_trampoline::FnSig;
use super::types::LlvmType;

impl FnLower<'_> {
    /// Tries `#2535` bounded-`Int` range specialization first (when no `LoopExit` exists),
    /// then `#2562` dense collection SIMD loop lowering.
    pub(super) fn try_lower_specialized_while(
        &mut self,
        cond: &SpecExpr,
        body: &SpecExpr,
        loop_id: Option<&str>,
        loop_live: &BTreeSet<String>,
        loop_arena: Option<&str>,
    ) -> Result<bool, CodegenError> {
        if (loop_id.is_none() || !expr_has_loop_exit(body))
            && self.try_lower_range_guarded_while(cond, body, loop_live, loop_arena)?
        {
            return Ok(true);
        }
        if loop_arena.is_some() {
            return Ok(false);
        }
        self.try_lower_dense_loop(cond, body, loop_id, loop_live)
    }

    /// Attempts to emit a single-entry-guarded range-specialized `while` loop.
    /// Returns `Ok(true)` if emitted, or `Ok(false)` to fall through to plain lowering.
    pub(super) fn try_lower_range_guarded_while(
        &mut self,
        cond: &SpecExpr,
        body: &SpecExpr,
        loop_live: &BTreeSet<String>,
        loop_arena: Option<&str>,
    ) -> Result<bool, CodegenError> {
        if !self.range_opt_enabled || self.active_range_proof.is_some() {
            return Ok(false);
        }
        let proof = {
            let mut arms: BTreeMap<(String, String), InlineOpBody<'_>> = BTreeMap::new();
            for (k, arm) in &self.inline_handlers {
                if let SpecPat::Bind(param) = &arm.param_pat {
                    arms.insert(
                        k.clone(),
                        InlineOpBody {
                            param: param.as_str(),
                            body: &arm.body,
                        },
                    );
                }
            }
            prove_while_loop_invariant(cond, body, &arms)
        };
        let Some(proof) = proof else {
            return Ok(false);
        };
        let Some((var_slot, LlvmType::I32)) = self.vars.get(&proof.var_name).cloned() else {
            return Ok(false);
        };

        let lbl_fast_cond = self.fw.fresh_label("while.fast.cond");
        let lbl_fast_body = self.fw.fresh_label("while.fast.body");
        let lbl_slow_cond = self.fw.fresh_label("while.slow.cond");
        let lbl_slow_body = self.fw.fresh_label("while.slow.body");
        let lbl_done = self.fw.fresh_label("while.done");

        // Single entry decision before entering the loop:
        // check `proof.invariant.lo <= init <= proof.invariant.hi` (non-speculative!).
        let init_reg = self.fw.fresh_reg("rg.init");
        self.fw
            .emit(&format!("{init_reg} = load i32, ptr {var_slot}"));
        let ok_reg = emit_entry_range_guard(&mut self.fw, &init_reg, &proof);
        self.fw.emit_term(&format!(
            "br i1 {ok_reg}, label %{lbl_fast_cond}, label %{lbl_slow_cond}"
        ));

        let saved_owned = self.owned.clone();
        let cond_prof = self.branch_prof_suffix();
        let saved_branch_site = self.next_branch_site;
        let saved_match_site = self.next_match_site;

        // 1. Proven bounded fast loop (`active_range_proof = Some(proof)`).
        self.active_range_proof = Some(proof);
        self.fw.start_block(&lbl_fast_cond);
        let fc = self.lower_expr_live(cond, loop_live)?;
        self.fw.emit_term(&format!(
            "br i1 {}, label %{lbl_fast_body}, label %{lbl_done}{cond_prof}",
            fc.repr
        ));
        self.fw.start_block(&lbl_fast_body);
        let fval = self.lower_expr_live(body, loop_live)?;
        if !self.fw.terminated {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &fval);
            self.trim_owned(&BTreeSet::new());
            self.reset_loop_arena_opt(loop_arena);
            self.fw.emit_term(&format!("br label %{lbl_fast_cond}"));
        }
        self.active_range_proof = None;

        // 2. Reachable signed wrapping fallback loop (`active_range_proof = None`).
        self.owned = saved_owned;
        self.next_branch_site = saved_branch_site;
        self.next_match_site = saved_match_site;
        self.fw.start_block(&lbl_slow_cond);
        let sc = self.lower_expr_live(cond, loop_live)?;
        self.fw.emit_term(&format!(
            "br i1 {}, label %{lbl_slow_body}, label %{lbl_done}{cond_prof}",
            sc.repr
        ));
        self.fw.start_block(&lbl_slow_body);
        let sval = self.lower_expr_live(body, loop_live)?;
        if !self.fw.terminated {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &sval);
            self.trim_owned(&BTreeSet::new());
            self.reset_loop_arena_opt(loop_arena);
            self.fw.emit_term(&format!("br label %{lbl_slow_cond}"));
        }

        self.fw.start_block(&lbl_done);
        Ok(true)
    }

    /// Emits a single-entry-guarded dual-header `LoopSelf` body for a self-tail-recursive
    /// function with a proven bounded non-negative `Int` parameter invariant (`#2535`).
    pub(super) fn try_emit_range_guarded_self_tail(
        &mut self,
        sym: &SymbolId,
        def: &SpecializedDef,
        sig: &FnSig,
        body: &SpecExpr,
        fn_arena: Option<&FnArenaPlan>,
    ) -> Result<bool, CodegenError> {
        if !self.range_opt_enabled || self.is_fallback_abi() {
            return Ok(false);
        }
        let SpecExprKind::Lambda { params, .. } = &def.body.kind else {
            return Ok(false);
        };
        if params.len() != sig.params.len() {
            return Ok(false);
        }
        let param_names: Vec<Option<&str>> = params
            .iter()
            .zip(&sig.params)
            .map(|(p, (_, pty))| match (&p.pat, pty) {
                (SpecPat::Bind(name), LlvmType::I32) => Some(name.as_str()),
                _ => None,
            })
            .collect();
        let Some((param_idx, proof)) = prove_self_tail_invariant(sym, &param_names, body) else {
            return Ok(false);
        };
        let param_slots: Vec<(String, LlvmType)> = sig
            .params
            .iter()
            .enumerate()
            .map(|(i, (_, pty))| (format!("%tparam.{i}"), *pty))
            .collect();

        self.fw.start_block("entry");
        self.init_fn_arena(fn_arena);
        for (idx, (slot, pty)) in param_slots.iter().enumerate() {
            self.fw.emit(&format!("{slot} = alloca {}", pty.ir_name()));
            self.fw
                .emit(&format!("store {} %p.{idx}, ptr {slot}", pty.ir_name()));
        }
        let ok_reg = emit_entry_range_guard(&mut self.fw, &format!("%p.{param_idx}"), &proof);
        self.fw.emit_term(&format!(
            "br i1 {ok_reg}, label %tail.fast, label %tail.slow"
        ));

        let saved_branch_site = self.next_branch_site;
        let saved_match_site = self.next_match_site;

        // 1. Proven bounded fast self-tail loop (`urem` + justified `nsw`/`nuw`).
        self.active_range_proof = Some(proof);
        self.tail_ctx = TailContext::LoopSelf {
            self_sym: sym.clone(),
            header_lbl: "tail.fast".into(),
            param_slots: param_slots.clone(),
        };
        self.fw.start_block("tail.fast");
        let mut fast_vals = Vec::with_capacity(sig.params.len());
        for (idx, ((_, pty), (slot, _))) in sig.params.iter().zip(&param_slots).enumerate() {
            let reg = format!("%pvf.{idx}");
            self.fw
                .emit(&format!("{reg} = load {}, ptr {slot}", pty.ir_name()));
            fast_vals.push(LlvmVal::new(*pty, reg));
        }
        bind_def_params(self, def, sig, &fast_vals)?;
        self.lower_tail(body, sig.ret)?;

        // 2. Reachable signed wrapping fallback self-tail loop.
        self.active_range_proof = None;
        self.locals.clear();
        self.owned.clear();
        self.vars.clear();
        self.borrowed_locals.clear();
        self.direct_closures.clear();
        self.arena_locals.clear();
        self.boxed_params.clear();
        self.local_lambda_abis.clear();
        self.next_branch_site = saved_branch_site;
        self.next_match_site = saved_match_site;
        self.tail_ctx = TailContext::LoopSelf {
            self_sym: sym.clone(),
            header_lbl: "tail.slow".into(),
            param_slots: param_slots.clone(),
        };
        self.fw.start_block("tail.slow");
        let mut slow_vals = Vec::with_capacity(sig.params.len());
        for (idx, ((_, pty), (slot, _))) in sig.params.iter().zip(&param_slots).enumerate() {
            let reg = format!("%pvs.{idx}");
            self.fw
                .emit(&format!("{reg} = load {}, ptr {slot}", pty.ir_name()));
            slow_vals.push(LlvmVal::new(*pty, reg));
        }
        bind_def_params(self, def, sig, &slow_vals)?;
        self.lower_tail(body, sig.ret)?;
        Ok(true)
    }
}

fn emit_entry_range_guard(
    fw: &mut super::ir_writer::FuncWriter,
    init_reg: &str,
    proof: &LoopRangeProof,
) -> String {
    let lo = proof.invariant.lo;
    let hi = proof.invariant.hi;
    let ok = fw.fresh_reg("rg.ok");
    if lo == 0 {
        let limit = hi + 1;
        fw.emit(&format!("{ok} = icmp ult i32 {init_reg}, {limit}"));
    } else {
        let span = hi - lo;
        let adj = fw.fresh_reg("rg.adj");
        fw.emit(&format!("{adj} = sub i32 {init_reg}, {lo}"));
        fw.emit(&format!("{ok} = icmp ule i32 {adj}, {span}"));
    }
    ok
}
