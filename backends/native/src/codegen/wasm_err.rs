//! Freestanding `wasm32` synchronous typed-error lowering (`#2542`).
//!
//! Replaces POSIX `setjmp`/`longjmp` (`flick_err_try_call` / `flick_err_throw`)
//! on `wasm32-unknown-unknown` with a zero-overhead error register
//! (`flick_wasm_err_{set,pending,take}`), static call-graph reachability
//! (`WasmFailPlan`) so pure / `@no_alloc` code emits zero error checks, and
//! deterministic LIFO cleanup of owned locals, mutable `var` slots, temporary
//! operands, bump arenas, and `storage.local` regions on unwind.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecHandler, SymbolId, ValueRep};

use super::CodegenError;
use super::expr::FnLower;
use super::handle_fast::resolve_handler_ret_ty;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
use super::types::{LlvmType, llvm_type_of_rep_unboxed};

pub use super::wasm_err_plan::WasmFailPlan;

/// Active enclosing freestanding `wasm32` `try` handler target.
pub(super) struct WasmErrHandler {
    pub unwind_lbl: String,
    /// Owned `(local_name, ssa_repr)` pairs belonging to scopes outside this `try`.
    pub outer_owned: BTreeSet<(String, String)>,
    pub var_depth: usize,
    pub arena_depth: usize,
    pub region_depth: usize,
    pub scope_depth: usize,
    pub temp_depth: usize,
    pub reachable: bool,
}

impl FnLower<'_> {
    #[must_use]
    pub(super) fn fn_may_fail(&self, sym: &SymbolId) -> bool {
        self.wasm_fail_plan
            .is_some_and(|plan| plan.fn_may_fail(sym))
    }

    #[must_use]
    pub(super) fn wasm_temps_mark(&self) -> usize {
        self.wasm_err_temps.len()
    }

    pub(super) fn wasm_push_temp(&mut self, val: &LlvmVal) {
        if !self.rt.profile.supports_posix_host && self.catalog.is_managed(val.ty) {
            self.wasm_err_temps.push(val.clone());
        }
    }

    pub(super) fn wasm_truncate_temps(&mut self, mark: usize) {
        self.wasm_err_temps.truncate(mark);
    }

    /// Emits non-mutating LIFO cleanup of everything acquired inside the active
    /// `try` handler (or inside the current function when no `try` encloses us),
    /// then branches to the handler's catch block or returns zero to the caller.
    pub(super) fn emit_wasm_err_unwind(&mut self) {
        let target = self.wasm_err_handlers.last_mut().map(|h| {
            h.reachable = true;
            (
                h.unwind_lbl.clone(),
                h.outer_owned.clone(),
                h.var_depth,
                h.arena_depth,
                h.region_depth,
                h.scope_depth,
                h.temp_depth,
            )
        });
        let (
            unwind_lbl,
            outer_owned,
            var_depth,
            arena_depth,
            region_depth,
            scope_depth,
            temp_depth,
        ) = match target {
            Some((lbl, oo, vd, ad, rd, sd, td)) => (Some(lbl), oo, vd, ad, rd, sd, td),
            None => (None, BTreeSet::new(), 0, 0, 0, 0, 0),
        };

        // 1. Release in-flight temporary operands evaluated before the failing call.
        let temps: Vec<LlvmVal> = self.wasm_err_temps[temp_depth..].to_vec();
        for val in temps.iter().rev() {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
        }

        // 2. Release any owned locals introduced inside the unwinding scope.
        let inner_owned: Vec<LlvmVal> = self
            .owned
            .iter()
            .filter(|(k, v)| !outer_owned.contains(&((*k).clone(), v.repr.clone())))
            .map(|(_, v)| v.clone())
            .collect();
        for val in &inner_owned {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
        }

        // 3. Release mutable `var` slots declared inside the unwinding scope.
        let var_names: Vec<String> = self
            .var_scopes
            .iter()
            .skip(var_depth)
            .rev()
            .flat_map(|scope| scope.iter().rev().cloned())
            .collect();
        for name in var_names {
            self.emit_release_var_slot(&name);
        }

        // 4. Destroy inferred bump arenas created inside the unwinding scope.
        self.emit_destroy_arenas_from(arena_depth);

        // 5. Exit `storage.local` regions entered inside the unwinding scope.
        let regions_to_exit = self.local_region_depth.saturating_sub(region_depth);
        if regions_to_exit > 0 {
            self.rt.require_array(self.mw);
            for _ in 0..regions_to_exit {
                self.fw.emit("call void @flick_local_region_exit()");
            }
        }

        // 6. Put back the scope that was current outside the unwinding scope.
        if let Some(outer) = self.wasm_scope_swaps.get(scope_depth) {
            self.fw
                .emit(&format!("call ptr @flick_par_scope_swap(ptr {outer})"));
        }

        // 7. Transfer control to enclosing `try.err` or unwind to caller.
        if let Some(lbl) = unwind_lbl {
            self.fw.emit_term(&format!("br label %{lbl}"));
        } else {
            let rty = self.fn_ret_ty;
            self.fw.emit_ret(rty, rty.zero_lit());
        }
    }

    /// Stores a freshly owned error into the freestanding `wasm32` error
    /// register and unconditionally unwinds to the enclosing handler or caller.
    pub(super) fn emit_wasm_err_raise(&mut self, err_bits: &str, err_is_ptr: &str) {
        self.rt.require_wasm_err(self.mw);
        self.fw.emit(&format!(
            "call void @flick_wasm_err_set(i64 {err_bits}, i32 {err_is_ptr})"
        ));
        self.emit_wasm_err_unwind();
    }

    /// Checks `flick_wasm_err_pending()` after a call that may raise on
    /// freestanding `wasm32`, unwinding cleanly if an error is pending.
    pub(super) fn emit_wasm_err_check(&mut self, callee_may_fail: bool) {
        if self.rt.profile.supports_posix_host || !callee_may_fail || self.fw.terminated {
            return;
        }
        self.rt.require_wasm_err(self.mw);
        let pend = self.fw.fresh_reg("werr.p");
        let is_err = self.fw.fresh_reg("werr.is");
        self.fw
            .emit(&format!("{pend} = call i32 @flick_wasm_err_pending()"));
        self.fw.emit(&format!("{is_err} = icmp ne i32 {pend}, 0"));
        let lbl_unwind = self.fw.fresh_label("werr.unwind");
        let lbl_ok = self.fw.fresh_label("werr.ok");
        self.fw.emit_term(&format!(
            "br i1 {is_err}, label %{lbl_unwind}, label %{lbl_ok}"
        ));
        self.fw.start_block(&lbl_unwind);
        self.emit_wasm_err_unwind();
        self.fw.start_block(&lbl_ok);
    }

    /// Lowers error-only `try body with | ErrPat -> ...` inline on freestanding `wasm32`.
    #[expect(
        clippy::too_many_lines,
        reason = "lowers inline wasm32 try/catch block with exact Perceus outer-owned protection"
    )]
    pub(super) fn lower_wasm_error_handle(
        &mut self,
        handler: &SpecHandler,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let body_ty = llvm_type_of_rep_unboxed(
            self.program,
            self.catalog,
            &handler.body.rep,
            handler.body.ty.as_ref(),
        );
        let ret_ty = resolve_handler_ret_ty(self, handler, whole, body_ty);

        let mut body_live = live_after.clone();
        if let Some(rc) = &handler.ret {
            collect_used_locals(rc, &self.direct_closures, &mut body_live);
        }
        for arm in &handler.errors {
            if let Some(g) = &arm.guard {
                collect_used_locals(g, &self.direct_closures, &mut body_live);
            }
            collect_used_locals(&arm.body, &self.direct_closures, &mut body_live);
        }

        let saved_owned = self.owned.clone();
        let saved_locals = self.locals.clone();
        let saved_direct = self.direct_closures.clone();
        let saved_arena_locals = self.arena_locals.clone();

        let outer_names: BTreeSet<String> = self.owned.keys().cloned().collect();
        let outer_owned: BTreeSet<(String, String)> = self
            .owned
            .iter()
            .map(|(k, v)| (k.clone(), v.repr.clone()))
            .collect();
        let lbl_err = self.fw.fresh_label("try.err");
        let lbl_join = self.fw.fresh_label("try.join");

        self.loop_outer_owned.push(outer_names);
        self.wasm_err_handlers.push(WasmErrHandler {
            unwind_lbl: lbl_err.clone(),
            outer_owned,
            var_depth: self.var_scopes.len(),
            arena_depth: self.active_arenas.len(),
            region_depth: self.local_region_depth,
            scope_depth: self.wasm_scope_swaps.len(),
            temp_depth: self.wasm_err_temps.len(),
            reachable: false,
        });

        let body_raw = self.lower_expr_live(&handler.body, &body_live)?;

        let frame = self.wasm_err_handlers.pop();
        let _ = self.loop_outer_owned.pop();
        let err_reachable = frame.is_some_and(|h| h.reachable);

        let ok_live = !self.fw.terminated;
        let ok_val = if ok_live {
            let v = if let Some(ret_clause) = &handler.ret {
                super::cps_handle_util::apply_return_clause(
                    self,
                    ret_clause,
                    body_raw,
                    handler.body.ty.as_ref(),
                    ret_ty,
                    whole.span,
                )?
            } else {
                self.coerce(body_raw, ret_ty)
            };
            self.trim_owned(live_after);
            v
        } else {
            LlvmVal::new(ret_ty, ret_ty.zero_lit())
        };

        if !err_reachable {
            return Ok(ok_val);
        }

        let ok_end = self.fw.current_block.clone();
        if ok_live {
            self.fw.emit_term(&format!("br label %{lbl_join}"));
        }
        let ok_post_owned = self.owned.clone();

        self.owned = saved_owned;
        self.locals = saved_locals;
        self.direct_closures = saved_direct;
        self.arena_locals = saved_arena_locals;
        self.fw.start_block(&lbl_err);

        self.rt.require_wasm_err(self.mw);
        let ebits_slot = self.fw.fresh_reg("try.ebslot");
        let eptr_slot = self.fw.fresh_reg("try.epslot");
        self.fw.emit_alloca(&ebits_slot, "i64");
        self.fw.emit_alloca(&eptr_slot, "i32");
        let took = self.fw.fresh_reg("try.took");
        let eb = self.fw.fresh_reg("try.eb");
        let ep = self.fw.fresh_reg("try.ep");
        let eptr = self.fw.fresh_reg("try.eobj");
        self.fw.emit(&format!(
            "{took} = call i32 @flick_wasm_err_take(ptr {ebits_slot}, ptr {eptr_slot})"
        ));
        self.fw.emit(&format!("{eb} = load i64, ptr {ebits_slot}"));
        self.fw.emit(&format!("{ep} = load i32, ptr {eptr_slot}"));
        self.fw.emit(&format!("{eptr} = inttoptr i64 {eb} to ptr"));

        let id = self.mw.source_map.len();
        let err_local = format!("$err_caught_{id}");
        let err_val = LlvmVal::new(LlvmType::Ptr, eptr);
        self.locals.insert(err_local.clone(), err_val.clone());
        self.owned.insert(err_local.clone(), err_val);
        let scrut = SpecExpr {
            kind: SpecExprKind::Local(err_local.clone()),
            span: whole.span,
            ty: None,
            rep: ValueRep::Boxed,
        };
        let err_res_raw =
            self.lower_match_impl(&scrut, &handler.errors, whole, live_after, Some((&eb, &ep)))?;
        self.locals.remove(&err_local);
        let err_live = !self.fw.terminated;
        let err_val_out = if err_live {
            let v = self.coerce(err_res_raw, ret_ty);
            self.trim_owned(live_after);
            v
        } else {
            LlvmVal::new(ret_ty, ret_ty.zero_lit())
        };
        let err_end = self.fw.current_block.clone();
        if err_live {
            self.fw.emit_term(&format!("br label %{lbl_join}"));
        }

        if !ok_live && !err_live {
            return Ok(LlvmVal::new(ret_ty, ret_ty.zero_lit()));
        }
        if ok_live {
            self.owned = ok_post_owned;
        }
        self.fw.start_block(&lbl_join);
        match (ok_live, err_live) {
            (true, true) => {
                let res = self.fw.fresh_reg("try.res");
                self.fw.emit(&format!(
                    "{res} = phi {} [ {}, %{ok_end} ], [ {}, %{err_end} ]",
                    ret_ty.ir_name(),
                    ok_val.repr,
                    err_val_out.repr
                ));
                Ok(LlvmVal::new(ret_ty, res))
            }
            (true, false) => Ok(ok_val),
            (false, true) => Ok(err_val_out),
            (false, false) => unreachable!(),
        }
    }
}
