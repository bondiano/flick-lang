//! Local and non-local `break` / `continue` lowering across `scope`, `try`,
//! `provide`, and `for` (`seqEachEffect`) boundaries via `FLICK_ERR_LOOP_EXIT_BIT`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_backend_support::specialize::SpecExpr;

use super::CodegenError;
use super::closure::emit_curried_closure_call_in_fw;
use super::collections::emit_array_element_load;
use super::cps_handle_util::resolve_capture_slots;
use super::cps_pack::collect_used_vars;
use super::dyn_handle_arms::load_caps_in_sub;
use super::expr::{FnLower, TailContext};
use super::expr_util::collect_free_locals;
use super::ir_writer::{FuncWriter, SourceMapEntry};
use super::kernel_par_tramp::{pack_to_i64, unpack_from_i64};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
use super::types::LlvmType;

impl FnLower<'_> {
    fn require_loop_exit_decls(&mut self) {
        self.rt.require_par_stream(self.mw);
        self.mw.declare_extern(
            "flick_loop_exit_throw",
            "declare void @flick_loop_exit_throw(ptr, i32, i64, i32) noreturn",
        );
        self.mw.declare_extern(
            "flick_loop_exit_match",
            "declare i32 @flick_loop_exit_match(i64, i32, ptr, ptr, ptr, ptr) nounwind",
        );
    }

    pub(super) fn lower_loop_exit(
        &mut self,
        id: &str,
        value: Option<&SpecExpr>,
        whole: &SpecExpr,
    ) -> Result<LlvmVal, CodegenError> {
        let Some(target) = self.loops.get(id) else {
            if self.rt.profile.supports_posix_host {
                return self.lower_nonlocal_loop_exit(id, value, whole);
            }
            return Err(CodegenError::at(
                whole.span,
                format!("loop exit references unknown loop `{id}`"),
            ));
        };
        let cond_lbl = target.cond_lbl.clone();
        let exit_lbl = target.exit_lbl.clone();
        let res_slot = target.res_slot.clone();
        let res_ty = target.res_ty;
        let var_depth = target.var_scope_depth;
        let inner_arena_depth = target.arena_depth + usize::from(target.loop_arena_reg.is_some());
        let region_depth = target.local_region_depth;
        let loop_arena_reg = target.loop_arena_reg.clone();
        if let Some(val_expr) = value {
            let v = self.lower_expr_live(val_expr, &BTreeSet::new())?;
            let c = self.coerce(v, res_ty);
            self.fw.emit(&format!(
                "store {} {}, ptr {res_slot}",
                res_ty.ir_name(),
                c.repr
            ));
            self.unwind_loop_exit_scopes(var_depth, inner_arena_depth, region_depth);
            self.fw.emit_term(&format!("br label %{exit_lbl}"));
        } else {
            self.unwind_loop_exit_scopes(var_depth, inner_arena_depth, region_depth);
            self.reset_loop_arena_opt(loop_arena_reg.as_deref());
            self.fw.emit_term(&format!("br label %{cond_lbl}"));
        }
        Ok(LlvmVal::new(res_ty, res_ty.zero_lit()))
    }

    pub(super) fn lower_nonlocal_loop_exit(
        &mut self,
        id: &str,
        value: Option<&SpecExpr>,
        whole: &SpecExpr,
    ) -> Result<LlvmVal, CodegenError> {
        self.ensure_posix_par(whole.span)?;
        self.require_loop_exit_decls();
        let key = self.loop_scope_key(id);
        let key_ptr = self.intern_cstr(&key);
        if let Some(val_expr) = value {
            let v = self.lower_expr_live(val_expr, &BTreeSet::new())?;
            let (bits, is_ptr) = pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &v);
            self.unwind_loop_exit_scopes(0, 0, 0);
            self.fw.emit(&format!(
                "call void @flick_loop_exit_throw(ptr {key_ptr}, i32 0, i64 {bits}, i32 {is_ptr})"
            ));
        } else {
            self.unwind_loop_exit_scopes(0, 0, 0);
            self.fw.emit(&format!(
                "call void @flick_loop_exit_throw(ptr {key_ptr}, i32 1, i64 0, i32 0)"
            ));
        }
        self.fw.emit_term("unreachable");
        Ok(LlvmVal::unit())
    }

    /// Emits `flick_loop_exit_match` dispatch: branches to `lbl_next` on `continue`,
    /// stores the unpacked break value into `res_slot` and branches to `lbl_done`
    /// on `break`, or calls `on_rethrow` and rethrows `(err_bits, err_flags)`.
    #[expect(
        clippy::too_many_arguments,
        reason = "emits shared break/continue/rethrow match block for both ControlLoop and seqEachEffect"
    )]
    fn emit_loop_exit_match_dispatch<F>(
        &mut self,
        loop_id: &str,
        err_bits: &str,
        err_flags: &str,
        res_slot: &str,
        res_ty: LlvmType,
        lbl_next: &str,
        lbl_done: &str,
        on_rethrow: F,
    ) where
        F: FnOnce(&mut Self),
    {
        let cont_slot = self.fw.fresh_reg("lm.cont");
        let val_slot = self.fw.fresh_reg("lm.val");
        let ptr_slot = self.fw.fresh_reg("lm.ptr");
        self.fw.emit_alloca(&cont_slot, "i32");
        self.fw.emit_alloca(&val_slot, "i64");
        self.fw.emit_alloca(&ptr_slot, "i32");
        let key = self.loop_scope_key(loop_id);
        let key_ptr = self.intern_cstr(&key);
        let matched = self.fw.fresh_reg("lm.m");
        self.fw.emit(&format!(
            "{matched} = call i32 @flick_loop_exit_match(i64 {err_bits}, i32 {err_flags}, ptr {key_ptr}, ptr {cont_slot}, ptr {val_slot}, ptr {ptr_slot})"
        ));
        let is_hit = self.fw.fresh_reg("lm.hit");
        self.fw
            .emit(&format!("{is_hit} = icmp ne i32 {matched}, 0"));
        let lbl_hit = self.fw.fresh_label("lm.hit");
        let lbl_rethrow = self.fw.fresh_label("lm.rethrow");
        self.fw.emit_term(&format!(
            "br i1 {is_hit}, label %{lbl_hit}, label %{lbl_rethrow}"
        ));

        self.fw.start_block(&lbl_rethrow);
        on_rethrow(self);
        self.fw.emit(&format!(
            "call void @flick_err_throw(i64 {err_bits}, i32 {err_flags})"
        ));
        self.fw.emit_term("unreachable");

        self.fw.start_block(&lbl_hit);
        let cont_val = self.fw.fresh_reg("lm.cv");
        let is_cont = self.fw.fresh_reg("lm.isc");
        self.fw
            .emit(&format!("{cont_val} = load i32, ptr {cont_slot}"));
        self.fw
            .emit(&format!("{is_cont} = icmp ne i32 {cont_val}, 0"));
        let lbl_brk = self.fw.fresh_label("lm.brk");
        self.fw.emit_term(&format!(
            "br i1 {is_cont}, label %{lbl_next}, label %{lbl_brk}"
        ));

        self.fw.start_block(&lbl_brk);
        let raw_bits = self.fw.fresh_reg("lm.vb");
        self.fw
            .emit(&format!("{raw_bits} = load i64, ptr {val_slot}"));
        let val = unpack_from_i64(
            self.catalog,
            self.mw,
            self.rt,
            &mut self.fw,
            &raw_bits,
            res_ty,
            true,
        );
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            res_ty.ir_name(),
            val.repr
        ));
        self.fw.emit_term(&format!("br label %{lbl_done}"));
    }

    /// Lowers a non-iterable `ControlLoop` body via `flick_err_try_call` so `break`
    /// and `continue` targeting `id` can unwind across nested `scope`/`try`/`for`.
    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "emits loop body trampoline, try-call invocation, and loop-exit match dispatch"
    )]
    pub(super) fn lower_nonlocal_control_loop_body(
        &mut self,
        id: &str,
        body: &SpecExpr,
        lbl_cond: &str,
        lbl_done: &str,
        res_slot: &str,
        res_ty: LlvmType,
        loop_arena: Option<&str>,
        whole: &SpecExpr,
    ) -> Result<(), CodegenError> {
        self.ensure_posix_par(whole.span)?;
        self.require_loop_exit_decls();

        let mut free = BTreeSet::new();
        collect_free_locals(body, &BTreeSet::new(), &self.locals, &mut free);
        let mut used_vars = BTreeSet::new();
        collect_used_vars(body, &mut used_vars);
        let caps = resolve_capture_slots(self, &free, &used_vars);
        let ctx_ty = if caps.is_empty() {
            "{ i8 }".to_owned()
        } else {
            let mut s = String::from("{ ");
            for (i, (_, ty, is_var)) in caps.iter().enumerate() {
                if i > 0 {
                    s.push_str(", ");
                }
                let _ = write!(s, "{}", if *is_var { "ptr".into() } else { ty.ir_name() });
            }
            s.push_str(" }");
            s
        };

        let hid = self.mw.source_map.len();
        let helper = format!("__flick_nl_loop_{hid}");
        self.mw.source_map.push(SourceMapEntry {
            symbol: helper.clone(),
            file: "<loop:nl>".into(),
            line: 0,
            column: 0,
        });
        {
            let mut body_used = BTreeSet::new();
            collect_used_locals(body, &BTreeMap::new(), &mut body_used);
            let parent_boxed = self.boxed_vars.clone();
            let parent_inline = self.inline_handlers.clone();
            let parent_prefix = self.loop_scope_prefix.clone();
            let parent_abi = self.abi_mode;
            let parent_boxed_params = self.boxed_params.clone();
            let parent_lambda_abis = self.local_lambda_abis.clone();
            let parent_wasm_fail = self.wasm_fail_plan;
            let mut sub = FnLower::new(
                self.program,
                self.specialized,
                self.sigs,
                self.tail_plan,
                self.registry,
                self.cps_plan,
                self.catalog,
                self.mw,
                self.rt,
                TailContext::None,
            );
            sub.fn_ret_ty = LlvmType::I32;
            sub.abi_mode = parent_abi;
            sub.loop_scope_prefix = parent_prefix;
            sub.inline_handlers = parent_inline;
            sub.wasm_fail_plan = parent_wasm_fail;
            sub.boxed_params = parent_boxed_params;
            sub.local_lambda_abis = parent_lambda_abis;
            sub.fw.start_block("entry");
            load_caps_in_sub(
                &parent_boxed,
                &mut sub,
                "%ctx",
                &ctx_ty,
                &caps,
                0,
                &body_used,
            );
            let bv = sub.lower_expr(body)?;
            if !sub.fw.terminated {
                emit_release_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &bv);
                sub.trim_owned(&BTreeSet::new());
                sub.fw.emit_term("ret void");
            }
            sub.mw.push_function(&format!(
                "define internal void @{helper}(ptr %ctx) {{\n{}}}",
                sub.fw
            ));
        }

        let ctx_slot = self.fw.fresh_reg("nl.ctx");
        let bits_slot = self.fw.fresh_reg("nl.bits");
        let flags_slot = self.fw.fresh_reg("nl.flags");
        self.fw.emit_alloca(&ctx_slot, &ctx_ty);
        self.fw.emit_alloca(&bits_slot, "i64");
        self.fw.emit_alloca(&flags_slot, "i32");
        for (idx, (name, ty, is_var)) in caps.iter().enumerate() {
            let pi = self.fw.fresh_reg("nl.cp");
            self.fw.emit(&format!(
                "{pi} = getelementptr inbounds {ctx_ty}, ptr {ctx_slot}, i32 0, i32 {idx}"
            ));
            if *is_var {
                if let Some((slot, _)) = self.vars.get(name) {
                    self.fw.emit(&format!("store ptr {slot}, ptr {pi}"));
                }
            } else if let Some(val) = self.locals.get(name) {
                self.fw
                    .emit(&format!("store {} {}, ptr {pi}", ty.ir_name(), val.repr));
            }
        }
        let failed = self.fw.fresh_reg("nl.fail");
        self.fw.emit(&format!(
            "{failed} = call i32 @flick_err_try_call(ptr @{helper}, ptr {ctx_slot}, ptr {bits_slot}, ptr {flags_slot})"
        ));
        let is_err = self.fw.fresh_reg("nl.iserr");
        self.fw.emit(&format!("{is_err} = icmp ne i32 {failed}, 0"));
        let lbl_next = self.fw.fresh_label("nl.next");
        let lbl_err = self.fw.fresh_label("nl.err");
        self.fw.emit_term(&format!(
            "br i1 {is_err}, label %{lbl_err}, label %{lbl_next}"
        ));

        self.fw.start_block(&lbl_next);
        self.trim_owned(&BTreeSet::new());
        self.reset_loop_arena_opt(loop_arena);
        self.fw.emit_term(&format!("br label %{lbl_cond}"));

        self.fw.start_block(&lbl_err);
        let err_bits = self.fw.fresh_reg("nl.ebv");
        let err_flags = self.fw.fresh_reg("nl.efv");
        self.fw
            .emit(&format!("{err_bits} = load i64, ptr {bits_slot}"));
        self.fw
            .emit(&format!("{err_flags} = load i32, ptr {flags_slot}"));
        self.emit_loop_exit_match_dispatch(
            id,
            &err_bits,
            &err_flags,
            res_slot,
            res_ty,
            &lbl_next,
            lbl_done,
            |this| {
                this.trim_owned(&BTreeSet::new());
                this.exit_loop_arena_opt(loop_arena);
            },
        );
        Ok(())
    }

    /// Lowers `seqEachEffect` with per-element `flick_err_try_call` catch so `break`
    /// and `continue` unwind cleanly without leaking `seq` or `f`.
    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "emits per-element try-call step helper and break/continue/rethrow dispatch"
    )]
    pub(super) fn emit_seq_each_with_loop_catch(
        &mut self,
        f: &LlvmVal,
        seq: &LlvmVal,
        elem_ty: LlvmType,
        elem_size: u32,
        elem_kind: u32,
        cb_param: LlvmType,
        catch_target: Option<(String, String, LlvmType)>,
    ) -> LlvmVal {
        self.require_loop_exit_decls();
        let step_ctx_ty = format!("{{ ptr, {} }}", cb_param.ir_name());
        let step_fn = self.fresh_tramp_name("se_step", "<seq:step>");
        {
            let mut fw = FuncWriter::new();
            fw.start_block("entry");
            let fp = fw.fresh_reg("ss.fp");
            let ep = fw.fresh_reg("ss.ep");
            let cl_r = fw.fresh_reg("ss.cl");
            let el_r = fw.fresh_reg("ss.el");
            fw.emit(&format!(
                "{fp} = getelementptr inbounds {step_ctx_ty}, ptr %ctx, i32 0, i32 0"
            ));
            fw.emit(&format!("{cl_r} = load ptr, ptr {fp}"));
            fw.emit(&format!(
                "{ep} = getelementptr inbounds {step_ctx_ty}, ptr %ctx, i32 0, i32 1"
            ));
            fw.emit(&format!("{el_r} = load {}, ptr {ep}", cb_param.ir_name()));
            let ret = emit_curried_closure_call_in_fw(
                self.catalog,
                self.mw,
                self.rt,
                &mut fw,
                &LlvmVal::new(LlvmType::Ptr, cl_r),
                &[LlvmVal::new(cb_param, el_r)],
                LlvmType::I32,
            );
            emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &ret);
            fw.emit_term("ret void");
            self.mw.push_function(&format!(
                "define internal void @{step_fn}(ptr %ctx) {{\n{fw}}}"
            ));
        }

        let idx_slot = self.fw.fresh_reg("se.i");
        let ctx_slot = self.fw.fresh_reg("se.ctx");
        let bits_slot = self.fw.fresh_reg("se.bits");
        let flags_slot = self.fw.fresh_reg("se.flags");
        self.fw.emit_alloca(&idx_slot, "i32");
        self.fw.emit_alloca(&ctx_slot, &step_ctx_ty);
        self.fw.emit_alloca(&bits_slot, "i64");
        self.fw.emit_alloca(&flags_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
        let len = self.fw.fresh_reg("se.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            seq.repr
        ));
        let lbl_loop = self.fw.fresh_label("se.loop");
        let lbl_body = self.fw.fresh_label("se.body");
        let lbl_inc = self.fw.fresh_label("se.inc");
        let lbl_err = self.fw.fresh_label("se.err");
        let lbl_end = self.fw.fresh_label("se.end");
        self.fw.emit_term(&format!("br label %{lbl_loop}"));

        self.fw.start_block(&lbl_loop);
        let i = self.fw.fresh_reg("se.idx");
        let more = self.fw.fresh_reg("se.more");
        self.fw.emit(&format!("{i} = load i32, ptr {idx_slot}"));
        self.fw.emit(&format!("{more} = icmp ult i32 {i}, {len}"));
        self.fw.emit_term(&format!(
            "br i1 {more}, label %{lbl_body}, label %{lbl_end}"
        ));

        self.fw.start_block(&lbl_body);
        let elem = emit_array_element_load(
            self,
            seq,
            &LlvmVal::new(LlvmType::I32, i.clone()),
            elem_ty,
            elem_size,
            elem_kind,
        );
        let arg = self.coerce(elem, cb_param);
        let cp0 = self.fw.fresh_reg("se.cp0");
        let cp1 = self.fw.fresh_reg("se.cp1");
        self.fw.emit(&format!(
            "{cp0} = getelementptr inbounds {step_ctx_ty}, ptr {ctx_slot}, i32 0, i32 0"
        ));
        self.fw.emit(&format!("store ptr {}, ptr {cp0}", f.repr));
        self.fw.emit(&format!(
            "{cp1} = getelementptr inbounds {step_ctx_ty}, ptr {ctx_slot}, i32 0, i32 1"
        ));
        self.fw.emit(&format!(
            "store {} {}, ptr {cp1}",
            cb_param.ir_name(),
            arg.repr
        ));
        let failed = self.fw.fresh_reg("se.fail");
        self.fw.emit(&format!(
            "{failed} = call i32 @flick_err_try_call(ptr @{step_fn}, ptr {ctx_slot}, ptr {bits_slot}, ptr {flags_slot})"
        ));
        let is_err = self.fw.fresh_reg("se.iserr");
        self.fw.emit(&format!("{is_err} = icmp ne i32 {failed}, 0"));
        self.fw.emit_term(&format!(
            "br i1 {is_err}, label %{lbl_err}, label %{lbl_inc}"
        ));

        self.fw.start_block(&lbl_err);
        let err_bits = self.fw.fresh_reg("se.ebv");
        let err_flags = self.fw.fresh_reg("se.efv");
        self.fw
            .emit(&format!("{err_bits} = load i64, ptr {bits_slot}"));
        self.fw
            .emit(&format!("{err_flags} = load i32, ptr {flags_slot}"));
        if let Some((loop_id, res_slot, res_ty)) = catch_target {
            self.emit_loop_exit_match_dispatch(
                &loop_id,
                &err_bits,
                &err_flags,
                &res_slot,
                res_ty,
                &lbl_inc,
                &lbl_end,
                |this| {
                    emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, seq);
                    emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, f);
                },
            );
        } else {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, seq);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, f);
            self.fw.emit(&format!(
                "call void @flick_err_throw(i64 {err_bits}, i32 {err_flags})"
            ));
            self.fw.emit_term("unreachable");
        }

        self.fw.start_block(&lbl_inc);
        let inc = self.fw.fresh_reg("se.incv");
        self.fw.emit(&format!("{inc} = add nuw i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {inc}, ptr {idx_slot}"));
        self.fw.emit_term(&format!("br label %{lbl_loop}"));

        self.fw.start_block(&lbl_end);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, seq);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, f);
        LlvmVal::unit()
    }
}
