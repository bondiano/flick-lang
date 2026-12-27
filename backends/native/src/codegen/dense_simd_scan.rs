//! Portable LLVM `<16 x i8>` SIMD byte-scan emitter (`#2562`) for proved
//! early-exit byte search, UTF-8 ASCII prefix scanning, and JSON delimiter
//! scanning over immutable `Bytes` buffers.
//!
//! Never reads outside `[start, bound)`: processes 16-byte chunks while
//! `bound - i >= 16` with `llvm.cttz.i16` to locate the exact first matching
//! lane, followed by a checked scalar tail for the remaining `0..15` bytes.
//! On targets without SIMD enabled (such as portable baseline `wasm32` or
//! `SimdFeature::ScalarOnly`), emits a hoisted scalar loop with zero `v128`
//! opcodes and zero per-iteration runtime C calls.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::SpecExpr;
use flick_backend_support::specialize::dense_loop::{
    BytePred, ByteScanExit, ByteScanPlan, DenseLoopProof,
};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::LlvmType;

impl FnLower<'_> {
    /// Emits a proved early-exit `Bytes` scan (16-byte SIMD chunk + checked scalar tail
    /// when `profile.simd_vector_enabled()`, or hoisted scalar loop otherwise).
    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "emits entry guard, optional 16-byte SIMD chunk loop, checked scalar tail, exit path, and fallback"
    )]
    pub(super) fn try_emit_dense_byte_scan(
        &mut self,
        proof: &DenseLoopProof,
        plan: &ByteScanPlan,
        idx_slot: &str,
        cond: &SpecExpr,
        body: &SpecExpr,
        _loop_id: Option<&str>,
        loop_live: &BTreeSet<String>,
    ) -> Result<bool, CodegenError> {
        let Some(summary) = proof.buffer(&plan.buffer_var) else {
            return Ok(false);
        };
        for pred in &plan.predicates {
            if let BytePred::EqLocal(name) = pred
                && !matches!(self.locals.get(name), Some(v) if v.ty == LlvmType::I32)
            {
                return Ok(false);
            }
        }
        match &plan.exit_kind {
            ByteScanExit::BreakIndex { loop_id, .. } => {
                if !self.loops.contains_key(loop_id) {
                    return Ok(false);
                }
            }
            ByteScanExit::AssignAndStop {
                result_var,
                stop_flag,
            } => {
                if !matches!(self.vars.get(result_var), Some((_, LlvmType::I32))) {
                    return Ok(false);
                }
                if let Some(flag) = stop_flag
                    && !matches!(self.vars.get(flag), Some((_, LlvmType::I1)))
                {
                    return Ok(false);
                }
            }
        }

        let hb = self.hoist_dense_buffer(summary, None);
        let mut hoisted = BTreeMap::new();
        hoisted.insert(summary.var_name.clone(), hb.clone());
        let Some(bound_reg) = self.resolve_dense_bound(&proof.len_expr, &hoisted) else {
            return Ok(false);
        };

        let lbl_done = self.fw.fresh_label("bscan.done");
        let lbl_found = self.fw.fresh_label("bscan.found");
        let lbl_tail_cond = self.fw.fresh_label("bscan.tail.cond");
        let lbl_tail_body = self.fw.fresh_label("bscan.tail.body");
        let lbl_tail_step = self.fw.fresh_label("bscan.tail.step");
        let lbl_nomatch = self.fw.fresh_label("bscan.nomatch");

        if let ByteScanExit::AssignAndStop {
            result_var,
            stop_flag,
        } = &plan.exit_kind
        {
            let lbl_active = self.fw.fresh_label("bscan.active");
            if let Some(flag) = stop_flag {
                let (fslot, _) = self.vars[flag].clone();
                let fval = self.fw.fresh_reg("bs.flg");
                self.fw.emit(&format!("{fval} = load i1, ptr {fslot}"));
                self.fw.emit_term(&format!(
                    "br i1 {fval}, label %{lbl_done}, label %{lbl_active}"
                ));
            } else {
                let (rslot, _) = self.vars[result_var].clone();
                let rval = self.fw.fresh_reg("bs.res0");
                let keep = self.fw.fresh_reg("bs.keep");
                self.fw.emit(&format!("{rval} = load i32, ptr {rslot}"));
                self.fw.emit(&format!("{keep} = icmp slt i32 {rval}, 0"));
                self.fw.emit_term(&format!(
                    "br i1 {keep}, label %{lbl_active}, label %{lbl_done}"
                ));
            }
            self.fw.start_block(&lbl_active);
        }

        let i_init = self.fw.fresh_reg("bs.i0");
        self.fw
            .emit(&format!("{i_init} = load i32, ptr {idx_slot}"));
        let nonempty = self.fw.fresh_reg("bs.ne");
        self.fw
            .emit(&format!("{nonempty} = icmp slt i32 {i_init}, {bound_reg}"));

        let use_simd = self.rt.profile.simd_vector_enabled();
        let lbl_fast_entry = self.fw.fresh_label("bscan.fast");
        let needs_guard = !proof.bounds_proven;
        let lbl_slow_cond = needs_guard.then(|| self.fw.fresh_label("bscan.slow.cond"));
        let lbl_slow_body = needs_guard.then(|| self.fw.fresh_label("bscan.slow.body"));

        if needs_guard {
            let lbl_chk = self.fw.fresh_label("bscan.guard");
            self.fw.emit_term(&format!(
                "br i1 {nonempty}, label %{lbl_chk}, label %{lbl_done}"
            ));
            self.fw.start_block(&lbl_chk);
            let ok = self.emit_dense_entry_guard(proof, &hoisted, &i_init, &bound_reg);
            let slow_lbl = lbl_slow_cond.as_deref().expect("slow label");
            self.fw.emit_term(&format!(
                "br i1 {ok}, label %{lbl_fast_entry}, label %{slow_lbl}"
            ));
        } else {
            self.fw.emit_term(&format!(
                "br i1 {nonempty}, label %{lbl_fast_entry}, label %{lbl_done}"
            ));
        }

        let saved_owned = self.owned.clone();
        self.fw.start_block(&lbl_fast_entry);
        let sz = self.rt.profile.usize_ir();

        let mut found_preds: Vec<(String, String)> = Vec::new();
        let tail_start_reg: String;
        let tail_entry_blk: String;

        if use_simd {
            self.mw.declare_extern(
                "llvm.cttz.i16",
                "declare i16 @llvm.cttz.i16(i16, i1 immarg)",
            );
            let prepared = self.prepare_simd_predicates(&plan.predicates);
            let pre_blk = self.fw.current_block.clone();
            let lbl_vcond = self.fw.fresh_label("bscan.vcond");
            let lbl_vbody = self.fw.fresh_label("bscan.vbody");
            let lbl_vec_hit = self.fw.fresh_label("bscan.vhit");
            let lbl_vstep = self.fw.fresh_label("bscan.vstep");
            self.fw.emit_term(&format!("br label %{lbl_vcond}"));

            self.fw.start_block(&lbl_vcond);
            let vi = self.fw.fresh_reg("bs.vi");
            let vnext = self.fw.fresh_reg("bs.vnxt");
            self.fw.emit(&format!(
                "{vi} = phi i32 [ {i_init}, %{pre_blk} ], [ {vnext}, %{lbl_vstep} ]"
            ));
            let rem = self.fw.fresh_reg("bs.rem");
            let has16 = self.fw.fresh_reg("bs.has16");
            self.fw.emit(&format!("{rem} = sub i32 {bound_reg}, {vi}"));
            self.fw.emit(&format!("{has16} = icmp sge i32 {rem}, 16"));
            self.fw.emit_term(&format!(
                "br i1 {has16}, label %{lbl_vbody}, label %{lbl_tail_cond}"
            ));

            self.fw.start_block(&lbl_vbody);
            let vi_ext = if sz == "i64" {
                let r = self.fw.fresh_reg("bs.vi64");
                self.fw.emit(&format!("{r} = zext i32 {vi} to i64"));
                r
            } else {
                vi.clone()
            };
            let vptr = self.fw.fresh_reg("bs.vp");
            let vec_reg = self.fw.fresh_reg("bs.vec");
            self.fw.emit(&format!(
                "{vptr} = getelementptr inbounds i8, ptr {}, {sz} {vi_ext}",
                hb.data_ptr
            ));
            self.fw
                .emit(&format!("{vec_reg} = load <16 x i8>, ptr {vptr}, align 1"));
            let any_lane = self.emit_simd_predicate_mask(&vec_reg, &prepared);
            let mask = self.fw.fresh_reg("bs.mask");
            let hit = self.fw.fresh_reg("bs.hit");
            self.fw
                .emit(&format!("{mask} = bitcast <16 x i1> {any_lane} to i16"));
            self.fw.emit(&format!("{hit} = icmp ne i16 {mask}, 0"));
            self.fw.emit_term(&format!(
                "br i1 {hit}, label %{lbl_vec_hit}, label %{lbl_vstep}"
            ));

            self.fw.start_block(&lbl_vec_hit);
            let tz = self.fw.fresh_reg("bs.tz");
            let tz32 = self.fw.fresh_reg("bs.tz32");
            let vpos = self.fw.fresh_reg("bs.vpos");
            self.fw.emit(&format!(
                "{tz} = call i16 @llvm.cttz.i16(i16 {mask}, i1 true)"
            ));
            self.fw.emit(&format!("{tz32} = zext i16 {tz} to i32"));
            self.fw
                .emit(&format!("{vpos} = add nuw nsw i32 {vi}, {tz32}"));
            let vf_blk = self.fw.current_block.clone();
            self.fw.emit_term(&format!("br label %{lbl_found}"));
            found_preds.push((vpos, vf_blk));

            self.fw.start_block(&lbl_vstep);
            self.fw.emit(&format!("{vnext} = add nuw nsw i32 {vi}, 16"));
            self.fw.emit_term(&format!("br label %{lbl_vcond}"));

            tail_start_reg = vi;
            tail_entry_blk = lbl_vcond;
        } else {
            tail_start_reg = i_init;
            tail_entry_blk = self.fw.current_block.clone();
            self.fw.emit_term(&format!("br label %{lbl_tail_cond}"));
        }

        self.fw.start_block(&lbl_tail_cond);
        let ti = self.fw.fresh_reg("bs.ti");
        let tnext = self.fw.fresh_reg("bs.tnxt");
        self.fw.emit(&format!(
            "{ti} = phi i32 [ {tail_start_reg}, %{tail_entry_blk} ], [ {tnext}, %{lbl_tail_step} ]"
        ));
        let tcmp = self.fw.fresh_reg("bs.tcmp");
        self.fw
            .emit(&format!("{tcmp} = icmp slt i32 {ti}, {bound_reg}"));
        self.fw.emit_term(&format!(
            "br i1 {tcmp}, label %{lbl_tail_body}, label %{lbl_nomatch}"
        ));

        self.fw.start_block(&lbl_tail_body);
        let ti_ext = if sz == "i64" {
            let r = self.fw.fresh_reg("bs.ti64");
            self.fw.emit(&format!("{r} = zext i32 {ti} to i64"));
            r
        } else {
            ti.clone()
        };
        let tptr = self.fw.fresh_reg("bs.tp");
        let tb8 = self.fw.fresh_reg("bs.tb8");
        let tb32 = self.fw.fresh_reg("bs.tb32");
        self.fw.emit(&format!(
            "{tptr} = getelementptr inbounds i8, ptr {}, {sz} {ti_ext}",
            hb.data_ptr
        ));
        self.fw
            .emit(&format!("{tb8} = load i8, ptr {tptr}, align 1"));
        self.fw.emit(&format!("{tb32} = zext i8 {tb8} to i32"));
        let thit = self.emit_scalar_byte_pred(&tb32, &plan.predicates);
        let tb_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!(
            "br i1 {thit}, label %{lbl_found}, label %{lbl_tail_step}"
        ));
        found_preds.push((ti.clone(), tb_blk));

        self.fw.start_block(&lbl_tail_step);
        self.fw.emit(&format!("{tnext} = add nuw nsw i32 {ti}, 1"));
        self.fw.emit_term(&format!("br label %{lbl_tail_cond}"));

        self.fw.start_block(&lbl_nomatch);
        self.fw
            .emit(&format!("store i32 {bound_reg}, ptr {idx_slot}"));
        self.fw.emit_term(&format!("br label %{lbl_done}"));

        self.fw.start_block(&lbl_found);
        let pos_reg = self.fw.fresh_reg("bs.pos");
        let phi_arms: Vec<String> = found_preds
            .iter()
            .map(|(v, b)| format!("[ {v}, %{b} ]"))
            .collect();
        self.fw
            .emit(&format!("{pos_reg} = phi i32 {}", phi_arms.join(", ")));
        self.fw
            .emit(&format!("store i32 {pos_reg}, ptr {idx_slot}"));
        match &plan.exit_kind {
            ByteScanExit::BreakIndex { loop_id, wrap_some } => {
                let res_slot = self.loops[loop_id].res_slot.clone();
                let res_ty = self.loops[loop_id].res_ty;
                let out_val = if *wrap_some {
                    self.emit_option_some(LlvmVal::new(LlvmType::I32, pos_reg), None)
                } else {
                    LlvmVal::new(LlvmType::I32, pos_reg)
                };
                let coerced = self.coerce(out_val, res_ty);
                self.fw.emit(&format!(
                    "store {} {}, ptr {res_slot}",
                    res_ty.ir_name(),
                    coerced.repr
                ));
            }
            ByteScanExit::AssignAndStop {
                result_var,
                stop_flag,
            } => {
                let (rslot, _) = self.vars[result_var].clone();
                self.fw.emit(&format!("store i32 {pos_reg}, ptr {rslot}"));
                if let Some(flag) = stop_flag {
                    let (fslot, _) = self.vars[flag].clone();
                    self.fw.emit(&format!("store i1 true, ptr {fslot}"));
                }
            }
        }
        self.fw.emit_term(&format!("br label %{lbl_done}"));

        if let (Some(slow_c), Some(slow_b)) = (lbl_slow_cond, lbl_slow_body) {
            self.owned = saved_owned;
            self.fw.start_block(&slow_c);
            let sc = self.lower_expr_live(cond, loop_live)?;
            self.fw.emit_term(&format!(
                "br i1 {}, label %{slow_b}, label %{lbl_done}",
                sc.repr
            ));
            self.fw.start_block(&slow_b);
            let sval = self.lower_expr_live(body, loop_live)?;
            if !self.fw.terminated {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &sval);
                self.trim_owned(&BTreeSet::new());
                self.fw.emit_term(&format!("br label %{slow_c}"));
            }
        }

        self.fw.start_block(&lbl_done);
        Ok(true)
    }
}
