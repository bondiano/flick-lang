//! POSIX `Cause.*` kernel foreign lowering for `flick/native`.

use flick_backend_support::specialize::SpecExpr;

use super::CodegenError;
use super::expr::FnLower;
use super::kernel_par_tramp::pack_to_i64;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::{LlvmType, llvm_type_of_rep_unboxed};

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "static extern declarations for Cause and Exit C99 runtime helpers"
    )]
    pub(super) fn require_cause_decls(&mut self) {
        self.require_effect_decls();
        for (sym, decl) in [
            (
                "flick_par_cause_empty",
                "declare noalias ptr @flick_par_cause_empty() nounwind",
            ),
            (
                "flick_par_cause_fail",
                "declare noalias ptr @flick_par_cause_fail(i64, i32) nounwind",
            ),
            (
                "flick_par_cause_die",
                "declare noalias ptr @flick_par_cause_die(ptr) nounwind",
            ),
            (
                "flick_par_cause_interrupt",
                "declare noalias ptr @flick_par_cause_interrupt(i32, double) nounwind",
            ),
            (
                "flick_par_cause_from_reasons",
                "declare noalias ptr @flick_par_cause_from_reasons(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_cause_reasons",
                "declare noalias ptr @flick_par_cause_reasons(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_cause_make_fail_reason",
                "declare noalias ptr @flick_par_cause_make_fail_reason(i64, i32) nounwind",
            ),
            (
                "flick_par_cause_make_die_reason",
                "declare noalias ptr @flick_par_cause_make_die_reason(ptr) nounwind",
            ),
            (
                "flick_par_cause_make_interrupt_reason",
                "declare noalias ptr @flick_par_cause_make_interrupt_reason(i32, double) nounwind",
            ),
            (
                "flick_par_cause_reason_kind",
                "declare i32 @flick_par_cause_reason_kind(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_cause_has_interrupts_only",
                "declare i1 @flick_par_cause_has_interrupts_only(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_cause_combine",
                "declare noalias ptr @flick_par_cause_combine(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_cause_map",
                "declare noalias ptr @flick_par_cause_map(ptr, ptr, ptr nocapture readonly, i32)",
            ),
            (
                "flick_par_cause_find_fail",
                "declare ptr @flick_par_cause_find_fail(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_cause_find_error",
                "declare i32 @flick_par_cause_find_error(ptr nocapture readonly, ptr nocapture writeonly, ptr nocapture writeonly) nounwind",
            ),
            (
                "flick_par_cause_find_die",
                "declare ptr @flick_par_cause_find_die(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_cause_find_defect",
                "declare ptr @flick_par_cause_find_defect(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_cause_find_interrupt",
                "declare ptr @flick_par_cause_find_interrupt(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_cause_interruptors",
                "declare noalias ptr @flick_par_cause_interruptors(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_cause_pretty",
                "declare noalias ptr @flick_par_cause_pretty(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_cause_pretty_errors",
                "declare noalias ptr @flick_par_cause_pretty_errors(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_cause_annotate",
                "declare ptr @flick_par_cause_annotate(i1, ptr, ptr) nounwind",
            ),
            (
                "flick_par_exit_map",
                "declare noalias ptr @flick_par_exit_map(ptr, ptr, ptr nocapture readonly, i32)",
            ),
            (
                "flick_par_exit_map_error",
                "declare noalias ptr @flick_par_exit_map_error(ptr, ptr, ptr nocapture readonly, i32)",
            ),
            (
                "flick_par_exit_as_void",
                "declare noalias ptr @flick_par_exit_as_void(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_exit_as_void_all",
                "declare noalias ptr @flick_par_exit_as_void_all(ptr nocapture readonly) nounwind",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    #[expect(clippy::too_many_lines, reason = "dispatches Cause.* kernel foreigns")]
    pub(super) fn try_lower_cause_or_exit_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if fmod == "flick:Exit" {
            return self.try_lower_exit_ext_foreign(fname, evaled, raw_args, whole);
        }
        if fmod != "flick:Cause" {
            return Ok(None);
        }
        let ret_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        match fname {
            "flickEmpty" if evaled.is_empty() => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let out = self.fw.fresh_reg("cs.emp");
                self.fw
                    .emit(&format!("{out} = call ptr @flick_par_cause_empty()"));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            "flickFail" | "makeFailReason" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let (bits, is_p) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let sym = if fname == "flickFail" {
                    "flick_par_cause_fail"
                } else {
                    "flick_par_cause_make_fail_reason"
                };
                let out = self.fw.fresh_reg("cs.fl");
                self.fw
                    .emit(&format!("{out} = call ptr @{sym}(i64 {bits}, i32 {is_p})"));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            "flickDie" | "makeDieReason" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let msg = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let sym = if fname == "flickDie" {
                    "flick_par_cause_die"
                } else {
                    "flick_par_cause_make_die_reason"
                };
                let out = self.fw.fresh_reg("cs.die");
                self.fw
                    .emit(&format!("{out} = call ptr @{sym}(ptr {})", msg.repr));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            "flickInterrupt" | "flickMakeInterruptReason" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let (has_fid, fid) = self.emit_unpack_opt_f64(&evaled[0]);
                let sym = if fname == "flickMakeInterruptReason" {
                    "flick_par_cause_make_interrupt_reason"
                } else {
                    "flick_par_cause_interrupt"
                };
                let out = self.fw.fresh_reg("cs.int");
                self.fw.emit(&format!(
                    "{out} = call ptr @{sym}(i32 {has_fid}, double {fid})"
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            "flickFromReasons" | "flickReasons" | "flickInterruptors" | "flickPretty"
            | "flickPrettyErrors"
                if evaled.len() == 1 =>
            {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let sym = match fname {
                    "flickFromReasons" => "flick_par_cause_from_reasons",
                    "flickReasons" => "flick_par_cause_reasons",
                    "flickInterruptors" => "flick_par_cause_interruptors",
                    "flickPretty" => "flick_par_cause_pretty",
                    _ => "flick_par_cause_pretty_errors",
                };
                let arg = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("cs.u1");
                self.fw
                    .emit(&format!("{out} = call ptr @{sym}(ptr {})", arg.repr));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arg);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            "isFailReason" | "isDieReason" | "isInterruptReason" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let target = match fname {
                    "isFailReason" => 1,
                    "isDieReason" => 3,
                    _ => 2,
                };
                let arg = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let k = self.fw.fresh_reg("cs.rk");
                let cmp = self.fw.fresh_reg("cs.rcmp");
                self.fw.emit(&format!(
                    "{k} = call i32 @flick_par_cause_reason_kind(ptr {})",
                    arg.repr
                ));
                self.fw.emit(&format!("{cmp} = icmp eq i32 {k}, {target}"));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arg);
                Ok(Some(LlvmVal::new(LlvmType::I1, cmp)))
            }
            "flickHasInterruptsOnly" | "flickHasFails" | "flickHasDies" | "flickHasInterrupts"
                if evaled.len() == 1 =>
            {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let sym = match fname {
                    "flickHasInterruptsOnly" => "flick_par_cause_has_interrupts_only",
                    "flickHasFails" => "flick_par_exit_has_fails",
                    "flickHasDies" => "flick_par_exit_has_dies",
                    _ => "flick_par_exit_has_interrupts",
                };
                let arg = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let raw = self.fw.fresh_reg("cs.flb");
                self.fw
                    .emit(&format!("{raw} = call i1 @{sym}(ptr {})", arg.repr));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arg);
                Ok(Some(LlvmVal::new(LlvmType::I1, raw)))
            }
            "flickCombine" if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let b = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("cs.cmb");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_cause_combine(ptr {}, ptr {})",
                    a.repr, b.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &a);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &b);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            "flickMap" if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let (cb_p, cb_r) =
                    self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, LlvmType::Ptr);
                let tr = self.emit_eff_unary_tramp(cb_p, cb_p, cb_r, cb_r);
                let is_p = u32::from(matches!(cb_r, LlvmType::Ptr | LlvmType::Agg(_)));
                let out = self.fw.fresh_reg("cs.mp");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_cause_map(ptr @{tr}, ptr {}, ptr {}, i32 {is_p})",
                    evaled[0].repr, evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            "flickFindFail" | "flickFindDie" | "flickFindDefect" | "flickFindInterrupt"
                if evaled.len() == 1 =>
            {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                Ok(Some(
                    self.emit_find_ptr_result(fname, &evaled[0], whole, ret_ty),
                ))
            }
            "flickFindError" | "flickFindErrorOption" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                Ok(Some(self.emit_find_error_val(
                    fname == "flickFindErrorOption",
                    &evaled[0],
                    whole,
                    ret_ty,
                )))
            }
            "flickFilterInterruptors" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let arg = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let has = self.fw.fresh_reg("cfi.has");
                self.fw.emit(&format!(
                    "{has} = call i1 @flick_par_exit_has_interrupts(ptr {})",
                    arg.repr
                ));
                let out = self.emit_cond_result(
                    &has,
                    whole.ty.as_ref(),
                    |this| {
                        let ids = this.fw.fresh_reg("cfi.ids");
                        this.fw.emit(&format!(
                            "{ids} = call ptr @flick_par_cause_interruptors(ptr {})",
                            arg.repr
                        ));
                        LlvmVal::new(LlvmType::Ptr, ids)
                    },
                    |this| {
                        emit_retain_val(this.catalog, this.mw, this.rt, &mut this.fw, &arg);
                        arg.clone()
                    },
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arg);
                Ok(Some(self.coerce(out, ret_ty)))
            }
            "flickStackTrace"
            | "flickInterruptorStackTrace"
            | "flickReasonStackTrace"
            | "flickFrameStack"
            | "flickFrameParent"
                if evaled.len() == 1 =>
            {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(self.emit_option_none(whole.ty.as_ref())))
            }
            "flickAnnotate" if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let ov = self.coerce(evaled[0].clone(), LlvmType::I1);
                let fr = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let cs = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("cs.ann");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_cause_annotate(i1 {}, ptr {}, ptr {})",
                    ov.repr, fr.repr, cs.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &fr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cs);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            "flickFrameName" if evaled.len() == 1 => {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(self.rt.emit_utf16_literal(self.mw, &mut self.fw, "")))
            }
            _ => Ok(None),
        }
    }
}
