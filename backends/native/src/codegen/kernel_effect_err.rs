//! Extended `Effect.Errors` & `Effect.Core` combinators (`catch_cause_if`,
//! `tap_cause_if`, `tap_defect`, `match_cause`, `on_error_if`, `on_exit_if`,
//! `on_interrupt`, `first_success_of`, `eventually`, `with_error_reporting`).

use flick_backend_support::specialize::SpecExpr;

use super::CodegenError;
use super::closure::lower_closure_call;
use super::expr::FnLower;
use super::kernel_par_tramp::unpack_from_i64;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};

impl FnLower<'_> {
    fn require_effect_err_decls(&mut self) {
        self.require_effect_decls();
        for (sym, decl) in [
            (
                "flick_effect_catch_cause_if",
                "declare i64 @flick_effect_catch_cause_if(ptr, ptr, ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_effect_tap_cause_if",
                "declare i64 @flick_effect_tap_cause_if(ptr, ptr, ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_effect_tap_defect",
                "declare i64 @flick_effect_tap_defect(ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_effect_match_cause",
                "declare i64 @flick_effect_match_cause(ptr, ptr, ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_effect_on_exit_if",
                "declare i64 @flick_effect_on_exit_if(ptr, ptr, ptr, ptr, ptr, ptr, i32)",
            ),
            (
                "flick_effect_on_interrupt",
                "declare i64 @flick_effect_on_interrupt(ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_effect_first_success_of",
                "declare i64 @flick_effect_first_success_of(ptr, ptr, i32)",
            ),
            (
                "flick_effect_eventually",
                "declare i64 @flick_effect_eventually(ptr, ptr)",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches extended Effect.Errors and Effect.Core combinator foreigns"
    )]
    pub(super) fn try_lower_effect_err_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if fmod != "flick:Effect" {
            return Ok(None);
        }
        let ret_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        match fname {
            "flickCatchCauseIf" if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_err_decls();
                let (pp, pr) = self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, LlvmType::I1);
                let pred_fn = self.emit_eff_unary_tramp(LlvmType::Ptr, pp, pr, LlvmType::I1);
                let (cp, cr) = self.resolve_cb_param_ret(raw_args[1], LlvmType::Ptr, ret_ty);
                let cb_fn = self.emit_eff_unary_tramp(LlvmType::Ptr, cp, cr, ret_ty);
                let tk_fn = self.emit_eff_thunk_tramp(ret_ty);
                let bits = self.fw.fresh_reg("cci.v");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_catch_cause_if(ptr @{pred_fn}, ptr {}, ptr @{cb_fn}, ptr {}, ptr @{tk_fn}, ptr {})",
                    evaled[0].repr, evaled[1].repr, evaled[2].repr
                ));
                Ok(Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_ty,
                    true,
                )))
            }
            "flickTapCauseIf" | "flickOnErrorIf" if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_err_decls();
                let (pp, pr) = self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, LlvmType::I1);
                let pred_fn = self.emit_eff_unary_tramp(LlvmType::Ptr, pp, pr, LlvmType::I1);
                let (cp, cr) = self.resolve_cb_param_ret(raw_args[1], LlvmType::Ptr, LlvmType::I32);
                let cb_fn = self.emit_eff_unary_tramp(LlvmType::Ptr, cp, cr, LlvmType::I32);
                let tk_fn = self.emit_eff_thunk_tramp(ret_ty);
                let bits = self.fw.fresh_reg("tci.v");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_tap_cause_if(ptr @{pred_fn}, ptr {}, ptr @{cb_fn}, ptr {}, ptr @{tk_fn}, ptr {})",
                    evaled[0].repr, evaled[1].repr, evaled[2].repr
                ));
                Ok(Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_ty,
                    true,
                )))
            }
            "flickTapDefect" | "flickOnInterrupt" if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_err_decls();
                let (cp, cr) = self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, LlvmType::I32);
                let cb_fn = self.emit_eff_unary_tramp(LlvmType::Ptr, cp, cr, LlvmType::I32);
                let tk_fn = self.emit_eff_thunk_tramp(ret_ty);
                let sym = if fname == "flickTapDefect" {
                    "flick_effect_tap_defect"
                } else {
                    "flick_effect_on_interrupt"
                };
                let bits = self.fw.fresh_reg("td.v");
                self.fw.emit(&format!(
                    "{bits} = call i64 @{sym}(ptr @{cb_fn}, ptr {}, ptr @{tk_fn}, ptr {})",
                    evaled[0].repr, evaled[1].repr
                ));
                Ok(Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_ty,
                    true,
                )))
            }
            "flickMatchCause"
            | "flickMatchCauseEffect"
            | "flickMatchCauseEager"
            | "flickMatchCauseEffectEager"
                if evaled.len() == 3 =>
            {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_err_decls();
                let val_ty = self.resolve_eff_value_ty(raw_args[2], LlvmType::Ptr);
                let (fp, fr) = self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, ret_ty);
                let fail_fn = self.emit_eff_unary_tramp(LlvmType::Ptr, fp, fr, ret_ty);
                let (op, or) = self.resolve_cb_param_ret(raw_args[1], val_ty, ret_ty);
                let ok_fn = self.emit_eff_unary_tramp(val_ty, op, or, ret_ty);
                let tk_fn = self.emit_eff_thunk_tramp(val_ty);
                let bits = self.fw.fresh_reg("mc.v");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_match_cause(ptr @{fail_fn}, ptr {}, ptr @{ok_fn}, ptr {}, ptr @{tk_fn}, ptr {})",
                    evaled[0].repr, evaled[1].repr, evaled[2].repr
                ));
                Ok(Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_ty,
                    true,
                )))
            }
            "flickOnExitIf" if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_err_decls();
                let (pp, pr) = self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, LlvmType::I1);
                let pred_fn = self.emit_eff_unary_tramp(LlvmType::Ptr, pp, pr, LlvmType::I1);
                let (cp, cr) = self.resolve_cb_param_ret(raw_args[1], LlvmType::Ptr, LlvmType::I32);
                let cb_fn = self.emit_eff_unary_tramp(LlvmType::Ptr, cp, cr, LlvmType::I32);
                let tk_fn = self.emit_eff_thunk_tramp(LlvmType::Ptr);
                let bits = self.fw.fresh_reg("oxi.v");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_on_exit_if(ptr @{pred_fn}, ptr {}, ptr @{cb_fn}, ptr {}, ptr @{tk_fn}, ptr {}, i32 1)",
                    evaled[0].repr, evaled[1].repr, evaled[2].repr
                ));
                let raw = unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    LlvmType::Ptr,
                    true,
                );
                Ok(Some(self.coerce(raw, ret_ty)))
            }
            "flickWithErrorReporting" if evaled.len() == 2 => {
                let raw = lower_closure_call(self, &evaled[1], &[], LlvmType::Ptr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Ok(Some(self.coerce(raw, ret_ty)))
            }
            "firstSuccessOf" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_err_decls();
                let tr = self.emit_eff_thunk_tramp(ret_ty);
                let is_p = u32::from(matches!(ret_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let arr = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let bits = self.fw.fresh_reg("fso.v");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_first_success_of(ptr {}, ptr @{tr}, i32 {is_p})",
                    arr.repr
                ));
                Ok(Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_ty,
                    true,
                )))
            }
            "eventually" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_err_decls();
                let tr = self.emit_eff_thunk_tramp(ret_ty);
                let bits = self.fw.fresh_reg("ev.v");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_eventually(ptr @{tr}, ptr {})",
                    evaled[0].repr
                ));
                Ok(Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_ty,
                    true,
                )))
            }
            _ => Ok(None),
        }
    }
}
