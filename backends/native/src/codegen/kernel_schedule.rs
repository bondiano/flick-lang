//! `Schedule.*` and `Effect.repeat`/`retry`/`schedule`/`schedule_from` lowering.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::IrType;

use super::CodegenError;
use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::kernel_effect_tramp::coerce_in_fw;
use super::kernel_par_tramp::{pack_to_i64, unpack_from_i64};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "declares Schedule and Effect.repeat/retry/schedule C99 externs"
    )]
    fn require_schedule_decls(&mut self) {
        self.rt.require_par_stream(self.mw);
        for (sym, decl) in [
            (
                "flick_sched_forever",
                "declare noalias ptr @flick_sched_forever() nounwind",
            ),
            (
                "flick_sched_once",
                "declare noalias ptr @flick_sched_once() nounwind",
            ),
            (
                "flick_sched_identity",
                "declare noalias ptr @flick_sched_identity() nounwind",
            ),
            (
                "flick_sched_recurs",
                "declare noalias ptr @flick_sched_recurs(i32) nounwind",
            ),
            (
                "flick_sched_spaced",
                "declare noalias ptr @flick_sched_spaced(ptr) nounwind",
            ),
            (
                "flick_sched_fixed",
                "declare noalias ptr @flick_sched_fixed(ptr) nounwind",
            ),
            (
                "flick_sched_windowed",
                "declare noalias ptr @flick_sched_windowed(ptr) nounwind",
            ),
            (
                "flick_sched_duration",
                "declare noalias ptr @flick_sched_duration(ptr) nounwind",
            ),
            (
                "flick_sched_during",
                "declare noalias ptr @flick_sched_during(ptr) nounwind",
            ),
            (
                "flick_sched_exponential",
                "declare noalias ptr @flick_sched_exponential(ptr, double) nounwind",
            ),
            (
                "flick_sched_fibonacci",
                "declare noalias ptr @flick_sched_fibonacci(ptr) nounwind",
            ),
            (
                "flick_sched_jittered",
                "declare noalias ptr @flick_sched_jittered(ptr) nounwind",
            ),
            (
                "flick_sched_passthrough",
                "declare noalias ptr @flick_sched_passthrough(ptr) nounwind",
            ),
            (
                "flick_sched_concat",
                "declare noalias ptr @flick_sched_concat(ptr, ptr) nounwind",
            ),
            (
                "flick_sched_concat_result",
                "declare noalias ptr @flick_sched_concat_result(ptr, ptr, i32, i32) nounwind",
            ),
            (
                "flick_sched_combine",
                "declare noalias ptr @flick_sched_combine(ptr, i32) nounwind",
            ),
            (
                "flick_sched_up_to",
                "declare noalias ptr @flick_sched_up_to(i32, ptr, i32, i32, ptr) nounwind",
            ),
            (
                "flick_sched_map",
                "declare noalias ptr @flick_sched_map(ptr, ptr, i32, ptr) nounwind",
            ),
            (
                "flick_sched_tap",
                "declare noalias ptr @flick_sched_tap(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_sched_while",
                "declare noalias ptr @flick_sched_while(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_sched_add_delay",
                "declare noalias ptr @flick_sched_add_delay(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_sched_modify_delay",
                "declare noalias ptr @flick_sched_modify_delay(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_effect_repeat",
                "declare i64 @flick_effect_repeat(ptr, ptr, ptr, i32)",
            ),
            (
                "flick_effect_repeat_or_else",
                "declare i64 @flick_effect_repeat_or_else(ptr, ptr, ptr, ptr, ptr, i32)",
            ),
            (
                "flick_effect_retry",
                "declare i64 @flick_effect_retry(ptr, ptr, ptr, i32)",
            ),
            (
                "flick_effect_retry_or_else",
                "declare i64 @flick_effect_retry_or_else(ptr, ptr, ptr, ptr, ptr, i32)",
            ),
            (
                "flick_effect_schedule_from",
                "declare i64 @flick_effect_schedule_from(i64, i32, ptr, ptr, ptr, i32)",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    fn emit_eff_binary_tramp(
        &mut self,
        a_ty: LlvmType,
        b_ty: LlvmType,
        cb_p0: LlvmType,
        cb_p1: LlvmType,
        cb_ret: LlvmType,
        out_ty: LlvmType,
    ) -> String {
        let name = self.fresh_tramp_name("eff_bin", "<eff:bin>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let a0 = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%a", a_ty, true);
        let b0 = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%b", b_ty, true);
        let ac = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a0, cb_p0);
        let bc = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, b0, cb_p1);
        let res = super::closure::emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &cl,
            &[ac, bc],
            cb_ret,
        );
        let rc = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, res, out_ty);
        let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut fw, &rc);
        fw.emit_term(&format!("ret i64 {bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{name}(ptr %cl, i64 %a, i64 %b) {{\n{fw}}}"
        ));
        name
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches all Schedule constructors/combinators and Effect.repeat/retry/schedule"
    )]
    pub(super) fn try_lower_schedule_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let ret_ty = whole.ty.as_ref();
        let ret_llvm = llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, ret_ty);
        match (fmod, fname) {
            ("flick:Schedule", "forever" | "once" | "identity") if evaled.len() <= 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_schedule_decls();
                let sym = match fname {
                    "once" => "flick_sched_once",
                    "identity" => "flick_sched_identity",
                    _ => "flick_sched_forever",
                };
                let out = self.fw.fresh_reg("sch.c0");
                self.fw.emit(&format!("{out} = call ptr @{sym}()"));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Schedule", "recurs") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_schedule_decls();
                let n = self.coerce(evaled[0].clone(), LlvmType::I32);
                let out = self.fw.fresh_reg("sch.rec");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_sched_recurs(i32 {})",
                    n.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            (
                "flick:Schedule",
                "spaced" | "fixed" | "windowed" | "duration" | "during" | "fibonacci" | "jittered"
                | "passthrough",
            ) if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_schedule_decls();
                let sym = match fname {
                    "spaced" => "flick_sched_spaced",
                    "fixed" => "flick_sched_fixed",
                    "windowed" => "flick_sched_windowed",
                    "duration" => "flick_sched_duration",
                    "during" => "flick_sched_during",
                    "fibonacci" => "flick_sched_fibonacci",
                    "jittered" => "flick_sched_jittered",
                    _ => "flick_sched_passthrough",
                };
                let arg = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("sch.c1");
                self.fw
                    .emit(&format!("{out} = call ptr @{sym}(ptr {})", arg.repr));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Schedule", "exponential") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_schedule_decls();
                let base = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let fac = self.coerce(evaled[1].clone(), LlvmType::F64);
                let out = self.fw.fresh_reg("sch.exp");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_sched_exponential(ptr {}, double {})",
                    base.repr, fac.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Schedule", "concat" | "concatResult") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_schedule_decls();
                let out = self.fw.fresh_reg("sch.cc");
                if fname == "concat" {
                    self.fw.emit(&format!(
                        "{out} = call ptr @flick_sched_concat(ptr {}, ptr {})",
                        evaled[0].repr, evaled[1].repr
                    ));
                } else {
                    let ok_tag = self.result_ctor_tag("Ok").unwrap_or(0);
                    let err_tag = self.result_ctor_tag("Err").unwrap_or(1);
                    self.fw.emit(&format!(
                        "{out} = call ptr @flick_sched_concat_result(ptr {}, ptr {}, i32 {ok_tag}, i32 {err_tag})",
                        evaled[0].repr, evaled[1].repr
                    ));
                }
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Schedule", "max" | "min") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_schedule_decls();
                let is_max = i32::from(fname == "max");
                let out = self.fw.fresh_reg("sch.mm");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_sched_combine(ptr {}, i32 {is_max})",
                    evaled[0].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Schedule", "flickUpTo") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_schedule_decls();
                let some_tag = self.option_ctor_tag_pub("Some").unwrap_or(1);
                let dur_opt =
                    self.extract_named_record_field(&evaled[0], "duration", 0, LlvmType::Ptr);
                let tm_opt = self.extract_named_record_field(&evaled[0], "times", 1, LlvmType::Ptr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let has_dur_b = self.emit_adt_has_tag(&dur_opt, some_tag);
                let has_dur_i = self.fw.fresh_reg("sut.hd");
                self.fw
                    .emit(&format!("{has_dur_i} = zext i1 {} to i32", has_dur_b.repr));
                let dur_v = self.emit_cond_phi(
                    &has_dur_b.repr,
                    LlvmType::Ptr,
                    "sutd",
                    |this| this.emit_adt_payload_owned(&dur_opt, some_tag, LlvmType::Ptr),
                    |_| LlvmVal::new(LlvmType::Ptr, "null"),
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &dur_opt);
                let has_times_b = self.emit_adt_has_tag(&tm_opt, some_tag);
                let has_times_i = self.fw.fresh_reg("sut.ht");
                self.fw.emit(&format!(
                    "{has_times_i} = zext i1 {} to i32",
                    has_times_b.repr
                ));
                let tm_v = self.emit_cond_phi(
                    &has_times_b.repr,
                    LlvmType::I32,
                    "sutt",
                    |this| this.emit_adt_payload_owned(&tm_opt, some_tag, LlvmType::I32),
                    |_| LlvmVal::new(LlvmType::I32, "0"),
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &tm_opt);
                let out = self.fw.fresh_reg("sch.ut");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_sched_up_to(i32 {has_dur_i}, ptr {}, i32 {has_times_i}, i32 {}, ptr {})",
                    dur_v.repr, tm_v.repr, evaled[1].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Schedule", "map" | "tap" | "while" | "addDelay" | "modifyDelay")
                if evaled.len() == 2 =>
            {
                self.ensure_posix_par(whole.span)?;
                self.require_schedule_decls();
                let exp_out = match fname {
                    "while" => LlvmType::I1,
                    "tap" => LlvmType::I32,
                    "addDelay" | "modifyDelay" => LlvmType::Ptr,
                    _ => ret_ty
                        .and_then(|t| match &**t {
                            IrType::Named { args, .. } => args.last(),
                            _ => None,
                        })
                        .map_or(LlvmType::Ptr, |t| {
                            self.catalog.resolve_type(self.program, t)
                        }),
                };
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, exp_out);
                let tr = self.emit_eff_unary_tramp(LlvmType::Ptr, cb_p, cb_r, exp_out);
                let out = self.fw.fresh_reg("sch.cb");
                if fname == "map" {
                    let is_ptr = u32::from(matches!(exp_out, LlvmType::Ptr | LlvmType::Agg(_)));
                    self.fw.emit(&format!(
                        "{out} = call ptr @flick_sched_map(ptr @{tr}, ptr {}, i32 {is_ptr}, ptr {})",
                        evaled[0].repr, evaled[1].repr
                    ));
                } else {
                    let sym = match fname {
                        "tap" => "flick_sched_tap",
                        "while" => "flick_sched_while",
                        "addDelay" => "flick_sched_add_delay",
                        _ => "flick_sched_modify_delay",
                    };
                    self.fw.emit(&format!(
                        "{out} = call ptr @{sym}(ptr @{tr}, ptr {}, ptr {})",
                        evaled[0].repr, evaled[1].repr
                    ));
                }
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Effect", "repeat" | "retry" | "schedule") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_schedule_decls();
                let task_ty = self.resolve_eff_value_ty(raw_args[1], ret_llvm);
                let task_is_ptr = u32::from(matches!(task_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let tr = self.emit_eff_thunk_tramp(task_ty);
                let bits = self.fw.fresh_reg("eff.sr");
                if fname == "schedule" {
                    self.fw.emit(&format!(
                        "{bits} = call i64 @flick_effect_schedule_from(i64 0, i32 0, ptr {}, ptr @{tr}, ptr {}, i32 {task_is_ptr})",
                        evaled[0].repr, evaled[1].repr
                    ));
                } else {
                    let sym = if fname == "repeat" {
                        "flick_effect_repeat"
                    } else {
                        "flick_effect_retry"
                    };
                    self.fw.emit(&format!(
                        "{bits} = call i64 @{sym}(ptr {}, ptr @{tr}, ptr {}, i32 {task_is_ptr})",
                        evaled[0].repr, evaled[1].repr
                    ));
                }
                Ok(Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_llvm,
                    true,
                )))
            }
            ("flick:Effect", "repeatOrElse" | "retryOrElse") if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_schedule_decls();
                let task_ty = self.resolve_eff_value_ty(raw_args[2], ret_llvm);
                let task_is_ptr = u32::from(matches!(task_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let tr = self.emit_eff_thunk_tramp(task_ty);
                let (p0, p1, cr) =
                    self.resolve_cb2_abi(raw_args[1], LlvmType::Ptr, LlvmType::Ptr, ret_llvm);
                let fb_tr = self.emit_eff_binary_tramp(p0, p1, p0, p1, cr, ret_llvm);
                let sym = if fname == "repeatOrElse" {
                    "flick_effect_repeat_or_else"
                } else {
                    "flick_effect_retry_or_else"
                };
                let bits = self.fw.fresh_reg("eff.sro");
                self.fw.emit(&format!(
                    "{bits} = call i64 @{sym}(ptr {}, ptr @{fb_tr}, ptr {}, ptr @{tr}, ptr {}, i32 {task_is_ptr})",
                    evaled[0].repr, evaled[1].repr, evaled[2].repr
                ));
                Ok(Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_llvm,
                    true,
                )))
            }
            ("flick:Effect", "scheduleFrom") if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_schedule_decls();
                let (init_b, init_p) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let task_ty = self.resolve_eff_value_ty(raw_args[2], ret_llvm);
                let task_is_ptr = u32::from(matches!(task_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let tr = self.emit_eff_thunk_tramp(task_ty);
                let bits = self.fw.fresh_reg("eff.sf");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_schedule_from(i64 {init_b}, i32 {init_p}, ptr {}, ptr @{tr}, ptr {}, i32 {task_is_ptr})",
                    evaled[1].repr, evaled[2].repr
                ));
                Ok(Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_llvm,
                    true,
                )))
            }
            _ => Ok(None),
        }
    }
}
