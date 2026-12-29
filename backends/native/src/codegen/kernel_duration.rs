//! Exact millisecond / nanosecond / infinite `Duration` kernel dispatch
//! (`"flick:rt"` `duration*` and `"flick:Duration"` `*`) for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::IrType;

use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};

impl FnLower<'_> {
    fn require_duration_decls(&mut self) {
        self.rt.usage.mark_duration();
        self.rt.require_bigint(self.mw);
        for (sym, decl) in [
            (
                "flick_dur_zero",
                "declare noalias ptr @flick_dur_zero() nounwind",
            ),
            (
                "flick_dur_infinity",
                "declare noalias ptr @flick_dur_infinity() nounwind",
            ),
            (
                "flick_dur_from_unit",
                "declare ptr @flick_dur_from_unit(double, double, ptr, ptr) nounwind",
            ),
            (
                "flick_dur_from_nanos",
                "declare ptr @flick_dur_from_nanos(ptr nocapture readonly, ptr) nounwind",
            ),
            (
                "flick_dur_from_micros",
                "declare ptr @flick_dur_from_micros(ptr nocapture readonly, ptr) nounwind",
            ),
            (
                "flick_dur_from_input",
                "declare ptr @flick_dur_from_input(ptr nocapture readonly, ptr) nounwind",
            ),
            (
                "flick_dur_tag",
                "declare i32 @flick_dur_tag(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dur_raw_millis",
                "declare double @flick_dur_raw_millis(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dur_raw_nanos",
                "declare noalias ptr @flick_dur_raw_nanos(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dur_is_finite",
                "declare i32 @flick_dur_is_finite(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dur_is_zero",
                "declare i32 @flick_dur_is_zero(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dur_is_positive",
                "declare i32 @flick_dur_is_positive(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dur_to_millis_opt",
                "declare i32 @flick_dur_to_millis_opt(ptr nocapture readonly, ptr) nounwind",
            ),
            (
                "flick_dur_to_nanos_opt",
                "declare ptr @flick_dur_to_nanos_opt(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dur_to_hr_time",
                "declare i32 @flick_dur_to_hr_time(ptr nocapture readonly, ptr, ptr) nounwind",
            ),
            (
                "flick_dur_parts",
                "declare void @flick_dur_parts(ptr nocapture readonly, ptr) nounwind",
            ),
            (
                "flick_dur_add",
                "declare noalias ptr @flick_dur_add(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dur_sub",
                "declare ptr @flick_dur_sub(ptr nocapture readonly, ptr nocapture readonly, ptr) nounwind",
            ),
            (
                "flick_dur_times",
                "declare ptr @flick_dur_times(ptr nocapture readonly, double, ptr) nounwind",
            ),
            (
                "flick_dur_divide",
                "declare ptr @flick_dur_divide(ptr nocapture readonly, double, ptr) nounwind",
            ),
            (
                "flick_dur_cmp",
                "declare i32 @flick_dur_cmp(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dur_format",
                "declare noalias ptr @flick_dur_format(ptr nocapture readonly) nounwind",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    /// Lowers all `"flick:Duration"` and `"flick:rt"` `duration*` kernel calls.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches complete Duration constructor, conversion, arithmetic, and comparison surface"
    )]
    pub(super) fn try_lower_duration_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        whole: &SpecExpr,
    ) -> Option<LlvmVal> {
        let is_dur =
            fmod == "flick:Duration" || (fmod == "flick:rt" && fname.starts_with("duration"));
        if !is_dur {
            return None;
        }
        self.require_duration_decls();
        let ret_ty = whole.ty.as_ref();
        let ret_llvm = llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, ret_ty);
        match (fmod, fname) {
            ("flick:rt", "durationZero") if evaled.is_empty() => {
                let r = self.fw.fresh_reg("dur.z");
                self.fw.emit(&format!("{r} = call ptr @flick_dur_zero()"));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            ("flick:rt", "durationInfinity") if evaled.is_empty() => {
                let r = self.fw.fresh_reg("dur.inf");
                self.fw
                    .emit(&format!("{r} = call ptr @flick_dur_infinity()"));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            ("flick:rt", "durationMillis" | "durationSeconds" | "durationMinutes")
            | ("flick:Duration", "flickHours" | "flickDays" | "flickWeeks")
                if evaled.len() == 1 =>
            {
                let (mult, unit): (f64, &str) = match fname {
                    "durationMillis" => (1.0, "millis"),
                    "durationSeconds" => (1000.0, "seconds"),
                    "durationMinutes" => (60000.0, "minutes"),
                    "flickHours" => (3_600_000.0, "hours"),
                    "flickDays" => (86_400_000.0, "days"),
                    _ => (604_800_000.0, "weeks"),
                };
                let x = self.coerce(evaled[0].clone(), LlvmType::F64);
                let ustr = self.intern_cstr(unit);
                let eslot = self.fw.fresh_reg("dur.es");
                self.fw.emit_alloca(&eslot, "ptr");
                let r = self.fw.fresh_reg("dur.u");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_dur_from_unit(double {}, double {mult:.1}, ptr {ustr}, ptr {eslot})",
                    x.repr
                ));
                Some(self.emit_dur_result(&r, &eslot, ret_ty))
            }
            ("flick:rt", "durationNanos") | ("flick:Duration", "flickMicros")
                if evaled.len() == 1 =>
            {
                let bi = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let eslot = self.fw.fresh_reg("dur.es");
                self.fw.emit_alloca(&eslot, "ptr");
                let sym = if fname == "durationNanos" {
                    "flick_dur_from_nanos"
                } else {
                    "flick_dur_from_micros"
                };
                let r = self.fw.fresh_reg("dur.bi");
                self.fw.emit(&format!(
                    "{r} = call ptr @{sym}(ptr {}, ptr {eslot})",
                    bi.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &bi);
                Some(self.emit_dur_result(&r, &eslot, ret_ty))
            }
            ("flick:Duration", "flickFromInput") if evaled.len() == 1 => {
                let s = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let eslot = self.fw.fresh_reg("dur.es");
                self.fw.emit_alloca(&eslot, "ptr");
                let r = self.fw.fresh_reg("dur.in");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_dur_from_input(ptr {}, ptr {eslot})",
                    s.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
                Some(self.emit_dur_result(&r, &eslot, ret_ty))
            }
            ("flick:rt", "durationIsFinite") | ("flick:Duration", "isZero" | "isPositive")
                if evaled.len() == 1 =>
            {
                let d = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let sym = match fname {
                    "durationIsFinite" => "flick_dur_is_finite",
                    "isZero" => "flick_dur_is_zero",
                    _ => "flick_dur_is_positive",
                };
                let i = self.fw.fresh_reg("dur.p");
                let b = self.fw.fresh_reg("dur.pb");
                self.fw
                    .emit(&format!("{i} = call i32 @{sym}(ptr {})", d.repr));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                self.fw.emit(&format!("{b} = icmp ne i32 {i}, 0"));
                Some(LlvmVal::new(LlvmType::I1, b))
            }
            ("flick:rt", "durationToMillis")
            | (
                "flick:Duration",
                "flickToSeconds" | "flickToMinutes" | "flickToHours" | "flickToDays"
                | "flickToWeeks",
            ) if evaled.len() == 1 => {
                let div: Option<f64> = match fname {
                    "durationToMillis" => None,
                    "flickToSeconds" => Some(1000.0),
                    "flickToMinutes" => Some(60000.0),
                    "flickToHours" => Some(3_600_000.0),
                    "flickToDays" => Some(86_400_000.0),
                    _ => Some(604_800_000.0),
                };
                let d = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let slot = self.fw.fresh_reg("dur.ms");
                self.fw.emit_alloca(&slot, "double");
                let ok_i = self.fw.fresh_reg("dur.oki");
                let ok_b = self.fw.fresh_reg("dur.okb");
                self.fw.emit(&format!(
                    "{ok_i} = call i32 @flick_dur_to_millis_opt(ptr {}, ptr {slot})",
                    d.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                self.fw.emit(&format!("{ok_b} = icmp ne i32 {ok_i}, 0"));
                Some(self.emit_cond_option(&ok_b, ret_ty, |this| {
                    let ms = this.fw.fresh_reg("dur.msv");
                    this.fw.emit(&format!("{ms} = load double, ptr {slot}"));
                    if let Some(scale) = div {
                        let q = this.fw.fresh_reg("dur.q");
                        this.fw.emit(&format!("{q} = fdiv double {ms}, {scale:.1}"));
                        LlvmVal::new(LlvmType::F64, q)
                    } else {
                        LlvmVal::new(LlvmType::F64, ms)
                    }
                }))
            }
            ("flick:Duration", "toNanos") if evaled.len() == 1 => {
                let d = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let ns = self.fw.fresh_reg("dur.ns");
                let ok = self.fw.fresh_reg("dur.nsok");
                self.fw.emit(&format!(
                    "{ns} = call ptr @flick_dur_to_nanos_opt(ptr {})",
                    d.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                self.fw.emit(&format!("{ok} = icmp ne ptr {ns}, null"));
                Some(
                    self.emit_cond_option(&ok, ret_ty, |_| LlvmVal::new(LlvmType::Ptr, ns.clone())),
                )
            }
            ("flick:Duration", "flickToHrTime") if evaled.len() == 1 => {
                let d = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let s_slot = self.fw.fresh_reg("dur.hrs");
                let n_slot = self.fw.fresh_reg("dur.hrn");
                self.fw.emit_alloca(&s_slot, "double");
                self.fw.emit_alloca(&n_slot, "double");
                let ok_i = self.fw.fresh_reg("dur.hroki");
                let ok_b = self.fw.fresh_reg("dur.hrokb");
                self.fw.emit(&format!(
                    "{ok_i} = call i32 @flick_dur_to_hr_time(ptr {}, ptr {s_slot}, ptr {n_slot})",
                    d.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                self.fw.emit(&format!("{ok_b} = icmp ne i32 {ok_i}, 0"));
                let pair_ty = ret_ty.and_then(|t| match &**t {
                    IrType::Named { args, .. } => args.first(),
                    _ => None,
                });
                Some(self.emit_cond_option(&ok_b, ret_ty, |this| {
                    let sv = this.fw.fresh_reg("dur.sv");
                    let nv = this.fw.fresh_reg("dur.nv");
                    this.fw.emit(&format!("{sv} = load double, ptr {s_slot}"));
                    this.fw.emit(&format!("{nv} = load double, ptr {n_slot}"));
                    this.emit_pair(
                        LlvmVal::new(LlvmType::F64, sv),
                        LlvmVal::new(LlvmType::F64, nv),
                        pair_ty,
                    )
                }))
            }
            ("flick:Duration", "parts") if evaled.len() == 1 => {
                let d = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                Some(self.emit_dur_parts_record(&d, whole))
            }
            ("flick:Duration", "match") if evaled.len() == 2 => {
                let d = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                Some(self.emit_dur_match(&evaled[0], &d, ret_llvm))
            }
            ("flick:Duration", "flickMatchPair") if evaled.len() == 3 => {
                let that = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let self_d = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                Some(self.emit_dur_match_pair(&that, &evaled[1], &self_d, ret_llvm))
            }
            ("flick:rt", "durationAdd") if evaled.len() == 2 => {
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let b = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("dur.add");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_dur_add(ptr {}, ptr {})",
                    a.repr, b.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &a);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &b);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("flick:Duration", "flickSubtract") if evaled.len() == 2 => {
                let that = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let self_d = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let eslot = self.fw.fresh_reg("dur.es");
                self.fw.emit_alloca(&eslot, "ptr");
                let r = self.fw.fresh_reg("dur.sub");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_dur_sub(ptr {}, ptr {}, ptr {eslot})",
                    self_d.repr, that.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &self_d);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &that);
                Some(self.emit_dur_result(&r, &eslot, ret_ty))
            }
            ("flick:Duration", "flickTimes" | "flickDivide") if evaled.len() == 2 => {
                let k = self.coerce(evaled[0].clone(), LlvmType::F64);
                let self_d = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let eslot = self.fw.fresh_reg("dur.es");
                self.fw.emit_alloca(&eslot, "ptr");
                let sym = if fname == "flickTimes" {
                    "flick_dur_times"
                } else {
                    "flick_dur_divide"
                };
                let r = self.fw.fresh_reg("dur.sc");
                self.fw.emit(&format!(
                    "{r} = call ptr @{sym}(ptr {}, double {}, ptr {eslot})",
                    self_d.repr, k.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &self_d);
                Some(self.emit_dur_result(&r, &eslot, ret_ty))
            }
            ("flick:Duration", "min" | "max") if evaled.len() == 2 => {
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let b = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let c = self.fw.fresh_reg("dur.mm");
                self.fw.emit(&format!(
                    "{c} = call i32 @flick_dur_cmp(ptr {}, ptr {})",
                    a.repr, b.repr
                ));
                let pred = if fname == "min" { "sle" } else { "sge" };
                let pick_a = self.fw.fresh_reg("dur.pa");
                self.fw.emit(&format!("{pick_a} = icmp {pred} i32 {c}, 0"));
                let keep = self.fw.fresh_reg("dur.kp");
                let drop_v = self.fw.fresh_reg("dur.dr");
                self.fw.emit(&format!(
                    "{keep} = select i1 {pick_a}, ptr {}, ptr {}",
                    a.repr, b.repr
                ));
                self.fw.emit(&format!(
                    "{drop_v} = select i1 {pick_a}, ptr {}, ptr {}",
                    b.repr, a.repr
                ));
                emit_release_val(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &LlvmVal::new(LlvmType::Ptr, drop_v),
                );
                Some(LlvmVal::new(LlvmType::Ptr, keep))
            }
            ("flick:Duration", "clamp") if evaled.len() == 2 => {
                Some(self.emit_dur_clamp(&evaled[0], &evaled[1]))
            }
            ("flick:Duration", "between") if evaled.len() == 2 => {
                Some(self.emit_dur_between(&evaled[0], &evaled[1]))
            }
            (
                "flick:Duration",
                "isLessThan" | "isLessThanOrEqualTo" | "isGreaterThan" | "isGreaterThanOrEqualTo",
            ) if evaled.len() == 2 => {
                let c = self.emit_dur_cmp_release(&evaled[1], &evaled[0]);
                let pred = match fname {
                    "isLessThan" => "slt",
                    "isLessThanOrEqualTo" => "sle",
                    "isGreaterThan" => "sgt",
                    _ => "sge",
                };
                let b = self.fw.fresh_reg("dur.rel");
                self.fw.emit(&format!("{b} = icmp {pred} i32 {c}, 0"));
                Some(LlvmVal::new(LlvmType::I1, b))
            }
            ("flick:rt", "durationCompare") if evaled.len() == 2 => {
                let c = self.emit_dur_cmp_release(&evaled[0], &evaled[1]);
                let ord = self.fw.fresh_reg("dur.ord");
                self.fw.emit(&format!("{ord} = add i32 {c}, 1"));
                Some(self.coerce(LlvmVal::new(LlvmType::I32, ord), ret_llvm))
            }
            ("flick:rt", "durationFormat") if evaled.len() == 1 => {
                let d = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let s = self.fw.fresh_reg("dur.fmt");
                self.fw
                    .emit(&format!("{s} = call ptr @flick_dur_format(ptr {})", d.repr));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                Some(LlvmVal::new(LlvmType::Ptr, s))
            }
            _ => None,
        }
    }
}
