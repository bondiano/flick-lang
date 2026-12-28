//! Extended stdlib & global math foreign intrinsics (`seqOfList`, `stringToNumber`,
//! `Ref`, `Math.*`, `Number`, `intTruncate`, `Host.*`) for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{Binding, ItemKind};

use super::closure::lower_closure_call;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::LlvmType;
use super::unboxed::emit_extract_unboxed_field;

impl FnLower<'_> {
    fn lookup_foreign_global(&self, module: &str, name: &str) -> Option<String> {
        self.program.modules.iter().find_map(|m| {
            (m.name == module).then(|| {
                m.items.iter().find_map(|item| match &item.kind {
                    ItemKind::Foreign(f) if f.name == name => match &f.binding {
                        Binding::Global { name: g } => Some(g.clone()),
                        _ => None,
                    },
                    _ => None,
                })
            })?
        })
    }

    /// Lowers extended stdlib & global math foreigns (`seqOfList`, `stringToNumber`,
    /// `Ref`, `Math.*`, `Number`, `intTruncate`, `Host.*`).
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches stdlib seq, number parse, Ref, Math, and POSIX foreign bindings"
    )]
    pub(super) fn try_lower_std_ext_foreign(
        &mut self,
        module: &str,
        name: &str,
        evaled: &[LlvmVal],
        whole: &SpecExpr,
    ) -> Option<LlvmVal> {
        let ret_ty = whole.ty.as_ref();
        if let Some(global) = self.lookup_foreign_global(module, name)
            && let Some(val) = self.try_lower_global_math(&global, evaled)
        {
            return Some(val);
        }
        let (fmod, fname) = self.lookup_foreign_binding(module, name)?;
        match (fmod.as_str(), fname.as_str()) {
            ("flick:rt", "seqOfList") if evaled.len() == 1 => Some(evaled[0].clone()),
            ("flick:rt", "intTruncate") if evaled.len() == 1 => {
                let f = self.coerce(evaled[0].clone(), LlvmType::F64);
                let out = self.fw.fresh_reg("itrunc");
                self.fw
                    .emit(&format!("{out} = fptosi double {} to i32", f.repr));
                Some(LlvmVal::new(LlvmType::I32, out))
            }
            ("flick:rt", "stringToNumber" | "numberParse") if evaled.len() == 1 => {
                let s = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.rt.require_utf16(self.mw);
                self.mw.declare_extern(
                    "flick_utf16_to_f64",
                    "declare i32 @flick_utf16_to_f64(ptr nocapture readonly, ptr nocapture writeonly) nounwind",
                );
                let out_slot = self.fw.fresh_reg("s2n.out");
                self.fw.emit_alloca(&out_slot, "double");
                self.fw.emit(&format!("store double 0.0, ptr {out_slot}"));
                let ok_i = self.fw.fresh_reg("s2n.ok");
                let ok_b = self.fw.fresh_reg("s2n.b");
                self.fw.emit(&format!(
                    "{ok_i} = call i32 @flick_utf16_to_f64(ptr {}, ptr {out_slot})",
                    s.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
                self.fw.emit(&format!("{ok_b} = icmp ne i32 {ok_i}, 0"));
                let out_ty = ret_ty.map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let res_slot = self.fw.fresh_reg("s2n.res");
                self.fw.emit_alloca(&res_slot, &out_ty.ir_name());
                let lbl_some = self.fw.fresh_label("s2n.some");
                let lbl_none = self.fw.fresh_label("s2n.none");
                let lbl_end = self.fw.fresh_label("s2n.done");
                self.fw.emit_term(&format!(
                    "br i1 {ok_b}, label %{lbl_some}, label %{lbl_none}"
                ));
                self.fw.start_block(&lbl_some);
                let fv = self.fw.fresh_reg("s2n.f");
                self.fw.emit(&format!("{fv} = load double, ptr {out_slot}"));
                let some_v = self.emit_option_some(LlvmVal::new(LlvmType::F64, fv), ret_ty);
                let some_c = self.coerce(some_v, out_ty);
                self.fw.emit(&format!(
                    "store {} {}, ptr {res_slot}",
                    out_ty.ir_name(),
                    some_c.repr
                ));
                self.fw.emit_term(&format!("br label %{lbl_end}"));
                self.fw.start_block(&lbl_none);
                let none_v = self.emit_option_none(ret_ty);
                let none_c = self.coerce(none_v, out_ty);
                self.fw.emit(&format!(
                    "store {} {}, ptr {res_slot}",
                    out_ty.ir_name(),
                    none_c.repr
                ));
                self.fw.emit_term(&format!("br label %{lbl_end}"));
                self.fw.start_block(&lbl_end);
                let final_v = self.fw.fresh_reg("s2n.v");
                self.fw.emit(&format!(
                    "{final_v} = load {}, ptr {res_slot}",
                    out_ty.ir_name()
                ));
                Some(LlvmVal::new(out_ty, final_v))
            }
            ("flick:rt", "refMake") if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                self.mw.declare_extern(
                    "flick_ref_make_ptr",
                    "declare noalias ptr @flick_ref_make_ptr(ptr) nounwind",
                );
                let boxed = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("ref.new");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_ref_make_ptr(ptr {})",
                    boxed.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("flick:rt", "refGet") if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                self.mw.declare_extern(
                    "flick_ref_get_ptr",
                    "declare ptr @flick_ref_get_ptr(ptr nocapture readonly) nounwind",
                );
                let r = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("ref.get");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_ref_get_ptr(ptr {})",
                    r.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
                let rty = ret_ty.map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                Some(self.coerce(LlvmVal::new(LlvmType::Ptr, out), rty))
            }
            ("flick:rt", "refSet") if evaled.len() == 2 => {
                self.rt.require_array(self.mw);
                self.mw.declare_extern(
                    "flick_ref_set_ptr",
                    "declare void @flick_ref_set_ptr(ptr, ptr) nounwind",
                );
                let r = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let v = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                self.fw.emit(&format!(
                    "call void @flick_ref_set_ptr(ptr {}, ptr {})",
                    r.repr, v.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
                Some(LlvmVal::unit())
            }
            ("flick:rt", "refSame") if evaled.len() == 2 => {
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let b = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let eq = self.fw.fresh_reg("ref.eq");
                self.fw
                    .emit(&format!("{eq} = icmp eq ptr {}, {}", a.repr, b.repr));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &b);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &a);
                Some(LlvmVal::new(LlvmType::I1, eq))
            }
            ("flick:rt", "refModify") if evaled.len() == 2 => {
                self.rt.require_array(self.mw);
                self.mw.declare_extern(
                    "flick_ref_get_ptr",
                    "declare ptr @flick_ref_get_ptr(ptr nocapture readonly) nounwind",
                );
                self.mw.declare_extern(
                    "flick_ref_set_ptr",
                    "declare void @flick_ref_set_ptr(ptr, ptr) nounwind",
                );
                let r = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let f = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let cur = self.fw.fresh_reg("ref.cur");
                self.fw.emit(&format!(
                    "{cur} = call ptr @flick_ref_get_ptr(ptr {})",
                    r.repr
                ));
                let pair = lower_closure_call(
                    self,
                    &f,
                    &[LlvmVal::new(LlvmType::Ptr, cur)],
                    LlvmType::Ptr,
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &f);
                let (res_v, next_v) = if let LlvmType::Agg(agg_id) = pair.ty {
                    let a =
                        emit_extract_unboxed_field(self.catalog, &mut self.fw, &pair, agg_id, 0, 0);
                    let b =
                        emit_extract_unboxed_field(self.catalog, &mut self.fw, &pair, agg_id, 0, 1);
                    if self.catalog.is_managed(a.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &a);
                    }
                    if self.catalog.is_managed(b.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &b);
                    }
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &pair);
                    (a, b)
                } else {
                    let ftypes = [LlvmType::Ptr, LlvmType::Ptr];
                    let a = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        &pair,
                        &ftypes,
                        0,
                    );
                    let b = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        &pair,
                        &ftypes,
                        1,
                    );
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &a);
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &b);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &pair);
                    (a, b)
                };
                let next_ptr = self.coerce(next_v, LlvmType::Ptr);
                self.fw.emit(&format!(
                    "call void @flick_ref_set_ptr(ptr {}, ptr {})",
                    r.repr, next_ptr.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
                let rty = ret_ty.map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                Some(self.coerce(res_v, rty))
            }
            ("flick:rt", "stdoutLine")
                if evaled.len() == 1 && self.rt.profile.supports_posix_host =>
            {
                let s = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.rt.emit_posix_println_utf16(self.mw, &mut self.fw, &s);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
                Some(LlvmVal::unit())
            }
            ("flick:rt", "stderrLine")
                if evaled.len() == 1 && self.rt.profile.supports_posix_host =>
            {
                let s = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.rt.usage.mark_posix();
                self.rt.require_utf16(self.mw);
                self.mw.declare_extern(
                    "flick_posix_eprintln_utf16",
                    "declare i32 @flick_posix_eprintln_utf16(ptr nocapture readonly) nounwind",
                );
                self.fw.emit(&format!(
                    "call i32 @flick_posix_eprintln_utf16(ptr {})",
                    s.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
                Some(LlvmVal::unit())
            }
            ("flick:rt", "stdoutWrite")
                if evaled.len() == 1 && self.rt.profile.supports_posix_host =>
            {
                let s = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.rt.usage.mark_posix();
                self.rt.require_utf16(self.mw);
                self.mw.declare_extern(
                    "flick_posix_write_stdout_utf16",
                    "declare i32 @flick_posix_write_stdout_utf16(ptr nocapture readonly) nounwind",
                );
                self.fw.emit(&format!(
                    "call i32 @flick_posix_write_stdout_utf16(ptr {})",
                    s.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
                Some(LlvmVal::unit())
            }
            ("flick:rt", "platformEnv")
                if evaled.len() == 1 && self.rt.profile.supports_posix_host =>
            {
                let s = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.emit_posix_env_lookup(&s, ret_ty);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
                Some(out)
            }
            ("flick:rt", "platformArgs") if self.rt.profile.supports_posix_host => {
                Some(self.emit_posix_args())
            }
            ("flick:Clock", "flickCurrentTimeMillis") if self.rt.profile.supports_posix_host => {
                self.rt.usage.mark_posix();
                self.mw.declare_extern(
                    "flick_posix_current_time_millis",
                    "declare double @flick_posix_current_time_millis() nounwind",
                );
                let out = self.fw.fresh_reg("nowms");
                self.fw.emit(&format!(
                    "{out} = call double @flick_posix_current_time_millis()"
                ));
                Some(LlvmVal::new(LlvmType::F64, out))
            }
            ("flick:Random", "flickNext") if self.rt.profile.supports_posix_host => {
                self.rt.usage.mark_posix();
                self.mw.declare_extern(
                    "flick_posix_random_next",
                    "declare double @flick_posix_random_next() nounwind",
                );
                let out = self.fw.fresh_reg("rnd");
                self.fw
                    .emit(&format!("{out} = call double @flick_posix_random_next()"));
                Some(LlvmVal::new(LlvmType::F64, out))
            }
            _ => None,
        }
    }

    fn try_lower_global_math(&mut self, global: &str, evaled: &[LlvmVal]) -> Option<LlvmVal> {
        if global == "BigInt" && evaled.len() == 1 {
            return Some(self.emit_int_to_bigint(&evaled[0], None));
        }
        if global == "String" && evaled.len() == 1 && evaled[0].ty == LlvmType::Ptr {
            return Some(self.emit_bigint_to_string(&evaled[0]));
        }
        if global == "Number" && evaled.len() == 1 {
            let v = &evaled[0];
            return match v.ty {
                LlvmType::Ptr => Some(self.emit_bigint_to_f64(v)),
                LlvmType::F64 => Some(v.clone()),
                LlvmType::F32 => {
                    let r = self.fw.fresh_reg("fext");
                    self.fw
                        .emit(&format!("{r} = fpext float {} to double", v.repr));
                    Some(LlvmVal::new(LlvmType::F64, r))
                }
                t if t.int_bits().is_some() => {
                    let r = self.fw.fresh_reg("itof");
                    self.fw.emit(&format!(
                        "{r} = sitofp {} {} to double",
                        t.ir_name(),
                        v.repr
                    ));
                    Some(LlvmVal::new(LlvmType::F64, r))
                }
                _ => None,
            };
        }
        let unary_intrinsic = match global {
            "Math.floor" => Some("llvm.floor.f64"),
            "Math.ceil" => Some("llvm.ceil.f64"),
            "Math.round" => Some("llvm.round.f64"),
            "Math.trunc" => Some("llvm.trunc.f64"),
            "Math.abs" => Some("llvm.fabs.f64"),
            "Math.sqrt" => Some("llvm.sqrt.f64"),
            "Math.log" => Some("llvm.log.f64"),
            "Math.exp" => Some("llvm.exp.f64"),
            "Math.sin" => Some("llvm.sin.f64"),
            "Math.cos" => Some("llvm.cos.f64"),
            _ => None,
        };
        if let Some(intr) = unary_intrinsic
            && evaled.len() == 1
        {
            let x = self.coerce(evaled[0].clone(), LlvmType::F64);
            self.mw.declare_extern(
                intr,
                &format!("declare double @{intr}(double) nounwind willreturn"),
            );
            let r = self.fw.fresh_reg("mfn");
            self.fw
                .emit(&format!("{r} = call double @{intr}(double {})", x.repr));
            return Some(LlvmVal::new(LlvmType::F64, r));
        }
        if global == "Math.pow" && evaled.len() == 2 {
            let x = self.coerce(evaled[0].clone(), LlvmType::F64);
            let y = self.coerce(evaled[1].clone(), LlvmType::F64);
            self.mw.declare_extern(
                "llvm.pow.f64",
                "declare double @llvm.pow.f64(double, double) nounwind willreturn",
            );
            let r = self.fw.fresh_reg("mpow");
            self.fw.emit(&format!(
                "{r} = call double @llvm.pow.f64(double {}, double {})",
                x.repr, y.repr
            ));
            return Some(LlvmVal::new(LlvmType::F64, r));
        }
        None
    }
}
