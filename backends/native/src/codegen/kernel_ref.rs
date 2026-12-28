//! Zero-allocation unboxed scalar `Ref` (`i32`/`i64`/`f64`) and borrowed
//! `Ref.get` / `Ref.set` lowering for `flick/native`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::SpecExpr;

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
use super::types::LlvmType;

impl FnLower<'_> {
    /// Borrowed zero-allocation lowering for `Ref.get` and `Ref.set`.
    pub(super) fn try_lower_borrowed_ref_op(
        &mut self,
        fname: &str,
        args: &[&SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        match fname {
            "refGet" if args.len() == 1 => {
                self.rt.require_array(self.mw);
                let (r, rel) = self.borrow_expr(args[0], live_after)?;
                let rty = whole.ty.as_ref().map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let out = self.emit_ref_get_typed(&r, rty);
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
                }
                Ok(Some(out))
            }
            "refSet" if args.len() == 2 => {
                self.rt.require_array(self.mw);
                let mut ref_live = live_after.clone();
                collect_used_locals(args[1], &self.direct_closures, &mut ref_live);
                let (r, rel) = self.borrow_expr(args[0], &ref_live)?;
                let val = self.lower_expr_live(args[1], live_after)?;
                self.emit_ref_set_typed(&r, &val);
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
                }
                Ok(Some(LlvmVal::unit()))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn emit_ref_make_typed(&mut self, val: &LlvmVal) -> LlvmVal {
        self.rt.require_array(self.mw);
        let out = self.fw.fresh_reg("ref.new");
        match val.ty {
            LlvmType::I32 => {
                self.mw.declare_extern(
                    "flick_ref_make_i32",
                    "declare noalias ptr @flick_ref_make_i32(i32) nounwind",
                );
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_ref_make_i32(i32 {})",
                    val.repr
                ));
            }
            LlvmType::I64 => {
                self.mw.declare_extern(
                    "flick_ref_make_i64",
                    "declare noalias ptr @flick_ref_make_i64(i64) nounwind",
                );
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_ref_make_i64(i64 {})",
                    val.repr
                ));
            }
            LlvmType::F64 => {
                self.mw.declare_extern(
                    "flick_ref_make_f64",
                    "declare noalias ptr @flick_ref_make_f64(double) nounwind",
                );
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_ref_make_f64(double {})",
                    val.repr
                ));
            }
            _ => {
                self.mw.declare_extern(
                    "flick_ref_make_ptr",
                    "declare noalias ptr @flick_ref_make_ptr(ptr) nounwind",
                );
                let boxed = self.coerce(val.clone(), LlvmType::Ptr);
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_ref_make_ptr(ptr {})",
                    boxed.repr
                ));
            }
        }
        LlvmVal::new(LlvmType::Ptr, out)
    }

    fn emit_ref_get_typed(&mut self, r: &LlvmVal, rty: LlvmType) -> LlvmVal {
        let out = self.fw.fresh_reg("ref.get");
        match rty {
            LlvmType::I32 => {
                self.mw.declare_extern(
                    "flick_ref_get_i32",
                    "declare i32 @flick_ref_get_i32(ptr nocapture readonly) nounwind",
                );
                let kp = self.fw.fresh_reg("ref.kp");
                let k = self.fw.fresh_reg("ref.k");
                let is_i = self.fw.fresh_reg("ref.isi");
                let l_fast = self.fw.fresh_label("ref.gf");
                let l_slow = self.fw.fresh_label("ref.gs");
                let l_done = self.fw.fresh_label("ref.gd");
                self.fw.emit(&format!(
                    "{kp} = getelementptr inbounds {{ %flick_header, i32, i32, i32 }}, ptr {}, i32 0, i32 1",
                    r.repr
                ));
                self.fw.emit(&format!("{k} = load i32, ptr {kp}"));
                self.fw.emit(&format!("{is_i} = icmp eq i32 {k}, 2"));
                self.fw
                    .emit_term(&format!("br i1 {is_i}, label %{l_fast}, label %{l_slow}"));
                self.fw.start_block(&l_fast);
                let vp = self.fw.fresh_reg("ref.vp");
                let fv = self.fw.fresh_reg("ref.fv");
                self.fw.emit(&format!(
                    "{vp} = getelementptr inbounds {{ %flick_header, i32, i32, i32 }}, ptr {}, i32 0, i32 3",
                    r.repr
                ));
                self.fw.emit(&format!("{fv} = load i32, ptr {vp}"));
                self.fw.emit_term(&format!("br label %{l_done}"));
                self.fw.start_block(&l_slow);
                let sv = self.fw.fresh_reg("ref.sv");
                self.fw.emit(&format!(
                    "{sv} = call i32 @flick_ref_get_i32(ptr {})",
                    r.repr
                ));
                self.fw.emit_term(&format!("br label %{l_done}"));
                self.fw.start_block(&l_done);
                self.fw.emit(&format!(
                    "{out} = phi i32 [ {fv}, %{l_fast} ], [ {sv}, %{l_slow} ]"
                ));
                LlvmVal::new(LlvmType::I32, out)
            }
            LlvmType::I64 => {
                self.mw.declare_extern(
                    "flick_ref_get_i64",
                    "declare i64 @flick_ref_get_i64(ptr nocapture readonly) nounwind",
                );
                self.fw.emit(&format!(
                    "{out} = call i64 @flick_ref_get_i64(ptr {})",
                    r.repr
                ));
                LlvmVal::new(LlvmType::I64, out)
            }
            LlvmType::F64 => {
                self.mw.declare_extern(
                    "flick_ref_get_f64",
                    "declare double @flick_ref_get_f64(ptr nocapture readonly) nounwind",
                );
                self.fw.emit(&format!(
                    "{out} = call double @flick_ref_get_f64(ptr {})",
                    r.repr
                ));
                LlvmVal::new(LlvmType::F64, out)
            }
            _ => {
                self.mw.declare_extern(
                    "flick_ref_get_ptr",
                    "declare ptr @flick_ref_get_ptr(ptr nocapture readonly) nounwind",
                );
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_ref_get_ptr(ptr {})",
                    r.repr
                ));
                self.coerce(LlvmVal::new(LlvmType::Ptr, out), rty)
            }
        }
    }

    fn emit_ref_set_typed(&mut self, r: &LlvmVal, val: &LlvmVal) {
        match val.ty {
            LlvmType::I32 => {
                self.mw.declare_extern(
                    "flick_ref_set_i32",
                    "declare void @flick_ref_set_i32(ptr, i32) nounwind",
                );
                let kp = self.fw.fresh_reg("ref.skp");
                let k = self.fw.fresh_reg("ref.sk");
                let is_i = self.fw.fresh_reg("ref.sisi");
                let l_fast = self.fw.fresh_label("ref.sf");
                let l_slow = self.fw.fresh_label("ref.ss");
                let l_done = self.fw.fresh_label("ref.sd");
                self.fw.emit(&format!(
                    "{kp} = getelementptr inbounds {{ %flick_header, i32, i32, i32 }}, ptr {}, i32 0, i32 1",
                    r.repr
                ));
                self.fw.emit(&format!("{k} = load i32, ptr {kp}"));
                self.fw.emit(&format!("{is_i} = icmp eq i32 {k}, 2"));
                self.fw
                    .emit_term(&format!("br i1 {is_i}, label %{l_fast}, label %{l_slow}"));
                self.fw.start_block(&l_fast);
                let vp = self.fw.fresh_reg("ref.svp");
                self.fw.emit(&format!(
                    "{vp} = getelementptr inbounds {{ %flick_header, i32, i32, i32 }}, ptr {}, i32 0, i32 3",
                    r.repr
                ));
                self.fw.emit(&format!("store i32 {}, ptr {vp}", val.repr));
                self.fw.emit_term(&format!("br label %{l_done}"));
                self.fw.start_block(&l_slow);
                self.fw.emit(&format!(
                    "call void @flick_ref_set_i32(ptr {}, i32 {})",
                    r.repr, val.repr
                ));
                self.fw.emit_term(&format!("br label %{l_done}"));
                self.fw.start_block(&l_done);
            }
            LlvmType::I64 => {
                self.mw.declare_extern(
                    "flick_ref_set_i64",
                    "declare void @flick_ref_set_i64(ptr, i64) nounwind",
                );
                self.fw.emit(&format!(
                    "call void @flick_ref_set_i64(ptr {}, i64 {})",
                    r.repr, val.repr
                ));
            }
            LlvmType::F64 => {
                self.mw.declare_extern(
                    "flick_ref_set_f64",
                    "declare void @flick_ref_set_f64(ptr, double) nounwind",
                );
                self.fw.emit(&format!(
                    "call void @flick_ref_set_f64(ptr {}, double {})",
                    r.repr, val.repr
                ));
            }
            _ => {
                self.mw.declare_extern(
                    "flick_ref_set_ptr",
                    "declare void @flick_ref_set_ptr(ptr, ptr) nounwind",
                );
                let boxed = self.coerce(val.clone(), LlvmType::Ptr);
                self.fw.emit(&format!(
                    "call void @flick_ref_set_ptr(ptr {}, ptr {})",
                    r.repr, boxed.repr
                ));
            }
        }
    }
}
