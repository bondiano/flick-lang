//! `Eff` monad (`Instances.pure_eff`, `map_eff`, `flat_map_eff`, `map2_eff`,
//! `Std.Base.bind_eff`) thunk closure builders for `flick/native`.

use std::slice;

use flick_backend_support::specialize::SpecExpr;

use super::closure::emit_curried_closure_call_in_fw;
use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::kernel_effect_tramp::coerce_in_fw;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::LlvmType;

impl FnLower<'_> {
    pub(super) fn try_lower_effect_monad_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        _whole: &SpecExpr,
    ) -> Option<LlvmVal> {
        if fmod != "flick:rt" {
            return None;
        }
        match fname {
            "succeed" if evaled.len() == 1 => {
                let cap = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                Some(self.emit_eff_pure_closure(&cap))
            }
            "mapEff" if evaled.len() == 2 => {
                let (fp, fr) = self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, LlvmType::Ptr);
                Some(self.emit_eff_map_closure(&evaled[0], &evaled[1], fp, fr))
            }
            "flatMapEff" | "bindEff" if evaled.len() == 2 => {
                let (f_val, f_raw, src_val) = if fname == "bindEff" {
                    (&evaled[1], raw_args[1], &evaled[0])
                } else {
                    (&evaled[0], raw_args[0], &evaled[1])
                };
                let (fp, _) = self.resolve_cb_param_ret(f_raw, LlvmType::Ptr, LlvmType::Ptr);
                Some(self.emit_eff_bind_closure(f_val, src_val, fp))
            }
            "map2Eff" if evaled.len() == 3 => {
                let (p0, p1, fr) = raw_args[0].ty.as_ref().map_or(
                    (LlvmType::Ptr, LlvmType::Ptr, LlvmType::Ptr),
                    |fty| {
                        let (ps, r) = super::types::split_fun_type(fty, 2);
                        let t0 = ps.first().map_or(LlvmType::Ptr, |t| {
                            self.catalog.resolve_type(self.program, t)
                        });
                        let t1 = ps.get(1).map_or(LlvmType::Ptr, |t| {
                            self.catalog.resolve_type(self.program, t)
                        });
                        (t0, t1, self.catalog.resolve_type(self.program, &r))
                    },
                );
                Some(self.emit_eff_map2_closure(&evaled[0], &evaled[1], &evaled[2], p0, p1, fr))
            }
            _ => None,
        }
    }

    fn emit_eff_pure_closure(&mut self, val: &LlvmVal) -> LlvmVal {
        let name = self.fresh_tramp_name("eff_pure", "<eff:pure>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let loaded = self.rt.emit_load_aggregate_field(
            &mut fw,
            self.catalog,
            &cl,
            &[LlvmType::Ptr, LlvmType::Ptr],
            1,
        );
        emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &loaded);
        fw.emit_term(&format!("ret ptr {}", loaded.repr));
        self.mw
            .push_function(&format!("define internal ptr @{name}(ptr %cl) {{\n{fw}}}"));
        let entry_fn = LlvmVal::new(LlvmType::Ptr, format!("@{name}"));
        self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry_fn,
            slice::from_ref(val),
        )
    }

    fn emit_eff_map_closure(
        &mut self,
        f_val: &LlvmVal,
        src_val: &LlvmVal,
        fp: LlvmType,
        fr: LlvmType,
    ) -> LlvmVal {
        let name = self.fresh_tramp_name("eff_map", "<eff:map>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let ftypes = [LlvmType::Ptr, LlvmType::Ptr, LlvmType::Ptr];
        let f_cl = self
            .rt
            .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &ftypes, 1);
        let src_cl = self
            .rt
            .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &ftypes, 2);
        let src_entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &src_cl, &[LlvmType::Ptr], 0);
        let a_reg = fw.fresh_reg("em.a");
        fw.emit(&format!(
            "{a_reg} = call ptr {}(ptr {})",
            src_entry.repr, src_cl.repr
        ));
        let a_c = coerce_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            LlvmVal::new(LlvmType::Ptr, a_reg),
            fp,
        );
        let b_raw = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &f_cl,
            &[a_c],
            fr,
        );
        let b_out = coerce_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            b_raw,
            LlvmType::Ptr,
        );
        fw.emit_term(&format!("ret ptr {}", b_out.repr));
        self.mw
            .push_function(&format!("define internal ptr @{name}(ptr %cl) {{\n{fw}}}"));
        let entry_fn = LlvmVal::new(LlvmType::Ptr, format!("@{name}"));
        self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry_fn,
            &[f_val.clone(), src_val.clone()],
        )
    }

    fn emit_eff_bind_closure(
        &mut self,
        f_val: &LlvmVal,
        src_val: &LlvmVal,
        fp: LlvmType,
    ) -> LlvmVal {
        let name = self.fresh_tramp_name("eff_bind", "<eff:bind>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let ftypes = [LlvmType::Ptr, LlvmType::Ptr, LlvmType::Ptr];
        let f_cl = self
            .rt
            .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &ftypes, 1);
        let src_cl = self
            .rt
            .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &ftypes, 2);
        let src_entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &src_cl, &[LlvmType::Ptr], 0);
        let a_reg = fw.fresh_reg("eb.a");
        fw.emit(&format!(
            "{a_reg} = call ptr {}(ptr {})",
            src_entry.repr, src_cl.repr
        ));
        let a_c = coerce_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            LlvmVal::new(LlvmType::Ptr, a_reg),
            fp,
        );
        let next_cl = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &f_cl,
            &[a_c],
            LlvmType::Ptr,
        );
        let next_entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &next_cl, &[LlvmType::Ptr], 0);
        let b_reg = fw.fresh_reg("eb.b");
        fw.emit(&format!(
            "{b_reg} = call ptr {}(ptr {})",
            next_entry.repr, next_cl.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &next_cl);
        fw.emit_term(&format!("ret ptr {b_reg}"));
        self.mw
            .push_function(&format!("define internal ptr @{name}(ptr %cl) {{\n{fw}}}"));
        let entry_fn = LlvmVal::new(LlvmType::Ptr, format!("@{name}"));
        self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry_fn,
            &[f_val.clone(), src_val.clone()],
        )
    }

    fn emit_eff_map2_closure(
        &mut self,
        f_val: &LlvmVal,
        lhs_val: &LlvmVal,
        rhs_val: &LlvmVal,
        p0: LlvmType,
        p1: LlvmType,
        fr: LlvmType,
    ) -> LlvmVal {
        let name = self.fresh_tramp_name("eff_map2", "<eff:map2>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let ftypes = [LlvmType::Ptr, LlvmType::Ptr, LlvmType::Ptr, LlvmType::Ptr];
        let f_cl = self
            .rt
            .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &ftypes, 1);
        let lhs_cl = self
            .rt
            .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &ftypes, 2);
        let rhs_cl = self
            .rt
            .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &ftypes, 3);
        let lhs_entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &lhs_cl, &[LlvmType::Ptr], 0);
        let rhs_entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &rhs_cl, &[LlvmType::Ptr], 0);
        let a_reg = fw.fresh_reg("em2.a");
        let b_reg = fw.fresh_reg("em2.b");
        fw.emit(&format!(
            "{a_reg} = call ptr {}(ptr {})",
            lhs_entry.repr, lhs_cl.repr
        ));
        fw.emit(&format!(
            "{b_reg} = call ptr {}(ptr {})",
            rhs_entry.repr, rhs_cl.repr
        ));
        let a_c = coerce_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            LlvmVal::new(LlvmType::Ptr, a_reg),
            p0,
        );
        let b_c = coerce_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            LlvmVal::new(LlvmType::Ptr, b_reg),
            p1,
        );
        let out_raw = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &f_cl,
            &[a_c, b_c],
            fr,
        );
        let out = coerce_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            out_raw,
            LlvmType::Ptr,
        );
        fw.emit_term(&format!("ret ptr {}", out.repr));
        self.mw
            .push_function(&format!("define internal ptr @{name}(ptr %cl) {{\n{fw}}}"));
        let entry_fn = LlvmVal::new(LlvmType::Ptr, format!("@{name}"));
        self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry_fn,
            &[f_val.clone(), lhs_val.clone(), rhs_val.clone()],
        )
    }
}
