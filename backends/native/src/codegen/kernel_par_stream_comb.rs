//! Concurrent & scoped `Stream` combinators: `merge`, `race`, `flat_map_par`,
//! `group_by_key`, `broadcast`, `partition`, and `to_queue`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::CodegenError;
use super::closure::emit_curried_closure_call_in_fw;
use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::kernel_effect_tramp::coerce_in_fw;
use super::kernel_par_stream_tramp::stream_elem_ref;
use super::kernel_par_tramp::{pack_to_i64, unpack_from_i64};
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_ADT;
use super::types::{LlvmType, split_fun_type};
use super::unboxed::{emit_construct_unboxed, emit_extract_unboxed_field, emit_test_unboxed_tag};

impl FnLower<'_> {
    fn require_par_stream_comb_decls(&mut self) {
        self.require_par_stream_ops_decls();
        for (sym, decl) in [
            (
                "flick_par_stream_merge",
                "declare noalias ptr @flick_par_stream_merge(ptr, ptr) nounwind",
            ),
            (
                "flick_par_stream_race",
                "declare noalias ptr @flick_par_stream_race(ptr, ptr) nounwind",
            ),
            (
                "flick_par_stream_flat_map_par",
                "declare noalias ptr @flick_par_stream_flat_map_par(ptr, i32, i32, ptr, ptr, i32) nounwind",
            ),
            (
                "flick_par_stream_group_by_key",
                "declare noalias ptr @flick_par_stream_group_by_key(ptr, ptr, ptr, i32, ptr, i32) nounwind",
            ),
            (
                "flick_par_stream_broadcast",
                "declare noalias ptr @flick_par_stream_broadcast(ptr, i32, i32, i32)",
            ),
            (
                "flick_par_stream_partition",
                "declare void @flick_par_stream_partition(ptr, ptr, ptr, i32, i32, ptr, ptr)",
            ),
            (
                "flick_par_stream_to_queue",
                "declare noalias ptr @flick_par_stream_to_queue(ptr, i32, i32, i32)",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches concurrent and scoped Stream combinators"
    )]
    pub(super) fn try_lower_par_stream_comb_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        match (fmod, fname) {
            ("flick:Stream", "merge" | "race") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_comb_decls();
                let right = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let left = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let sym = if fname == "merge" {
                    "flick_par_stream_merge"
                } else {
                    "flick_par_stream_race"
                };
                let out = self.fw.fresh_reg("st.mr");
                self.fw.emit(&format!(
                    "{out} = call ptr @{sym}(ptr {}, ptr {})",
                    left.repr, right.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "flickFlatMapPar") if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_comb_decls();
                let (_, conc) = self.extract_opt_int_record_field(
                    &evaled[0],
                    raw_args[0].ty.as_ref(),
                    "concurrency",
                    0,
                );
                let (_, buf_sz) = self.extract_opt_int_record_field(
                    &evaled[0],
                    raw_args[0].ty.as_ref(),
                    "bufferSize",
                    16,
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let in_ty = self.resolve_stream_elem_ty(raw_args[2].ty.as_ref(), None, 0);
                let (cb_p, _) = self.resolve_cb_param_ret(raw_args[1], in_ty, LlvmType::Ptr);
                let tr = self.emit_stream_unary_ptr_tramp(in_ty, cb_p);
                let out_ip = self.stream_out_is_ptr(whole.ty.as_ref());
                let cl = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let src = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("st.fmp");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_flat_map_par(ptr {}, i32 {}, i32 {}, ptr @{tr}, ptr {}, i32 {out_ip})",
                    src.repr, conc.repr, buf_sz.repr, cl.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "groupByKey") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_comb_decls();
                let in_ty = self.resolve_stream_elem_ty(raw_args[1].ty.as_ref(), None, 0);
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], in_ty, LlvmType::Ptr);
                let key_tr = self.emit_eff_unary_tramp(in_ty, cb_p, cb_r, cb_r);
                let key_ip = u32::from(matches!(cb_r, LlvmType::Ptr | LlvmType::Agg(_)));
                let pair_ref = stream_elem_ref(whole.ty.as_ref()).cloned();
                let pair_tr = self.emit_stream_pair_tramp(cb_r, LlvmType::Ptr, pair_ref.as_ref());
                let cl = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("st.gbk");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_group_by_key(ptr {}, ptr @{key_tr}, ptr {}, i32 {key_ip}, ptr @{pair_tr}, i32 1)",
                    src.repr, cl.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "flickBroadcast") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_comb_decls();
                let (_, cap) = self.extract_opt_int_record_field(
                    &evaled[0],
                    raw_args[0].ty.as_ref(),
                    "capacity",
                    0,
                );
                let (_, replay) = self.extract_opt_int_record_field(
                    &evaled[0],
                    raw_args[0].ty.as_ref(),
                    "replay",
                    0,
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("st.bc");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_broadcast(ptr {}, i32 {}, i32 0, i32 {})",
                    src.repr, cap.repr, replay.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "flickToQueue") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_comb_decls();
                let (has_cap, cap) = self.extract_opt_int_record_field(
                    &evaled[0],
                    raw_args[0].ty.as_ref(),
                    "capacity",
                    0,
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("st.tq");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_to_queue(ptr {}, i32 {}, i32 {}, i32 0)",
                    src.repr, has_cap.repr, cap.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "partition" | "partitionEffect") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_comb_decls();
                let in_ty = self.resolve_stream_elem_ty(raw_args[1].ty.as_ref(), None, 0);
                let res_ref = raw_args[0].ty.as_ref().map(|t| split_fun_type(t, 1).1);
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], in_ty, LlvmType::Ptr);
                let (ok_ty, err_ty) = self.resolve_result_ok_err_tys(res_ref.as_ref());
                let ok_ip = u32::from(matches!(ok_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let err_ip = u32::from(matches!(err_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let tr = self.emit_stream_part_tramp(in_ty, cb_p, cb_r, ok_ty, err_ty);
                let cl = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let s1 = self.fw.fresh_reg("pt.ok");
                let s2 = self.fw.fresh_reg("pt.er");
                self.fw.emit_alloca(&s1, "ptr");
                self.fw.emit_alloca(&s2, "ptr");
                self.fw.emit(&format!(
                    "call void @flick_par_stream_partition(ptr {}, ptr @{tr}, ptr {}, i32 {ok_ip}, i32 {err_ip}, ptr {s1}, ptr {s2})",
                    src.repr, cl.repr
                ));
                let p1 = self.fw.fresh_reg("pt.v1");
                let p2 = self.fw.fresh_reg("pt.v2");
                self.fw.emit(&format!("{p1} = load ptr, ptr {s1}"));
                self.fw.emit(&format!("{p2} = load ptr, ptr {s2}"));
                let v1 = LlvmVal::new(LlvmType::Ptr, p1);
                let v2 = LlvmVal::new(LlvmType::Ptr, p2);
                let pair = if let Some(wt) = whole.ty.as_ref()
                    && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, wt)
                {
                    emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, 0, &[v1, v2])
                } else {
                    self.rt.emit_heap_aggregate(
                        self.mw,
                        &mut self.fw,
                        self.catalog,
                        TAG_ADT,
                        0,
                        &[v1, v2],
                    )
                };
                Ok(Some(pair))
            }
            _ => Ok(None),
        }
    }

    fn resolve_result_ok_err_tys(&mut self, res_ref: Option<&TypeRef>) -> (LlvmType, LlvmType) {
        if let Some(IrType::Named { args, .. }) = res_ref.map(|t| &**t)
            && args.len() >= 2
        {
            let err_ty = self.catalog.resolve_type(self.program, &args[0]);
            let ok_ty = self.catalog.resolve_type(self.program, &args[1]);
            return (ok_ty, err_ty);
        }
        (LlvmType::Ptr, LlvmType::Ptr)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "unpacks Option Int from unboxed Agg (via record_labels) or boxed heap/dict record"
    )]
    fn extract_opt_int_record_field(
        &mut self,
        rec: &LlvmVal,
        rec_ty: Option<&TypeRef>,
        label: &str,
        default_val: i32,
    ) -> (LlvmVal, LlvmVal) {
        let opt_val = match rec.ty {
            LlvmType::Agg(agg_id) => {
                let idx = self
                    .catalog
                    .get(agg_id)
                    .record_labels
                    .as_ref()
                    .and_then(|ls| ls.iter().position(|l| l == label))
                    .or_else(|| {
                        self.resolve_record_fields(rec_ty)
                            .and_then(|fs| fs.iter().position(|(l, _)| l == label))
                    });
                let Some(idx) = idx else {
                    return (
                        LlvmVal::new(LlvmType::I32, "0"),
                        LlvmVal::new(LlvmType::I32, default_val.to_string()),
                    );
                };
                emit_extract_unboxed_field(self.catalog, &mut self.fw, rec, agg_id, 0, idx)
            }
            LlvmType::Ptr => {
                if let Some(fields) = self.resolve_record_fields(rec_ty)
                    && let Some(idx) = fields.iter().position(|(l, _)| l == label)
                {
                    let ftypes: Vec<LlvmType> = fields.iter().map(|(_, t)| *t).collect();
                    self.rt
                        .emit_load_aggregate_field(&mut self.fw, self.catalog, rec, &ftypes, idx)
                } else {
                    self.emit_dict_record_get(rec, label, 0, LlvmType::Ptr)
                }
            }
            _ => {
                return (
                    LlvmVal::new(LlvmType::I32, "0"),
                    LlvmVal::new(LlvmType::I32, default_val.to_string()),
                );
            }
        };
        let some_tag = self.registry.lookup("Prelude", "Some").map_or(1, |c| c.tag);
        match opt_val.ty {
            LlvmType::Agg(opt_id) => {
                let has =
                    emit_test_unboxed_tag(self.catalog, &mut self.fw, &opt_val, opt_id, some_tag);
                let val = emit_extract_unboxed_field(
                    self.catalog,
                    &mut self.fw,
                    &opt_val,
                    opt_id,
                    some_tag,
                    0,
                );
                let hi = self.fw.fresh_reg("oi.h");
                let sv = self.fw.fresh_reg("oi.v");
                self.fw.emit(&format!("{hi} = zext i1 {} to i32", has.repr));
                self.fw.emit(&format!(
                    "{sv} = select i1 {}, i32 {}, i32 {default_val}",
                    has.repr, val.repr
                ));
                (
                    LlvmVal::new(LlvmType::I32, hi),
                    LlvmVal::new(LlvmType::I32, sv),
                )
            }
            LlvmType::Ptr => {
                let tag = self.rt.emit_load_ctor_tag(&mut self.fw, &opt_val);
                let is_s = self.fw.fresh_reg("oi.s");
                self.fw
                    .emit(&format!("{is_s} = icmp eq i32 {}, {some_tag}", tag.repr));
                let l_s = self.fw.fresh_label("oi.some");
                let l_n = self.fw.fresh_label("oi.none");
                let l_j = self.fw.fresh_label("oi.join");
                self.fw
                    .emit_term(&format!("br i1 {is_s}, label %{l_s}, label %{l_n}"));
                self.fw.start_block(&l_s);
                let loaded = self.rt.emit_load_aggregate_field(
                    &mut self.fw,
                    self.catalog,
                    &opt_val,
                    &[LlvmType::Ptr],
                    0,
                );
                let unb = super::unboxed::emit_unbox_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &loaded,
                    LlvmType::I32,
                    false,
                );
                let l_s_end = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{l_j}"));
                self.fw.start_block(&l_n);
                self.fw.emit_term(&format!("br label %{l_j}"));
                self.fw.start_block(&l_j);
                let hi = self.fw.fresh_reg("oi.h");
                let sv = self.fw.fresh_reg("oi.v");
                self.fw.emit(&format!(
                    "{sv} = phi i32 [ {}, %{l_s_end} ], [ {default_val}, %{l_n} ]",
                    unb.repr
                ));
                self.fw.emit(&format!("{hi} = zext i1 {is_s} to i32"));
                (
                    LlvmVal::new(LlvmType::I32, hi),
                    LlvmVal::new(LlvmType::I32, sv),
                )
            }
            _ => (
                LlvmVal::new(LlvmType::I32, "0"),
                LlvmVal::new(LlvmType::I32, default_val.to_string()),
            ),
        }
    }

    fn emit_stream_part_tramp(
        &mut self,
        in_ty: LlvmType,
        cb_param: LlvmType,
        cb_ret: LlvmType,
        ok_ty: LlvmType,
        err_ty: LlvmType,
    ) -> String {
        let name = self.fresh_tramp_name("st_part", "<stream:part>");
        let ok_tag = self.registry.lookup("Prelude", "Ok").map_or(1, |c| c.tag);
        let err_tag = self.registry.lookup("Prelude", "Err").map_or(0, |c| c.tag);
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let a0 = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%e", in_ty, true);
        let ac = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a0, cb_param);
        let res = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &cl,
            &[ac],
            cb_ret,
        );
        let is_ok = if let LlvmType::Agg(agg_id) = res.ty {
            emit_test_unboxed_tag(self.catalog, &mut fw, &res, agg_id, ok_tag)
        } else {
            let tag = self.rt.emit_load_ctor_tag(&mut fw, &res);
            let c = fw.fresh_reg("pt.ok");
            fw.emit(&format!("{c} = icmp eq i32 {}, {ok_tag}", tag.repr));
            LlvmVal::new(LlvmType::I1, c)
        };
        let l_ok = fw.fresh_label("pt.isok");
        let l_err = fw.fresh_label("pt.iserr");
        fw.emit_term(&format!(
            "br i1 {}, label %{l_ok}, label %{l_err}",
            is_ok.repr
        ));

        for (lbl, tag, pay_ty, ret_code) in [(l_ok, ok_tag, ok_ty, 1), (l_err, err_tag, err_ty, 0)]
        {
            fw.start_block(&lbl);
            let pv = if let LlvmType::Agg(agg_id) = res.ty {
                let v = emit_extract_unboxed_field(self.catalog, &mut fw, &res, agg_id, tag, 0);
                if self.catalog.is_managed(v.ty) {
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &v);
                }
                v
            } else {
                let raw = self.rt.emit_load_aggregate_field(
                    &mut fw,
                    self.catalog,
                    &res,
                    &[LlvmType::Ptr],
                    0,
                );
                if pay_ty == LlvmType::Ptr {
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &raw);
                    raw
                } else {
                    super::unboxed::emit_unbox_value(
                        self.catalog,
                        self.mw,
                        self.rt,
                        &mut fw,
                        &raw,
                        pay_ty,
                        false,
                    )
                }
            };
            emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &res);
            let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut fw, &pv);
            fw.emit(&format!("store i64 {bits}, ptr %out_slot"));
            fw.emit_term(&format!("ret i32 {ret_code}"));
        }

        self.mw.push_function(&format!(
            "define internal i32 @{name}(ptr %cl, i64 %e, ptr %out_slot) {{\n{fw}}}"
        ));
        name
    }
}
