//! `Duration` record, pattern-match, and bounds helpers for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::closure::lower_closure_call;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_ADT;
use super::types::LlvmType;
use super::unboxed::emit_construct_unboxed;

impl FnLower<'_> {
    pub(super) fn emit_dur_result(
        &mut self,
        dur_reg: &str,
        err_slot: &str,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let ok_b = self.fw.fresh_reg("dur.ok");
        self.fw
            .emit(&format!("{ok_b} = icmp ne ptr {dur_reg}, null"));
        let lbl_ok = self.fw.fresh_label("dur.rok");
        let lbl_err = self.fw.fresh_label("dur.rer");
        let lbl_join = self.fw.fresh_label("dur.rjn");
        self.fw
            .emit_term(&format!("br i1 {ok_b}, label %{lbl_ok}, label %{lbl_err}"));
        let res_llvm = ret_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let err_ir = ret_ty.and_then(|t| match &**t {
            IrType::Named { args, .. } => args.first(),
            _ => None,
        });
        let derr_tag = self
            .registry
            .lookup("Duration", "DurationError")
            .map_or(0, |c| c.tag);

        self.fw.start_block(&lbl_ok);
        let ok_v = self.emit_result_ctor(
            "Ok",
            0,
            LlvmVal::new(LlvmType::Ptr, dur_reg.to_owned()),
            ret_ty,
        );
        let ok_c = self.coerce(ok_v, res_llvm);
        let ok_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_err);
        let msg = self.fw.fresh_reg("dur.msg");
        self.fw.emit(&format!("{msg} = load ptr, ptr {err_slot}"));
        let msg_v = LlvmVal::new(LlvmType::Ptr, msg);
        let derr = if let Some(et) = err_ir
            && let LlvmType::Agg(aid) = self.catalog.resolve_type(self.program, et)
        {
            emit_construct_unboxed(self.catalog, &mut self.fw, aid, derr_tag, &[msg_v])
        } else {
            self.rt.emit_heap_aggregate(
                self.mw,
                &mut self.fw,
                self.catalog,
                TAG_ADT,
                derr_tag,
                &[msg_v],
            )
        };
        let er_v = self.emit_result_ctor("Err", 1, derr, ret_ty);
        let er_c = self.coerce(er_v, res_llvm);
        let er_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_join);
        let out = self.fw.fresh_reg("dur.res");
        self.fw.emit(&format!(
            "{out} = phi {} [ {}, %{ok_blk} ], [ {}, %{er_blk} ]",
            res_llvm.ir_name(),
            ok_c.repr,
            er_c.repr
        ));
        LlvmVal::new(res_llvm, out)
    }

    pub(super) fn emit_dur_cmp_release(&mut self, a: &LlvmVal, b: &LlvmVal) -> String {
        let pa = self.coerce(a.clone(), LlvmType::Ptr);
        let pb = self.coerce(b.clone(), LlvmType::Ptr);
        let c = self.fw.fresh_reg("dur.cmp");
        self.fw.emit(&format!(
            "{c} = call i32 @flick_dur_cmp(ptr {}, ptr {})",
            pa.repr, pb.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &pa);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &pb);
        c
    }

    pub(super) fn emit_dur_parts_record(&mut self, d: &LlvmVal, whole: &SpecExpr) -> LlvmVal {
        let arr = self.fw.fresh_reg("dur.pa");
        self.fw.emit_alloca(&arr, "[6 x i32]");
        self.fw.emit(&format!(
            "call void @flick_dur_parts(ptr {}, ptr {arr})",
            d.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, d);
        let mut raw = Vec::with_capacity(6);
        for i in 0..6 {
            let p = self.fw.fresh_reg("dur.pp");
            let v = self.fw.fresh_reg("dur.pv");
            self.fw.emit(&format!(
                "{p} = getelementptr inbounds [6 x i32], ptr {arr}, i32 0, i32 {i}"
            ));
            self.fw.emit(&format!("{v} = load i32, ptr {p}"));
            raw.push(LlvmVal::new(LlvmType::I32, v));
        }
        // Alphabetical record order: days(0), hours(1), millis(4), minutes(2), nanos(5), seconds(3).
        let sorted = [
            ("days", raw[0].clone()),
            ("hours", raw[1].clone()),
            ("millis", raw[4].clone()),
            ("minutes", raw[2].clone()),
            ("nanos", raw[5].clone()),
            ("seconds", raw[3].clone()),
        ];
        if let Some(t) = whole.ty.as_ref()
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            let expected = self.catalog.get(agg_id).fields.clone();
            let coerced: Vec<LlvmVal> = sorted
                .iter()
                .map(|(_, v)| v.clone())
                .zip(expected)
                .map(|(v, fty)| self.coerce(v, fty))
                .collect();
            return emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, 0, &coerced);
        }
        if self.is_dict_record_expr(whole) {
            let pairs: Vec<(String, LlvmVal)> =
                sorted.into_iter().map(|(k, v)| (k.to_owned(), v)).collect();
            return self.emit_record_dict(&pairs);
        }
        let vals: Vec<LlvmVal> = sorted.into_iter().map(|(_, v)| v).collect();
        self.emit_adt_arena_or_rc(whole, "0", &vals)
    }

    pub(super) fn emit_dur_match(
        &mut self,
        opts: &LlvmVal,
        dur: &LlvmVal,
        ret_llvm: LlvmType,
    ) -> LlvmVal {
        let tag = self.fw.fresh_reg("dm.tag");
        self.fw.emit(&format!(
            "{tag} = call i32 @flick_dur_tag(ptr {})",
            dur.repr
        ));
        let lbl_millis = self.fw.fresh_label("dm.ms");
        let lbl_nanos = self.fw.fresh_label("dm.ns");
        let lbl_inf = self.fw.fresh_label("dm.inf");
        let lbl_join = self.fw.fresh_label("dm.jn");
        self.fw.emit_term(&format!(
            "switch i32 {tag}, label %{lbl_inf} [ i32 0, label %{lbl_millis} i32 1, label %{lbl_nanos} ]"
        ));

        self.fw.start_block(&lbl_millis);
        let ms_val = self.fw.fresh_reg("dm.msv");
        self.fw.emit(&format!(
            "{ms_val} = call double @flick_dur_raw_millis(ptr {})",
            dur.repr
        ));
        let fn_millis = self.extract_named_record_field(opts, "onMillis", 1, LlvmType::Ptr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, dur);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, opts);
        let res_millis = lower_closure_call(
            self,
            &fn_millis,
            &[LlvmVal::new(LlvmType::F64, ms_val)],
            ret_llvm,
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &fn_millis);
        let blk_millis = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_nanos);
        let ns_val = self.fw.fresh_reg("dm.nsv");
        self.fw.emit(&format!(
            "{ns_val} = call ptr @flick_dur_raw_nanos(ptr {})",
            dur.repr
        ));
        let fn_nanos = self.extract_named_record_field(opts, "onNanos", 2, LlvmType::Ptr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, dur);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, opts);
        let res_nanos = lower_closure_call(
            self,
            &fn_nanos,
            &[LlvmVal::new(LlvmType::Ptr, ns_val)],
            ret_llvm,
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &fn_nanos);
        let blk_nanos = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_inf);
        let fn_inf = self.extract_named_record_field(opts, "onInfinity", 0, LlvmType::Ptr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, dur);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, opts);
        let res_inf = lower_closure_call(self, &fn_inf, &[LlvmVal::unit()], ret_llvm);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &fn_inf);
        let blk_inf = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_join);
        let out = self.fw.fresh_reg("dm.res");
        self.fw.emit(&format!(
            "{out} = phi {} [ {}, %{blk_millis} ], [ {}, %{blk_nanos} ], [ {}, %{blk_inf} ]",
            ret_llvm.ir_name(),
            res_millis.repr,
            res_nanos.repr,
            res_inf.repr
        ));
        LlvmVal::new(ret_llvm, out)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "emits 3-way switch and phi over millis, nanos, and infinity duration pairs"
    )]
    pub(super) fn emit_dur_match_pair(
        &mut self,
        that: &LlvmVal,
        opts: &LlvmVal,
        self_d: &LlvmVal,
        ret_llvm: LlvmType,
    ) -> LlvmVal {
        let tag_self = self.fw.fresh_reg("dmp.t1");
        let tag_that = self.fw.fresh_reg("dmp.t2");
        self.fw.emit(&format!(
            "{tag_self} = call i32 @flick_dur_tag(ptr {})",
            self_d.repr
        ));
        self.fw.emit(&format!(
            "{tag_that} = call i32 @flick_dur_tag(ptr {})",
            that.repr
        ));
        let inf1 = self.fw.fresh_reg("dmp.i1");
        let inf2 = self.fw.fresh_reg("dmp.i2");
        let any_inf = self.fw.fresh_reg("dmp.ai");
        self.fw.emit(&format!("{inf1} = icmp eq i32 {tag_self}, 2"));
        self.fw.emit(&format!("{inf2} = icmp eq i32 {tag_that}, 2"));
        self.fw.emit(&format!("{any_inf} = or i1 {inf1}, {inf2}"));
        let lbl_inf = self.fw.fresh_label("dmp.inf");
        let lbl_fin = self.fw.fresh_label("dmp.fin");
        let lbl_millis = self.fw.fresh_label("dmp.ms");
        let lbl_nanos = self.fw.fresh_label("dmp.ns");
        let lbl_join = self.fw.fresh_label("dmp.jn");
        self.fw.emit_term(&format!(
            "br i1 {any_inf}, label %{lbl_inf}, label %{lbl_fin}"
        ));

        self.fw.start_block(&lbl_fin);
        let ms1 = self.fw.fresh_reg("dmp.m1");
        let ms2 = self.fw.fresh_reg("dmp.m2");
        let both_ms = self.fw.fresh_reg("dmp.bm");
        self.fw.emit(&format!("{ms1} = icmp eq i32 {tag_self}, 0"));
        self.fw.emit(&format!("{ms2} = icmp eq i32 {tag_that}, 0"));
        self.fw.emit(&format!("{both_ms} = and i1 {ms1}, {ms2}"));
        self.fw.emit_term(&format!(
            "br i1 {both_ms}, label %{lbl_millis}, label %{lbl_nanos}"
        ));

        self.fw.start_block(&lbl_millis);
        let lhs_millis = self.fw.fresh_reg("dmp.am");
        let rhs_millis = self.fw.fresh_reg("dmp.bmv");
        self.fw.emit(&format!(
            "{lhs_millis} = call double @flick_dur_raw_millis(ptr {})",
            self_d.repr
        ));
        self.fw.emit(&format!(
            "{rhs_millis} = call double @flick_dur_raw_millis(ptr {})",
            that.repr
        ));
        let fn_millis = self.extract_named_record_field(opts, "onMillis", 1, LlvmType::Ptr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, self_d);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, that);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, opts);
        let out_millis = lower_closure_call(
            self,
            &fn_millis,
            &[
                LlvmVal::new(LlvmType::F64, lhs_millis),
                LlvmVal::new(LlvmType::F64, rhs_millis),
            ],
            ret_llvm,
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &fn_millis);
        let blk_millis = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_nanos);
        let lhs_nanos = self.fw.fresh_reg("dmp.an");
        let rhs_nanos = self.fw.fresh_reg("dmp.bnv");
        self.fw.emit(&format!(
            "{lhs_nanos} = call ptr @flick_dur_raw_nanos(ptr {})",
            self_d.repr
        ));
        self.fw.emit(&format!(
            "{rhs_nanos} = call ptr @flick_dur_raw_nanos(ptr {})",
            that.repr
        ));
        let fn_nanos = self.extract_named_record_field(opts, "onNanos", 2, LlvmType::Ptr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, self_d);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, that);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, opts);
        let out_nanos = lower_closure_call(
            self,
            &fn_nanos,
            &[
                LlvmVal::new(LlvmType::Ptr, lhs_nanos),
                LlvmVal::new(LlvmType::Ptr, rhs_nanos),
            ],
            ret_llvm,
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &fn_nanos);
        let blk_nanos = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_inf);
        let fn_inf = self.extract_named_record_field(opts, "onInfinity", 0, LlvmType::Ptr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, opts);
        let out_inf = lower_closure_call(self, &fn_inf, &[self_d.clone(), that.clone()], ret_llvm);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &fn_inf);
        let blk_inf = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_join);
        let out = self.fw.fresh_reg("dmp.res");
        self.fw.emit(&format!(
            "{out} = phi {} [ {}, %{blk_millis} ], [ {}, %{blk_nanos} ], [ {}, %{blk_inf} ]",
            ret_llvm.ir_name(),
            out_millis.repr,
            out_nanos.repr,
            out_inf.repr
        ));
        LlvmVal::new(ret_llvm, out)
    }

    pub(super) fn emit_dur_clamp(&mut self, bounds: &LlvmVal, dur_raw: &LlvmVal) -> LlvmVal {
        let max_d = self.extract_named_record_field(bounds, "maximum", 0, LlvmType::Ptr);
        let min_d = self.extract_named_record_field(bounds, "minimum", 1, LlvmType::Ptr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, bounds);
        let dur = self.coerce(dur_raw.clone(), LlvmType::Ptr);
        let c1 = self.fw.fresh_reg("dur.cl1");
        let c2 = self.fw.fresh_reg("dur.cl2");
        self.fw.emit(&format!(
            "{c1} = call i32 @flick_dur_cmp(ptr {}, ptr {})",
            dur.repr, min_d.repr
        ));
        self.fw.emit(&format!(
            "{c2} = call i32 @flick_dur_cmp(ptr {}, ptr {})",
            dur.repr, max_d.repr
        ));
        let lt_min = self.fw.fresh_reg("dur.ltm");
        let gt_max = self.fw.fresh_reg("dur.gtm");
        self.fw.emit(&format!("{lt_min} = icmp slt i32 {c1}, 0"));
        self.fw.emit(&format!("{gt_max} = icmp sgt i32 {c2}, 0"));
        let mid = self.fw.fresh_reg("dur.mid");
        let chosen = self.fw.fresh_reg("dur.ch");
        self.fw.emit(&format!(
            "{mid} = select i1 {gt_max}, ptr {}, ptr {}",
            max_d.repr, dur.repr
        ));
        self.fw.emit(&format!(
            "{chosen} = select i1 {lt_min}, ptr {}, ptr {mid}",
            min_d.repr
        ));
        let out = LlvmVal::new(LlvmType::Ptr, chosen);
        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &out);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &min_d);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &max_d);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &dur);
        out
    }

    pub(super) fn emit_dur_between(&mut self, bounds: &LlvmVal, dur_raw: &LlvmVal) -> LlvmVal {
        let max_d = self.extract_named_record_field(bounds, "maximum", 0, LlvmType::Ptr);
        let min_d = self.extract_named_record_field(bounds, "minimum", 1, LlvmType::Ptr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, bounds);
        let dur = self.coerce(dur_raw.clone(), LlvmType::Ptr);
        let c1 = self.fw.fresh_reg("dur.b1");
        let c2 = self.fw.fresh_reg("dur.b2");
        self.fw.emit(&format!(
            "{c1} = call i32 @flick_dur_cmp(ptr {}, ptr {})",
            dur.repr, min_d.repr
        ));
        self.fw.emit(&format!(
            "{c2} = call i32 @flick_dur_cmp(ptr {}, ptr {})",
            dur.repr, max_d.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &min_d);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &max_d);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &dur);
        let ge = self.fw.fresh_reg("dur.ge");
        let le = self.fw.fresh_reg("dur.le");
        let ok = self.fw.fresh_reg("dur.bt");
        self.fw.emit(&format!("{ge} = icmp sge i32 {c1}, 0"));
        self.fw.emit(&format!("{le} = icmp sle i32 {c2}, 0"));
        self.fw.emit(&format!("{ok} = and i1 {ge}, {le}"));
        LlvmVal::new(LlvmType::I1, ok)
    }
}
