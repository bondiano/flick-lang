//! `@__fln_inspect` helper and shared runtime codec `Result` builder.

use std::fmt::Write as _;
use std::mem;

use flick_ir::TypeRef;

use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_LIST;
use super::types::LlvmType;
use super::unboxed::emit_extract_unboxed_field;

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "switch over all 10 Fln.Value constructors extracting native fields"
    )]
    pub(super) fn emit_fln_inspect_helper(
        &mut self,
        opt_suf_ty: LlvmType,
        pair_ty: LlvmType,
        pair_sz: u32,
        pair_kind: u32,
    ) {
        let saved = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let v = LlvmVal::new(LlvmType::Ptr, "%v");
        let tag = self.rt.emit_load_ctor_tag(&mut self.fw, &v);
        let mut lbls = Vec::new();
        for i in 0..10 {
            lbls.push(self.fw.fresh_label(&format!("fi.c{i}")));
        }
        let l_end = self.fw.fresh_label("fi.end");
        let mut sw = format!("switch i32 {}, label %{l_end} [", tag.repr);
        for (i, l) in lbls.iter().enumerate() {
            let _ = write!(sw, " i32 {i}, label %{l}");
        }
        sw.push_str(" ]");
        self.fw.emit_term(&sw);

        let store_opt_suf = |this: &mut Self, opt_val: &LlvmVal| {
            let sv = if let LlvmType::Agg(_) = opt_suf_ty {
                let flg = this.fw.fresh_reg("is.f");
                let pay = this.fw.fresh_reg("is.p");
                let sel = this.fw.fresh_reg("is.s");
                this.fw.emit(&format!(
                    "{flg} = extractvalue {} {}, 0",
                    opt_suf_ty.ir_name(),
                    opt_val.repr
                ));
                this.fw.emit(&format!(
                    "{pay} = extractvalue {} {}, 1",
                    opt_suf_ty.ir_name(),
                    opt_val.repr
                ));
                this.fw
                    .emit(&format!("{sel} = select i1 {flg}, i32 {pay}, i32 -1"));
                sel
            } else {
                let t = this.rt.emit_load_ctor_tag(&mut this.fw, opt_val);
                let is_s = this.fw.fresh_reg("is.is");
                this.fw.emit(&format!("{is_s} = icmp eq i32 {}, 1", t.repr));
                this.emit_cond_phi(
                    &is_s,
                    LlvmType::I32,
                    "isuf",
                    |t| {
                        let f = t.rt.emit_load_aggregate_field(
                            &mut t.fw,
                            t.catalog,
                            opt_val,
                            &[LlvmType::Ptr],
                            0,
                        );
                        super::unboxed::emit_unbox_value(
                            t.catalog,
                            t.mw,
                            t.rt,
                            &mut t.fw,
                            &f,
                            LlvmType::I32,
                            false,
                        )
                    },
                    |_| LlvmVal::new(LlvmType::I32, "-1"),
                )
                .repr
            };
            this.fw.emit(&format!("store i32 {sv}, ptr %so"));
        };

        self.fw.start_block(&lbls[0]);
        self.fw.emit_term(&format!("br label %{l_end}"));

        self.fw.start_block(&lbls[1]);
        let b_ft = self
            .registry
            .lookup("Fln", "Bool")
            .map_or(LlvmType::I1, |c| c.field_types[0]);
        let bv = self
            .rt
            .emit_load_aggregate_field(&mut self.fw, self.catalog, &v, &[b_ft], 0);
        let b32 = self.coerce(bv, LlvmType::I32);
        self.fw.emit(&format!("store i32 {}, ptr %bo", b32.repr));
        self.fw.emit_term(&format!("br label %{l_end}"));

        self.fw.start_block(&lbls[2]);
        let bi = self.rt.emit_load_aggregate_field(
            &mut self.fw,
            self.catalog,
            &v,
            &[LlvmType::Ptr, opt_suf_ty],
            0,
        );
        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &bi);
        self.fw.emit(&format!("store ptr {}, ptr %p0", bi.repr));
        let os = self.rt.emit_load_aggregate_field(
            &mut self.fw,
            self.catalog,
            &v,
            &[LlvmType::Ptr, opt_suf_ty],
            1,
        );
        store_opt_suf(self, &os);
        self.fw.emit_term(&format!("br label %{l_end}"));

        for idx in [3usize, 5, 6, 7] {
            self.fw.start_block(&lbls[idx]);
            let p = self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                &v,
                &[LlvmType::Ptr],
                0,
            );
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &p);
            self.fw.emit(&format!("store ptr {}, ptr %p0", p.repr));
            self.fw.emit_term(&format!("br label %{l_end}"));
        }

        self.fw.start_block(&lbls[4]);
        let dv = self.rt.emit_load_aggregate_field(
            &mut self.fw,
            self.catalog,
            &v,
            &[LlvmType::F64, opt_suf_ty],
            0,
        );
        self.fw.emit(&format!("store double {}, ptr %do", dv.repr));
        let os = self.rt.emit_load_aggregate_field(
            &mut self.fw,
            self.catalog,
            &v,
            &[LlvmType::F64, opt_suf_ty],
            1,
        );
        store_opt_suf(self, &os);
        self.fw.emit_term(&format!("br label %{l_end}"));

        self.fw.start_block(&lbls[8]);
        let pairs =
            self.rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, &v, &[LlvmType::Ptr], 0);
        let n = self.fw.fresh_reg("ir.n");
        self.fw.emit(&format!(
            "{n} = call i32 @flick_array_len(ptr {})",
            pairs.repr
        ));
        let ptr_sz = u32::from(self.rt.profile.pointer_bits / 8);
        let ks =
            self.emit_array_new_for_layout(&n, &n, LlvmType::Ptr, ptr_sz, 1, TAG_LIST, "ir.ks");
        let vs =
            self.emit_array_new_for_layout(&n, &n, LlvmType::Ptr, ptr_sz, 1, TAG_LIST, "ir.vs");
        let ip = self.fw.fresh_reg("ir.ip");
        self.fw.emit_alloca(&ip, "i32");
        self.fw.emit(&format!("store i32 0, ptr {ip}"));
        let lc = self.fw.fresh_label("ir.c");
        let lb = self.fw.fresh_label("ir.b");
        let le = self.fw.fresh_label("ir.e");
        self.fw.emit_term(&format!("br label %{lc}"));
        self.fw.start_block(&lc);
        let i = self.fw.fresh_reg("ir.i");
        let lt = self.fw.fresh_reg("ir.lt");
        self.fw.emit(&format!("{i} = load i32, ptr {ip}"));
        self.fw.emit(&format!("{lt} = icmp slt i32 {i}, {n}"));
        self.fw
            .emit_term(&format!("br i1 {lt}, label %{lb}, label %{le}"));
        self.fw.start_block(&lb);
        let el = super::collections::emit_array_element_load(
            self,
            &pairs,
            &LlvmVal::new(LlvmType::I32, i.clone()),
            pair_ty,
            pair_sz,
            pair_kind,
        );
        let (fk, fv) = if let LlvmType::Agg(agg_id) = pair_ty {
            (
                emit_extract_unboxed_field(self.catalog, &mut self.fw, &el, agg_id, 0, 0),
                emit_extract_unboxed_field(self.catalog, &mut self.fw, &el, agg_id, 0, 1),
            )
        } else {
            let k = self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                &el,
                &[LlvmType::Ptr, LlvmType::Ptr],
                0,
            );
            let val = self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                &el,
                &[LlvmType::Ptr, LlvmType::Ptr],
                1,
            );
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &k);
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &el);
            (k, val)
        };
        self.fw.emit(&format!(
            "call void @flick_array_store_ptr(ptr {ks}, i32 {i}, ptr {})",
            fk.repr
        ));
        self.fw.emit(&format!(
            "call void @flick_array_store_ptr(ptr {vs}, i32 {i}, ptr {})",
            fv.repr
        ));
        let ni = self.fw.fresh_reg("ir.ni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {ip}"));
        self.fw.emit_term(&format!("br label %{lc}"));
        self.fw.start_block(&le);
        self.fw.emit(&format!("store ptr {ks}, ptr %p0"));
        self.fw.emit(&format!("store ptr {vs}, ptr %p1"));
        self.fw.emit_term(&format!("br label %{l_end}"));

        self.fw.start_block(&lbls[9]);
        let nm = self.rt.emit_load_aggregate_field(
            &mut self.fw,
            self.catalog,
            &v,
            &[LlvmType::Ptr, LlvmType::Ptr, LlvmType::Ptr],
            1,
        );
        let args = self.rt.emit_load_aggregate_field(
            &mut self.fw,
            self.catalog,
            &v,
            &[LlvmType::Ptr, LlvmType::Ptr, LlvmType::Ptr],
            2,
        );
        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &nm);
        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &args);
        self.fw.emit(&format!("store ptr {}, ptr %p0", nm.repr));
        self.fw.emit(&format!("store ptr {}, ptr %p1", args.repr));
        self.fw.emit_term(&format!("br label %{l_end}"));

        self.fw.start_block(&l_end);
        self.fw.emit_term(&format!("ret i32 {}", tag.repr));
        let body = mem::replace(&mut self.fw, saved).into_body();
        self.mw.push_function(&format!(
            "define internal i32 @__fln_inspect(ptr %v, ptr %bo, ptr %do, ptr %so, ptr %p0, ptr %p1) {{\n{body}}}"
        ));
    }

    pub(super) fn emit_rt_codec_result(
        &mut self,
        ok: &str,
        out_slot: &str,
        path_slot: &str,
        msg_slot: &str,
        unbox_ok_ty: Option<&TypeRef>,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let out_ty = ret_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let slot = self.fw.fresh_reg("rc.res");
        self.fw.emit_alloca(&slot, &out_ty.ir_name());
        let l_ok = self.fw.fresh_label("rc.ok");
        let l_err = self.fw.fresh_label("rc.err");
        let l_end = self.fw.fresh_label("rc.end");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_ok);
        let raw = self.fw.fresh_reg("rc.ov");
        self.fw.emit(&format!("{raw} = load ptr, ptr {out_slot}"));
        let unb = if let Some(okt) = unbox_ok_ty {
            self.emit_unbox_large_agg_if_needed(LlvmVal::new(LlvmType::Ptr, raw), okt)
        } else {
            LlvmVal::new(LlvmType::Ptr, raw)
        };
        let ok_v = self.emit_schema_result(true, unb, ret_ty);
        let ok_c = self.coerce(ok_v, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {slot}",
            out_ty.ir_name(),
            ok_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_err);
        let pm = self.fw.fresh_reg("rc.pm");
        let pp = self.fw.fresh_reg("rc.pp");
        self.fw.emit(&format!("{pm} = load ptr, ptr {msg_slot}"));
        self.fw.emit(&format!("{pp} = load ptr, ptr {path_slot}"));
        let err_v = self.emit_schema_error_result_vals(
            LlvmVal::new(LlvmType::Ptr, pm),
            LlvmVal::new(LlvmType::Ptr, pp),
            ret_ty,
        );
        let err_c = self.coerce(err_v, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {slot}",
            out_ty.ir_name(),
            err_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let fv = self.fw.fresh_reg("rc.v");
        self.fw
            .emit(&format!("{fv} = load {}, ptr {slot}", out_ty.ir_name()));
        LlvmVal::new(out_ty, fv)
    }
}
