//! `JsonPointer`, `JsonPatch`, `Schema.arbitrary`, and `Arbitrary.*` foreign lowering.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::TypeRef;

use super::expr::FnLower;
use super::ir_writer::ModuleWriter;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::{RuntimeEmitter, TAG_ADT};
use super::types::LlvmType;

impl RuntimeEmitter {
    pub fn require_json_patch(&mut self, mw: &mut ModuleWriter) {
        self.require_json(mw);
        for (sym, decl) in [
            (
                "flick_json_ptr_escape",
                "declare ptr @flick_json_ptr_escape(ptr) nounwind",
            ),
            (
                "flick_json_ptr_unescape",
                "declare ptr @flick_json_ptr_unescape(ptr) nounwind",
            ),
            (
                "flick_json_ptr_parse_uri_fragment",
                "declare ptr @flick_json_ptr_parse_uri_fragment(ptr) nounwind",
            ),
            (
                "flick_json_ptr_format_uri_fragment",
                "declare ptr @flick_json_ptr_format_uri_fragment(ptr) nounwind",
            ),
            (
                "flick_json_patch_get",
                "declare ptr @flick_json_patch_get(ptr, ptr, i32, i32, i32) nounwind",
            ),
            (
                "flick_json_patch_apply",
                "declare ptr @flick_json_patch_apply(ptr, ptr, i32, i32, i32, ptr) nounwind",
            ),
        ] {
            mw.declare_extern(sym, decl);
        }
    }

    pub fn require_arbitrary(&mut self, mw: &mut ModuleWriter) {
        self.require_test(mw);
        self.require_schema_rt(mw);
        for (sym, decl) in [
            (
                "flick_schema_arbitrary",
                "declare ptr @flick_schema_arbitrary(ptr) nounwind",
            ),
            (
                "flick_arb_from_schema",
                "declare ptr @flick_arb_from_schema(ptr) nounwind",
            ),
            (
                "flick_arb_constant",
                "declare ptr @flick_arb_constant(ptr) nounwind",
            ),
            (
                "flick_arb_list",
                "declare ptr @flick_arb_list(i32, i32, ptr) nounwind",
            ),
            (
                "flick_arb_map",
                "declare ptr @flick_arb_map(ptr, ptr) nounwind",
            ),
            (
                "flick_arb_filter",
                "declare ptr @flick_arb_filter(ptr, ptr) nounwind",
            ),
            (
                "flick_arb_check",
                "declare ptr @flick_arb_check(i32, i32, i32, i32, double, ptr, ptr, i32, i32, i32, i32, i32)",
            ),
        ] {
            mw.declare_extern(sym, decl);
        }
    }
}

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches JsonPointer, JsonPatch, Schema.arbitrary, and Arbitrary.* intrinsics"
    )]
    pub(super) fn try_lower_json_patch_arb_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Option<LlvmVal> {
        let ret_ty = whole.ty.as_ref();
        match (fmod, fname) {
            ("flick:JsonPointer", "escapeToken" | "unescapeToken" | "formatUriFragment")
                if evaled.len() == 1 =>
            {
                self.rt.require_json_patch(self.mw);
                let arg = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let cfn = match fname {
                    "escapeToken" => "flick_json_ptr_escape",
                    "unescapeToken" => "flick_json_ptr_unescape",
                    _ => "flick_json_ptr_format_uri_fragment",
                };
                let out = self.fw.fresh_reg("jptr");
                self.fw
                    .emit(&format!("{out} = call ptr @{cfn}(ptr {})", arg.repr));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arg);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("flick:JsonPointer", "parseUriFragment") if evaled.len() == 1 => {
                self.rt.require_json_patch(self.mw);
                let arg = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let raw = self.fw.fresh_reg("jp.raw");
                self.fw.emit(&format!(
                    "{raw} = call ptr @flick_json_ptr_parse_uri_fragment(ptr {})",
                    arg.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arg);
                let ok = self.fw.fresh_reg("jp.ok");
                self.fw.emit(&format!("{ok} = icmp ne ptr {raw}, null"));
                Some(self.emit_cond_option(&ok, ret_ty, |_| LlvmVal::new(LlvmType::Ptr, raw)))
            }
            ("flick:JsonPatch", "flickGet") if evaled.len() == 2 => {
                self.rt.require_json_patch(self.mw);
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let b = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let (add_t, del_t, rep_t) = self.json_patch_op_tags();
                let out = self.fw.fresh_reg("jpat.g");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_json_patch_get(ptr {}, ptr {}, i32 {add_t}, i32 {del_t}, i32 {rep_t})",
                    a.repr, b.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &a);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &b);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("flick:JsonPatch", "flickApply") if evaled.len() == 2 => {
                Some(self.emit_json_patch_apply(&evaled[0], &evaled[1], ret_ty))
            }
            ("flick:rt", "schemaArbitrary") | ("flick:Arbitrary", "schema")
                if evaled.len() == 1 =>
            {
                self.rt.require_arbitrary(self.mw);
                let s = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("sarb");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_arbitrary(ptr {})",
                    s.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("flick:Arbitrary", "flickSchema") if evaled.len() == 2 => {
                self.rt.require_arbitrary(self.mw);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let s = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("sarb2");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_arbitrary(ptr {})",
                    s.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("flick:Arbitrary", "Constant") if evaled.len() == 1 => {
                self.rt.require_arbitrary(self.mw);
                let v =
                    self.emit_box_large_agg_if_needed(evaled[0].clone(), raw_args[0].ty.as_ref());
                let out = self.fw.fresh_reg("arbc");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_arb_constant(ptr {})",
                    v.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("flick:Arbitrary", "flickArray") if evaled.len() == 2 => {
                self.rt.require_arbitrary(self.mw);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let el = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("arbl");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_arb_list(i32 0, i32 6, ptr {})",
                    el.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("flick:Arbitrary", "map" | "filter") if evaled.len() == 2 => {
                self.rt.require_arbitrary(self.mw);
                let f = self.box_schema_unary_cl(&evaled[0], raw_args[0].ty.as_ref());
                let base = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let cfn = if fname == "map" {
                    "flick_arb_map"
                } else {
                    "flick_arb_filter"
                };
                let out = self.fw.fresh_reg("arbm");
                self.fw.emit(&format!(
                    "{out} = call ptr @{cfn}(ptr {}, ptr {})",
                    f.repr, base.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("flick:Arbitrary", "flickCheckEffect") if evaled.len() == 3 => {
                Some(self.emit_arb_check_call(evaled, raw_args, ret_ty))
            }
            _ => None,
        }
    }

    fn json_patch_op_tags(&self) -> (u32, u32, u32) {
        let add_t = self
            .registry
            .lookup("JsonPatch", "Add")
            .map_or(0, |c| c.tag);
        let del_t = self
            .registry
            .lookup("JsonPatch", "Remove")
            .map_or(1, |c| c.tag);
        let rep_t = self
            .registry
            .lookup("JsonPatch", "Replace")
            .map_or(2, |c| c.tag);
        (add_t, del_t, rep_t)
    }

    fn emit_json_patch_apply(
        &mut self,
        ops: &LlvmVal,
        doc: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_json_patch(self.mw);
        let ops_p = self.coerce(ops.clone(), LlvmType::Ptr);
        let doc_p = self.coerce(doc.clone(), LlvmType::Ptr);
        let (add_t, del_t, rep_t) = self.json_patch_op_tags();
        let es = self.fw.fresh_reg("jpa.e");
        self.fw.emit_alloca(&es, "ptr");
        self.fw.emit(&format!("store ptr null, ptr {es}"));
        let res_doc = self.fw.fresh_reg("jpa.d");
        self.fw.emit(&format!(
            "{res_doc} = call ptr @flick_json_patch_apply(ptr {}, ptr {}, i32 {add_t}, i32 {del_t}, i32 {rep_t}, ptr {es})",
            ops_p.repr, doc_p.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &ops_p);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &doc_p);
        let ok = self.fw.fresh_reg("jpa.ok");
        self.fw.emit(&format!("{ok} = icmp ne ptr {res_doc}, null"));
        let out_ty = ret_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let slot = self.fw.fresh_reg("jpa.r");
        self.fw.emit_alloca(&slot, &out_ty.ir_name());
        let l_ok = self.fw.fresh_label("jpa.ok");
        let l_err = self.fw.fresh_label("jpa.err");
        let l_end = self.fw.fresh_label("jpa.end");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_ok);
        let ok_v = self.emit_schema_result(true, LlvmVal::new(LlvmType::Ptr, res_doc), ret_ty);
        let ok_c = self.coerce(ok_v, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {slot}",
            out_ty.ir_name(),
            ok_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_err);
        let msg = self.fw.fresh_reg("jpa.m");
        self.fw.emit(&format!("{msg} = load ptr, ptr {es}"));
        let pe_tag = self
            .registry
            .lookup("JsonPatch", "PatchError")
            .map_or(0, |c| c.tag);
        let pe = self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            pe_tag,
            &[LlvmVal::new(LlvmType::Ptr, msg)],
        );
        let err_v = self.emit_schema_result(false, pe, ret_ty);
        let err_c = self.coerce(err_v, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {slot}",
            out_ty.ir_name(),
            err_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let fv = self.fw.fresh_reg("jpa.v");
        self.fw
            .emit(&format!("{fv} = load {}, ptr {slot}", out_ty.ir_name()));
        LlvmVal::new(out_ty, fv)
    }

    fn emit_arb_check_call(
        &mut self,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_arbitrary(self.mw);
        let opts = self.emit_box_large_agg_if_needed(evaled[0].clone(), raw_args[0].ty.as_ref());
        let prop = self.box_schema_unary_cl(&evaled[1], raw_args[1].ty.as_ref());
        let arb = self.coerce(evaled[2].clone(), LlvmType::Ptr);
        let runs_raw = self.emit_dict_opt_i32(&opts, "runs", 20);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &opts);
        let passed_t = self
            .registry
            .lookup("Arbitrary", "Passed")
            .map_or(0, |c| c.tag);
        let fals_t = self
            .registry
            .lookup("Arbitrary", "Falsified")
            .map_or(1, |c| c.tag);
        let exh_t = self
            .registry
            .lookup("Arbitrary", "Exhausted")
            .map_or(2, |c| c.tag);
        let rf_t = self
            .registry
            .lookup("Arbitrary", "ReturnedFalse")
            .map_or(0, |c| c.tag);
        let pe_t = self
            .registry
            .lookup("Arbitrary", "PropertyError")
            .map_or(1, |c| c.tag);
        let out = self.fw.fresh_reg("achk");
        self.fw.emit(&format!(
            "{out} = call ptr @flick_arb_check(i32 {}, i32 4, i32 100, i32 1, double 42.0, ptr {}, ptr {}, i32 {passed_t}, i32 {fals_t}, i32 {exh_t}, i32 {rf_t}, i32 {pe_t})",
            runs_raw.repr, prop.repr, arb.repr
        ));
        if let Some(rt) = ret_ty {
            self.emit_unbox_large_agg_if_needed(LlvmVal::new(LlvmType::Ptr, out), rt)
        } else {
            LlvmVal::new(LlvmType::Ptr, out)
        }
    }

    fn emit_dict_opt_i32(&mut self, dict: &LlvmVal, key: &str, default_v: i32) -> LlvmVal {
        self.require_record_row_decls();
        let k = self.rt.emit_utf16_literal(self.mw, &mut self.fw, key);
        let got = self.fw.fresh_reg("do.g");
        self.fw.emit(&format!(
            "{got} = call ptr @flick_rec_get_utf16(ptr {}, ptr {})",
            dict.repr, k.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &k);
        let has = self.fw.fresh_reg("do.h");
        self.fw.emit(&format!("{has} = icmp ne ptr {got}, null"));
        self.emit_cond_phi(
            &has,
            LlvmType::I32,
            "dopt",
            |this| {
                let gv = LlvmVal::new(LlvmType::Ptr, got.clone());
                let t = this.rt.emit_load_ctor_tag(&mut this.fw, &gv);
                let is_s = this.fw.fresh_reg("do.is");
                this.fw.emit(&format!("{is_s} = icmp eq i32 {}, 1", t.repr));
                let v = this.emit_cond_phi(
                    &is_s,
                    LlvmType::I32,
                    "dos",
                    |t2| {
                        let f = t2.rt.emit_load_aggregate_field(
                            &mut t2.fw,
                            t2.catalog,
                            &gv,
                            &[LlvmType::Ptr],
                            0,
                        );
                        super::unboxed::emit_unbox_value(
                            t2.catalog,
                            t2.mw,
                            t2.rt,
                            &mut t2.fw,
                            &f,
                            LlvmType::I32,
                            false,
                        )
                    },
                    |_| LlvmVal::new(LlvmType::I32, default_v.to_string()),
                );
                emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, &gv);
                v
            },
            |_| LlvmVal::new(LlvmType::I32, default_v.to_string()),
        )
    }
}
