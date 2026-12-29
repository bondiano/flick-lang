//! `Schema` / `Codec` / `Json` foreign call dispatch for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::TypeRef;

use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::schema_json_dec::ensure_json_decoder;
use super::schema_json_enc::ensure_json_encoder;
use super::schema_plan::{NativeCodecKind, NativeSchemaPlan};
use super::types::LlvmType;

impl FnLower<'_> {
    /// Zero-cost short-circuit for pure static `Schema.*` / `Codec.json` / `Codec.fln`
    /// witness constructors before evaluating their sub-expressions.
    pub(super) fn try_lower_pure_schema_ctor(fname: &str) -> Option<LlvmVal> {
        match fname {
            "schemaUnit"
            | "schemaBool"
            | "schemaInt"
            | "schemaInt8"
            | "schemaInt16"
            | "schemaInt64"
            | "schemaUInt8"
            | "schemaUInt16"
            | "schemaUInt32"
            | "schemaUInt64"
            | "schemaNumber"
            | "schemaFloat32"
            | "schemaString"
            | "schemaBigint"
            | "schemaNever"
            | "schemaUnknown"
            | "schemaList"
            | "schemaOption"
            | "schemaResult"
            | "schemaRedacted"
            | "schemaOpaque"
            | "schemaWithGenerator"
            | "schemaField"
            | "schemaRecordOf"
            | "schemaItem"
            | "schemaTupleOf"
            | "schemaCase"
            | "schemaAdtOf"
            | "schemaLazyOf"
            | "schemaRecursive"
            | "schemaUnboxed"
            | "schemaLiterals"
            | "schemaEnumTags"
            | "schemaRefinedOf"
            | "schemaJsonCodec"
            | "schemaFlnCodec"
            | "codecBool"
            | "codecList"
            | "codecTaggedOption" => Some(LlvmVal::new(LlvmType::Ptr, "null")),
            _ => None,
        }
    }

    /// Lowers `Json.parse`, `Json.stringify`, `identity`, `markInert`,
    /// `Codec.encode_result`, `Codec.decode_result`, `Codec.encode`, and `Codec.decode`.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches JSON parse/stringify and typed Codec encode/decode intrinsics"
    )]
    pub(super) fn try_lower_schema_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Option<LlvmVal> {
        if fmod != "flick:rt" {
            return None;
        }
        if let Some(val) = self.try_lower_effect_codec_foreign(fname, evaled, args, whole) {
            return Some(val);
        }
        let ret_ty = whole.ty.as_ref();
        match fname {
            "identity" | "markInert" if evaled.len() == 1 => {
                let target =
                    ret_ty.map_or(evaled[0].ty, |t| self.catalog.resolve_type(self.program, t));
                Some(self.coerce(evaled[0].clone(), target))
            }
            "jsonStringify" if evaled.len() == 1 => {
                self.rt.require_json(self.mw);
                let doc = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("jstr");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_json_stringify(ptr {})",
                    doc.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &doc);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "jsonParse" if evaled.len() == 1 => {
                self.rt.require_json(self.mw);
                let txt = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let err_slot = self.fw.fresh_reg("jp.err");
                self.fw.emit_alloca(&err_slot, "ptr");
                self.fw.emit(&format!("store ptr null, ptr {err_slot}"));
                let doc = self.fw.fresh_reg("jp.doc");
                self.fw.emit(&format!(
                    "{doc} = call ptr @flick_json_parse(ptr {}, ptr {err_slot})",
                    txt.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &txt);
                let ok_b = self.fw.fresh_reg("jp.ok");
                self.fw.emit(&format!("{ok_b} = icmp ne ptr {doc}, null"));
                let out_ty = ret_ty.map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let res_slot = self.fw.fresh_reg("jp.res");
                self.fw.emit_alloca(&res_slot, &out_ty.ir_name());
                let l_ok = self.fw.fresh_label("jp.ok");
                let l_err = self.fw.fresh_label("jp.err");
                let l_end = self.fw.fresh_label("jp.done");
                self.fw
                    .emit_term(&format!("br i1 {ok_b}, label %{l_ok}, label %{l_err}"));
                self.fw.start_block(&l_ok);
                let ok_v = self.emit_schema_result(true, LlvmVal::new(LlvmType::Ptr, doc), ret_ty);
                let ok_c = self.coerce(ok_v, out_ty);
                self.fw.emit(&format!(
                    "store {} {}, ptr {res_slot}",
                    out_ty.ir_name(),
                    ok_c.repr
                ));
                self.fw.emit_term(&format!("br label %{l_end}"));
                self.fw.start_block(&l_err);
                let msg = self.fw.fresh_reg("jp.msg");
                self.fw.emit(&format!("{msg} = load ptr, ptr {err_slot}"));
                let err_v =
                    self.emit_schema_error_result(LlvmVal::new(LlvmType::Ptr, msg), "", ret_ty);
                let err_c = self.coerce(err_v, out_ty);
                self.fw.emit(&format!(
                    "store {} {}, ptr {res_slot}",
                    out_ty.ir_name(),
                    err_c.repr
                ));
                self.fw.emit_term(&format!("br label %{l_end}"));
                self.fw.start_block(&l_end);
                let fv = self.fw.fresh_reg("jp.v");
                self.fw
                    .emit(&format!("{fv} = load {}, ptr {res_slot}", out_ty.ir_name()));
                Some(LlvmVal::new(out_ty, fv))
            }
            "codecEncodeResult" if evaled.len() == 2 => {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                match self.resolve_codec_plan(args[0]) {
                    Some(NativeCodecKind::Json(fallback_plan)) => {
                        let plan = self.plan_from_val_expr_ty(args[1]).unwrap_or(fallback_plan);
                        Some(self.emit_json_encode_call(&plan, &evaled[1], ret_ty))
                    }
                    Some(NativeCodecKind::Fln(fallback_plan)) => {
                        let plan = self.plan_from_val_expr_ty(args[1]).unwrap_or(fallback_plan);
                        Some(self.emit_fln_val_encode_call(&plan, &evaled[1], ret_ty))
                    }
                    None => {
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                        let msg = self.rt.emit_utf16_literal(
                            self.mw,
                            &mut self.fw,
                            "dynamic codec encode fallback",
                        );
                        Some(self.emit_schema_error_result(msg, "(root)", ret_ty))
                    }
                }
            }
            "codecDecodeResult" if evaled.len() == 2 => {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                match self.resolve_codec_plan(args[0]) {
                    Some(NativeCodecKind::Json(fallback_plan)) => {
                        let plan = self.plan_from_result_ok_ty(ret_ty).unwrap_or(fallback_plan);
                        Some(self.emit_json_decode_call(&plan, &evaled[1], ret_ty))
                    }
                    Some(NativeCodecKind::Fln(fallback_plan)) => {
                        let plan = self.plan_from_result_ok_ty(ret_ty).unwrap_or(fallback_plan);
                        Some(self.emit_fln_val_decode_call(&plan, &evaled[1], ret_ty))
                    }
                    None => {
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                        let msg = self.rt.emit_utf16_literal(
                            self.mw,
                            &mut self.fw,
                            "dynamic codec decode fallback",
                        );
                        Some(self.emit_schema_error_result(msg, "(root)", ret_ty))
                    }
                }
            }
            _ => None,
        }
    }

    fn emit_json_encode_call(
        &mut self,
        plan: &NativeSchemaPlan,
        val: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_json(self.mw);
        let enc_fn = ensure_json_encoder(self.catalog, self.mw, self.rt, plan);
        let coerced = self.coerce(val.clone(), plan.llvm_type());
        let stack = self.fw.fresh_reg("je.stk");
        let jbuf = self.fw.fresh_reg("je.buf");
        self.fw.emit_alloca(&stack, "[2048 x i16]");
        self.fw.emit_alloca(&jbuf, "{ ptr, i32, i32, i32 }");
        self.fw.emit(&format!(
            "call void @flick_jbuf_init(ptr {jbuf}, ptr {stack}, i32 2048)"
        ));
        let ok = self.fw.fresh_reg("je.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @{enc_fn}({} {}, ptr {jbuf})",
            coerced.ty.ir_name(),
            coerced.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &coerced);
        let out_ty = ret_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let res_slot = self.fw.fresh_reg("je.res");
        self.fw.emit_alloca(&res_slot, &out_ty.ir_name());
        let l_ok = self.fw.fresh_label("je.ok");
        let l_err = self.fw.fresh_label("je.err");
        let l_end = self.fw.fresh_label("je.done");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_ok);
        let doc = self.fw.fresh_reg("je.doc");
        self.fw.emit(&format!(
            "{doc} = call ptr @flick_jbuf_finish_json(ptr {jbuf})"
        ));
        let ok_v = self.emit_schema_result(true, LlvmVal::new(LlvmType::Ptr, doc), ret_ty);
        let ok_c = self.coerce(ok_v, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            ok_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_err);
        self.fw
            .emit(&format!("call void @flick_jbuf_dispose(ptr {jbuf})"));
        let msg = self
            .rt
            .emit_utf16_literal(self.mw, &mut self.fw, "JSON encode failed");
        let err_v = self.emit_schema_error_result(msg, "", ret_ty);
        let err_c = self.coerce(err_v, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            err_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let fv = self.fw.fresh_reg("je.v");
        self.fw
            .emit(&format!("{fv} = load {}, ptr {res_slot}", out_ty.ir_name()));
        LlvmVal::new(out_ty, fv)
    }

    fn emit_json_decode_call(
        &mut self,
        plan: &NativeSchemaPlan,
        input: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_json(self.mw);
        let dec_fn = ensure_json_decoder(self.catalog, self.mw, self.rt, plan);
        let doc = self.coerce(input.clone(), LlvmType::Ptr);
        let root = self.fw.fresh_reg("jd.root");
        self.fw.emit(&format!(
            "{root} = call i32 @flick_json_root(ptr {})",
            doc.repr
        ));
        let val_ty = plan.llvm_type();
        let val_slot = self.fw.fresh_reg("jd.val");
        self.fw.emit_alloca(&val_slot, &val_ty.ir_name());
        let ok = self.fw.fresh_reg("jd.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @{dec_fn}(ptr {}, i32 {root}, ptr {val_slot})",
            doc.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &doc);
        let out_ty = ret_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let res_slot = self.fw.fresh_reg("jd.res");
        self.fw.emit_alloca(&res_slot, &out_ty.ir_name());
        let l_ok = self.fw.fresh_label("jd.ok");
        let l_err = self.fw.fresh_label("jd.err");
        let l_end = self.fw.fresh_label("jd.done");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_ok);
        let loaded = self.fw.fresh_reg("jd.lv");
        self.fw.emit(&format!(
            "{loaded} = load {}, ptr {val_slot}",
            val_ty.ir_name()
        ));
        let ok_v = self.emit_schema_result(true, LlvmVal::new(val_ty, loaded), ret_ty);
        let ok_c = self.coerce(ok_v, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            ok_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_err);
        let msg = self
            .rt
            .emit_utf16_literal(self.mw, &mut self.fw, "JSON decode failed");
        let err_v = self.emit_schema_error_result(msg, "", ret_ty);
        let err_c = self.coerce(err_v, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            err_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let fv = self.fw.fresh_reg("jd.v");
        self.fw
            .emit(&format!("{fv} = load {}, ptr {res_slot}", out_ty.ir_name()));
        LlvmVal::new(out_ty, fv)
    }
}
