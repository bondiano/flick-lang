//! Effectful `Codec.decode` / `Codec.encode` lowering (throws `SchemaError` on failure).

use flick_backend_support::specialize::SpecExpr;

use super::expr::FnLower;
use super::kernel_par_tramp::pack_to_i64;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::schema_json_dec::ensure_json_decoder;
use super::schema_json_enc::ensure_json_encoder;
use super::schema_plan::{NativeCodecKind, NativeSchemaPlan};
use super::types::{LlvmType, llvm_type_of_rep_unboxed};
use super::unboxed::{emit_extract_unboxed_field, emit_test_unboxed_tag};

impl FnLower<'_> {
    pub(super) fn try_lower_effect_codec_foreign(
        &mut self,
        fname: &str,
        evaled: &[LlvmVal],
        args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Option<LlvmVal> {
        let ret_ty = whole.ty.as_ref();
        match fname {
            "codecDecode" if evaled.len() == 2 => {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                match self.resolve_codec_plan(args[0]) {
                    Some(NativeCodecKind::Json(fallback_plan)) => {
                        let plan = self.plan_from_val_expr_ty(whole).unwrap_or(fallback_plan);
                        Some(self.emit_json_decode_effect(&plan, &evaled[1], whole))
                    }
                    Some(NativeCodecKind::Fln(fallback_plan)) => {
                        let plan = self.plan_from_val_expr_ty(whole).unwrap_or(fallback_plan);
                        let res = self.emit_fln_val_decode_call(&plan, &evaled[1], ret_ty);
                        Some(self.emit_throw_on_schema_err(&res, whole))
                    }
                    None => {
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                        Some(self.emit_schema_throw("dynamic codec decode fallback", whole))
                    }
                }
            }
            "codecEncode" if evaled.len() == 2 => {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                match self.resolve_codec_plan(args[0]) {
                    Some(NativeCodecKind::Json(fallback_plan)) => {
                        let plan = self.plan_from_val_expr_ty(args[1]).unwrap_or(fallback_plan);
                        Some(self.emit_json_encode_effect(&plan, &evaled[1], whole))
                    }
                    Some(NativeCodecKind::Fln(fallback_plan)) => {
                        let plan = self.plan_from_val_expr_ty(args[1]).unwrap_or(fallback_plan);
                        let res = self.emit_fln_val_encode_call(&plan, &evaled[1], ret_ty);
                        Some(self.emit_throw_on_schema_err(&res, whole))
                    }
                    None => {
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                        Some(self.emit_schema_throw("dynamic codec encode fallback", whole))
                    }
                }
            }
            _ => None,
        }
    }

    pub(super) fn emit_schema_throw(&mut self, msg: &str, whole: &SpecExpr) -> LlvmVal {
        let msg_s = self.rt.emit_utf16_literal(self.mw, &mut self.fw, msg);
        let err_obj = self.emit_schema_error_obj(msg_s, "");
        let (ebits, eptr) = pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &err_obj);
        if self.rt.profile.supports_posix_host {
            self.rt.require_par_stream(self.mw);
            self.fw.emit(&format!(
                "call void @flick_err_throw(i64 {ebits}, i32 {eptr})"
            ));
            self.fw.emit_term("unreachable");
        } else {
            self.emit_wasm_err_raise(&ebits, &eptr.to_string());
        }
        let out_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        LlvmVal::new(out_ty, out_ty.zero_lit())
    }

    fn emit_throw_on_schema_err(&mut self, res: &LlvmVal, whole: &SpecExpr) -> LlvmVal {
        let out_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        let ok_tag = self.registry.lookup("Prelude", "Ok").map_or(1, |c| c.tag);
        let is_ok = if let LlvmType::Agg(agg_id) = res.ty {
            emit_test_unboxed_tag(self.catalog, &mut self.fw, res, agg_id, ok_tag)
        } else {
            let tag = self.rt.emit_load_ctor_tag(&mut self.fw, res);
            let c = self.fw.fresh_reg("sce.ok");
            self.fw
                .emit(&format!("{c} = icmp eq i32 {}, {ok_tag}", tag.repr));
            LlvmVal::new(LlvmType::I1, c)
        };
        let l_ok = self.fw.fresh_label("sce.ok");
        let l_err = self.fw.fresh_label("sce.err");
        self.fw.emit_term(&format!(
            "br i1 {}, label %{l_ok}, label %{l_err}",
            is_ok.repr
        ));
        self.fw.start_block(&l_err);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, res);
        let _ = self.emit_schema_throw("codec operation failed", whole);
        self.fw.start_block(&l_ok);
        let payload = if let LlvmType::Agg(agg_id) = res.ty {
            emit_extract_unboxed_field(self.catalog, &mut self.fw, res, agg_id, ok_tag, 0)
        } else {
            self.rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, res, &[out_ty], 0)
        };
        if self.catalog.is_managed(payload.ty) {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &payload);
        }
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, res);
        self.coerce(payload, out_ty)
    }

    fn emit_json_decode_effect(
        &mut self,
        plan: &NativeSchemaPlan,
        input: &LlvmVal,
        whole: &SpecExpr,
    ) -> LlvmVal {
        self.rt.require_json(self.mw);
        let dec_fn = ensure_json_decoder(self.catalog, self.mw, self.rt, plan);
        let doc = self.coerce(input.clone(), LlvmType::Ptr);
        let root = self.fw.fresh_reg("jde.root");
        self.fw.emit(&format!(
            "{root} = call i32 @flick_json_root(ptr {})",
            doc.repr
        ));
        let val_ty = plan.llvm_type();
        let val_slot = self.fw.fresh_reg("jde.val");
        self.fw.emit_alloca(&val_slot, &val_ty.ir_name());
        let ok = self.fw.fresh_reg("jde.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @{dec_fn}(ptr {}, i32 {root}, ptr {val_slot})",
            doc.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &doc);
        let l_ok = self.fw.fresh_label("jde.ok");
        let l_err = self.fw.fresh_label("jde.err");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_err);
        let _ = self.emit_schema_throw("JSON decode failed", whole);
        self.fw.start_block(&l_ok);
        let loaded = self.fw.fresh_reg("jde.lv");
        self.fw.emit(&format!(
            "{loaded} = load {}, ptr {val_slot}",
            val_ty.ir_name()
        ));
        let out_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        self.coerce(LlvmVal::new(val_ty, loaded), out_ty)
    }

    fn emit_json_encode_effect(
        &mut self,
        plan: &NativeSchemaPlan,
        val: &LlvmVal,
        whole: &SpecExpr,
    ) -> LlvmVal {
        self.rt.require_json(self.mw);
        let enc_fn = ensure_json_encoder(self.catalog, self.mw, self.rt, plan);
        let coerced = self.coerce(val.clone(), plan.llvm_type());
        let stack = self.fw.fresh_reg("jee.stk");
        let jbuf = self.fw.fresh_reg("jee.buf");
        self.fw.emit_alloca(&stack, "[2048 x i16]");
        self.fw.emit_alloca(&jbuf, "{ ptr, i32, i32, i32 }");
        self.fw.emit(&format!(
            "call void @flick_jbuf_init(ptr {jbuf}, ptr {stack}, i32 2048)"
        ));
        let ok = self.fw.fresh_reg("jee.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @{enc_fn}({} {}, ptr {jbuf})",
            coerced.ty.ir_name(),
            coerced.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &coerced);
        let l_ok = self.fw.fresh_label("jee.ok");
        let l_err = self.fw.fresh_label("jee.err");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_err);
        self.fw
            .emit(&format!("call void @flick_jbuf_dispose(ptr {jbuf})"));
        let _ = self.emit_schema_throw("JSON encode failed", whole);
        self.fw.start_block(&l_ok);
        let doc = self.fw.fresh_reg("jee.doc");
        self.fw.emit(&format!(
            "{doc} = call ptr @flick_jbuf_finish_json(ptr {jbuf})"
        ));
        LlvmVal::new(LlvmType::Ptr, doc)
    }
}
