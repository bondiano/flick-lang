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
                let structural = self.resolve_codec_structural(args[0]);
                if matches!(structural, Some(NativeCodecKind::Fln(_)))
                    || self.codec_expr_is_fln(args[0], ret_ty)
                {
                    let res = self.emit_rt_fln_decode_call(&evaled[0], &evaled[1], None);
                    return Some(self.emit_throw_on_schema_err(&res, whole));
                }
                if let Some(NativeCodecKind::Json(plan)) = structural {
                    return Some(
                        self.emit_fast_json_decode_effect(&evaled[0], &plan, &evaled[1], whole),
                    );
                }
                Some(self.emit_rt_json_decode_effect(&evaled[0], &evaled[1], whole))
            }
            "codecEncode" if evaled.len() == 2 => {
                let structural = self.resolve_codec_structural(args[0]);
                if matches!(structural, Some(NativeCodecKind::Fln(_)))
                    || self.codec_expr_is_fln(args[0], ret_ty)
                {
                    let res = self.emit_rt_fln_encode_call(
                        &evaled[0],
                        &evaled[1],
                        args[1].ty.as_ref(),
                        None,
                    );
                    return Some(self.emit_throw_on_schema_err(&res, whole));
                }
                if let Some(NativeCodecKind::Json(plan)) = structural {
                    return Some(self.emit_fast_json_encode_effect(
                        &evaled[0],
                        &plan,
                        &evaled[1],
                        args[1].ty.as_ref(),
                        whole,
                    ));
                }
                Some(self.emit_rt_json_encode_effect(
                    &evaled[0],
                    &evaled[1],
                    args[1].ty.as_ref(),
                    whole,
                ))
            }
            _ => None,
        }
    }

    pub(super) fn emit_schema_throw(&mut self, msg: &str, whole: &SpecExpr) -> LlvmVal {
        let msg_s = self.rt.emit_utf16_literal(self.mw, &mut self.fw, msg);
        let err_obj = self.emit_schema_error_obj(msg_s, "");
        self.emit_throw_schema_err_obj(&err_obj, whole)
    }

    fn emit_throw_schema_err_obj(&mut self, err_obj: &LlvmVal, whole: &SpecExpr) -> LlvmVal {
        let (ebits, eptr) = pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, err_obj);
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
        let err_obj =
            self.rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, res, &[LlvmType::Ptr], 0);
        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &err_obj);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, res);
        let _ = self.emit_throw_schema_err_obj(&err_obj, whole);
        self.fw.start_block(&l_ok);
        let payload = if let LlvmType::Agg(agg_id) = res.ty {
            emit_extract_unboxed_field(self.catalog, &mut self.fw, res, agg_id, ok_tag, 0)
        } else {
            self.rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, res, &[LlvmType::Ptr], 0)
        };
        if self.catalog.is_managed(payload.ty) {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &payload);
        }
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, res);
        if let Some(wt) = whole.ty.as_ref() {
            let unb = self.emit_unbox_large_agg_if_needed(payload, wt);
            self.coerce(unb, out_ty)
        } else {
            self.coerce(payload, out_ty)
        }
    }

    fn emit_fast_json_decode_effect(
        &mut self,
        codec: &LlvmVal,
        plan: &NativeSchemaPlan,
        input: &LlvmVal,
        whole: &SpecExpr,
    ) -> LlvmVal {
        self.rt.require_schema_rt(self.mw);
        let dec_fn = ensure_json_decoder(self.catalog, self.mw, self.rt, plan);
        let doc = self.coerce(input.clone(), LlvmType::Ptr);
        let root = self.fw.fresh_reg("fjd.rt");
        self.fw.emit(&format!(
            "{root} = call i32 @flick_json_root(ptr {})",
            doc.repr
        ));
        let val_ty = plan.llvm_type();
        let val_slot = self.fw.fresh_reg("fjd.v");
        self.fw.emit_alloca(&val_slot, &val_ty.ir_name());
        let ok = self.fw.fresh_reg("fjd.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @{dec_fn}(ptr {}, i32 {root}, ptr {val_slot})",
            doc.repr
        ));
        let out_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        let res_slot = self.fw.fresh_reg("fjd.res");
        self.fw.emit_alloca(&res_slot, &out_ty.ir_name());
        let l_ok = self.fw.fresh_label("fjd.ok");
        let l_err = self.fw.fresh_label("fjd.err");
        let l_end = self.fw.fresh_label("fjd.end");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_err);
        let fb = self.emit_rt_json_decode_effect(codec, &doc, whole);
        let fb_c = self.coerce(fb, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            fb_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_ok);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &doc);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, codec);
        let loaded = self.fw.fresh_reg("fjd.lv");
        self.fw.emit(&format!(
            "{loaded} = load {}, ptr {val_slot}",
            val_ty.ir_name()
        ));
        let ok_c = self.coerce(LlvmVal::new(val_ty, loaded), out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            ok_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let final_v = self.fw.fresh_reg("fjd.out");
        self.fw.emit(&format!(
            "{final_v} = load {}, ptr {res_slot}",
            out_ty.ir_name()
        ));
        LlvmVal::new(out_ty, final_v)
    }

    fn emit_fast_json_encode_effect(
        &mut self,
        codec: &LlvmVal,
        plan: &NativeSchemaPlan,
        val: &LlvmVal,
        val_ty: Option<&flick_ir::TypeRef>,
        whole: &SpecExpr,
    ) -> LlvmVal {
        self.rt.require_schema_rt(self.mw);
        let enc_fn = ensure_json_encoder(self.catalog, self.mw, self.rt, plan);
        let coerced = self.coerce(val.clone(), plan.llvm_type());
        let stack = self.fw.fresh_reg("fje.stk");
        let jbuf = self.fw.fresh_reg("fje.buf");
        self.fw.emit_alloca(&stack, "[2048 x i16]");
        self.fw.emit_alloca(&jbuf, "{ ptr, i32, i32, i32 }");
        self.fw.emit(&format!(
            "call void @flick_jbuf_init(ptr {jbuf}, ptr {stack}, i32 2048)"
        ));
        let ok = self.fw.fresh_reg("fje.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @{enc_fn}({} {}, ptr {jbuf})",
            coerced.ty.ir_name(),
            coerced.repr
        ));
        let res_slot = self.fw.fresh_reg("fje.res");
        self.fw.emit_alloca(&res_slot, "ptr");
        let l_ok = self.fw.fresh_label("fje.ok");
        let l_err = self.fw.fresh_label("fje.err");
        let l_end = self.fw.fresh_label("fje.end");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_err);
        self.fw
            .emit(&format!("call void @flick_jbuf_dispose(ptr {jbuf})"));
        let fb = self.emit_rt_json_encode_effect(codec, &coerced, val_ty, whole);
        self.fw
            .emit(&format!("store ptr {}, ptr {res_slot}", fb.repr));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_ok);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &coerced);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, codec);
        let doc = self.fw.fresh_reg("fje.doc");
        self.fw.emit(&format!(
            "{doc} = call ptr @flick_jbuf_finish_json(ptr {jbuf})"
        ));
        self.fw.emit(&format!("store ptr {doc}, ptr {res_slot}"));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let final_doc = self.fw.fresh_reg("fje.out");
        self.fw
            .emit(&format!("{final_doc} = load ptr, ptr {res_slot}"));
        LlvmVal::new(LlvmType::Ptr, final_doc)
    }

    fn emit_rt_json_decode_effect(
        &mut self,
        codec: &LlvmVal,
        input: &LlvmVal,
        whole: &SpecExpr,
    ) -> LlvmVal {
        self.rt.require_schema_rt(self.mw);
        let cp = self.coerce(codec.clone(), LlvmType::Ptr);
        let doc = self.coerce(input.clone(), LlvmType::Ptr);
        let root = self.fw.fresh_reg("jde.root");
        self.fw.emit(&format!(
            "{root} = call i32 @flick_json_root(ptr {})",
            doc.repr
        ));
        let os = self.fw.fresh_reg("jde.o");
        let ps = self.fw.fresh_reg("jde.p");
        let ms = self.fw.fresh_reg("jde.m");
        self.fw.emit_alloca(&os, "ptr");
        self.fw.emit_alloca(&ps, "ptr");
        self.fw.emit_alloca(&ms, "ptr");
        self.fw.emit(&format!("store ptr null, ptr {os}"));
        self.fw.emit(&format!("store ptr null, ptr {ps}"));
        self.fw.emit(&format!("store ptr null, ptr {ms}"));
        let ok = self.fw.fresh_reg("jde.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @flick_codec_rt_decode_json(ptr {}, ptr {}, i32 {root}, ptr {os}, ptr {ps}, ptr {ms})",
            cp.repr, doc.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cp);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &doc);
        let l_ok = self.fw.fresh_label("jde.ok");
        let l_err = self.fw.fresh_label("jde.err");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_err);
        let pm = self.fw.fresh_reg("jde.pm");
        let pp = self.fw.fresh_reg("jde.pp");
        self.fw.emit(&format!("{pm} = load ptr, ptr {ms}"));
        self.fw.emit(&format!("{pp} = load ptr, ptr {ps}"));
        let err_obj = self.emit_schema_error_obj_vals(
            LlvmVal::new(LlvmType::Ptr, pm),
            LlvmVal::new(LlvmType::Ptr, pp),
        );
        let _ = self.emit_throw_schema_err_obj(&err_obj, whole);
        self.fw.start_block(&l_ok);
        let raw = self.fw.fresh_reg("jde.lv");
        self.fw.emit(&format!("{raw} = load ptr, ptr {os}"));
        let out_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        if let Some(wt) = whole.ty.as_ref() {
            let unb = self.emit_unbox_large_agg_if_needed(LlvmVal::new(LlvmType::Ptr, raw), wt);
            self.coerce(unb, out_ty)
        } else {
            self.coerce(LlvmVal::new(LlvmType::Ptr, raw), out_ty)
        }
    }

    fn emit_rt_json_encode_effect(
        &mut self,
        codec: &LlvmVal,
        val: &LlvmVal,
        val_ty: Option<&flick_ir::TypeRef>,
        whole: &SpecExpr,
    ) -> LlvmVal {
        self.rt.require_schema_rt(self.mw);
        let cp = self.coerce(codec.clone(), LlvmType::Ptr);
        let boxed = self.emit_box_large_agg_if_needed(val.clone(), val_ty);
        let stack = self.fw.fresh_reg("jee.stk");
        let jbuf = self.fw.fresh_reg("jee.buf");
        let ps = self.fw.fresh_reg("jee.p");
        let ms = self.fw.fresh_reg("jee.m");
        self.fw.emit_alloca(&stack, "[2048 x i16]");
        self.fw.emit_alloca(&jbuf, "{ ptr, i32, i32, i32 }");
        self.fw.emit_alloca(&ps, "ptr");
        self.fw.emit_alloca(&ms, "ptr");
        self.fw.emit(&format!("store ptr null, ptr {ps}"));
        self.fw.emit(&format!("store ptr null, ptr {ms}"));
        self.fw.emit(&format!(
            "call void @flick_jbuf_init(ptr {jbuf}, ptr {stack}, i32 2048)"
        ));
        let ok = self.fw.fresh_reg("jee.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @flick_codec_rt_encode_json(ptr {}, ptr {}, ptr {jbuf}, ptr {ps}, ptr {ms})",
            cp.repr, boxed.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cp);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &boxed);
        let l_ok = self.fw.fresh_label("jee.ok");
        let l_err = self.fw.fresh_label("jee.err");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_err);
        self.fw
            .emit(&format!("call void @flick_jbuf_dispose(ptr {jbuf})"));
        let pm = self.fw.fresh_reg("jee.pm");
        let pp = self.fw.fresh_reg("jee.pp");
        self.fw.emit(&format!("{pm} = load ptr, ptr {ms}"));
        self.fw.emit(&format!("{pp} = load ptr, ptr {ps}"));
        let err_obj = self.emit_schema_error_obj_vals(
            LlvmVal::new(LlvmType::Ptr, pm),
            LlvmVal::new(LlvmType::Ptr, pp),
        );
        let _ = self.emit_throw_schema_err_obj(&err_obj, whole);
        self.fw.start_block(&l_ok);
        let doc = self.fw.fresh_reg("jee.doc");
        self.fw.emit(&format!(
            "{doc} = call ptr @flick_jbuf_finish_json(ptr {jbuf})"
        ));
        LlvmVal::new(LlvmType::Ptr, doc)
    }
}
