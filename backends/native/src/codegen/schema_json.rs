//! `Schema` / `Codec` / `Json` foreign call dispatch for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::schema_json_dec::ensure_json_decoder;
use super::schema_json_enc::ensure_json_encoder;
use super::schema_plan::{NativeCodecKind, NativeSchemaPlan};
use super::types::LlvmType;

impl FnLower<'_> {
    /// Lowers `Json.parse`, `Json.stringify`, `identity`, `markInert`,
    /// `Codec.encode_result`, `Codec.decode_result`, `Codec.encode`, and `Codec.decode`.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches JSON parse/stringify and static/dynamic Codec encode/decode"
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
                if target == LlvmType::Ptr {
                    return Some(
                        self.emit_box_large_agg_if_needed(evaled[0].clone(), args[0].ty.as_ref()),
                    );
                }
                if evaled[0].ty == LlvmType::Ptr
                    && let Some(rt) = ret_ty
                {
                    return Some(self.emit_unbox_large_agg_if_needed(evaled[0].clone(), rt));
                }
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
                let l_ok = self.fw.fresh_label("jp.bb.ok");
                let l_err = self.fw.fresh_label("jp.bb.err");
                let l_end = self.fw.fresh_label("jp.bb.done");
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
            "codecEncodeResult" | "codecDecodeResult" if evaled.len() == 2 => {
                let is_enc = fname == "codecEncodeResult";
                let structural = self.resolve_codec_structural(args[0]);
                if matches!(structural, Some(NativeCodecKind::Fln(_)))
                    || self.codec_expr_is_fln(args[0], ret_ty)
                {
                    return Some(if is_enc {
                        self.emit_rt_fln_encode_call(
                            &evaled[0],
                            &evaled[1],
                            args[1].ty.as_ref(),
                            ret_ty,
                        )
                    } else {
                        self.emit_rt_fln_decode_call(&evaled[0], &evaled[1], ret_ty)
                    });
                }
                if let Some(NativeCodecKind::Json(plan)) = structural {
                    return Some(if is_enc {
                        self.emit_json_encode_fast_or_rt(
                            &evaled[0],
                            &plan,
                            &evaled[1],
                            args[1].ty.as_ref(),
                            ret_ty,
                        )
                    } else {
                        self.emit_json_decode_fast_or_rt(&evaled[0], &plan, &evaled[1], ret_ty)
                    });
                }
                Some(if is_enc {
                    self.emit_rt_json_encode_call(
                        &evaled[0],
                        &evaled[1],
                        args[1].ty.as_ref(),
                        ret_ty,
                    )
                } else {
                    self.emit_rt_json_decode_call(&evaled[0], &evaled[1], ret_ty)
                })
            }
            _ => None,
        }
    }

    pub(super) fn codec_expr_is_fln(
        &self,
        codec_expr: &SpecExpr,
        ret_ty: Option<&TypeRef>,
    ) -> bool {
        if let Some(ct) = codec_expr.ty.as_ref()
            && let IrType::Named { args, .. } = &*self.unfold_ty(ct)
            && args.iter().any(|a| {
                matches!(
                    &*self.unfold_ty(a),
                    IrType::Named { module, name, .. } if module == "Fln" && name == "Value"
                )
            })
        {
            return true;
        }
        if let Some(rt) = ret_ty
            && let IrType::Named { args, .. } = &*self.unfold_ty(rt)
            && args.len() == 2
            && matches!(
                &*self.unfold_ty(&args[1]),
                IrType::Named { module, name, .. } if module == "Fln" && name == "Value"
            )
        {
            return true;
        }
        false
    }

    fn emit_json_encode_fast_or_rt(
        &mut self,
        codec_val: &LlvmVal,
        plan: &NativeSchemaPlan,
        val: &LlvmVal,
        val_ty: Option<&TypeRef>,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_schema_rt(self.mw);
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
        let out_ty = ret_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let res_slot = self.fw.fresh_reg("je.res");
        self.fw.emit_alloca(&res_slot, &out_ty.ir_name());
        let l_ok = self.fw.fresh_label("je.bb.ok");
        let l_err = self.fw.fresh_label("je.bb.err");
        let l_end = self.fw.fresh_label("je.bb.done");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_ok);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &coerced);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, codec_val);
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
        let fb = self.emit_rt_json_encode_call(codec_val, &coerced, val_ty, ret_ty);
        let fb_c = self.coerce(fb, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            fb_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let fv = self.fw.fresh_reg("je.v");
        self.fw
            .emit(&format!("{fv} = load {}, ptr {res_slot}", out_ty.ir_name()));
        LlvmVal::new(out_ty, fv)
    }

    fn emit_json_decode_fast_or_rt(
        &mut self,
        codec_val: &LlvmVal,
        plan: &NativeSchemaPlan,
        input: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_schema_rt(self.mw);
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
        let out_ty = ret_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let res_slot = self.fw.fresh_reg("jd.res");
        self.fw.emit_alloca(&res_slot, &out_ty.ir_name());
        let l_ok = self.fw.fresh_label("jd.bb.ok");
        let l_err = self.fw.fresh_label("jd.bb.err");
        let l_end = self.fw.fresh_label("jd.bb.done");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_ok);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &doc);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, codec_val);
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
        let fb = self.emit_rt_json_decode_call(codec_val, &doc, ret_ty);
        let fb_c = self.coerce(fb, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            fb_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let fv = self.fw.fresh_reg("jd.v");
        self.fw
            .emit(&format!("{fv} = load {}, ptr {res_slot}", out_ty.ir_name()));
        LlvmVal::new(out_ty, fv)
    }

    pub(super) fn emit_rt_json_encode_call(
        &mut self,
        codec: &LlvmVal,
        val: &LlvmVal,
        val_ty: Option<&TypeRef>,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_schema_rt(self.mw);
        let cp = self.coerce(codec.clone(), LlvmType::Ptr);
        let boxed = self.emit_box_large_agg_if_needed(val.clone(), val_ty);
        let stack = self.fw.fresh_reg("rje.stk");
        let jbuf = self.fw.fresh_reg("rje.buf");
        let ps = self.fw.fresh_reg("rje.p");
        let ms = self.fw.fresh_reg("rje.m");
        self.fw.emit_alloca(&stack, "[2048 x i16]");
        self.fw.emit_alloca(&jbuf, "{ ptr, i32, i32, i32 }");
        self.fw.emit_alloca(&ps, "ptr");
        self.fw.emit_alloca(&ms, "ptr");
        self.fw.emit(&format!("store ptr null, ptr {ps}"));
        self.fw.emit(&format!("store ptr null, ptr {ms}"));
        self.fw.emit(&format!(
            "call void @flick_jbuf_init(ptr {jbuf}, ptr {stack}, i32 2048)"
        ));
        let ok = self.fw.fresh_reg("rje.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @flick_codec_rt_encode_json(ptr {}, ptr {}, ptr {jbuf}, ptr {ps}, ptr {ms})",
            cp.repr, boxed.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cp);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &boxed);
        let out_ty = ret_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let slot = self.fw.fresh_reg("rje.res");
        self.fw.emit_alloca(&slot, &out_ty.ir_name());
        let l_ok = self.fw.fresh_label("rje.ok");
        let l_err = self.fw.fresh_label("rje.err");
        let l_end = self.fw.fresh_label("rje.end");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_ok);
        let doc = self.fw.fresh_reg("rje.doc");
        self.fw.emit(&format!(
            "{doc} = call ptr @flick_jbuf_finish_json(ptr {jbuf})"
        ));
        let ok_v = self.emit_schema_result(true, LlvmVal::new(LlvmType::Ptr, doc), ret_ty);
        let ok_c = self.coerce(ok_v, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {slot}",
            out_ty.ir_name(),
            ok_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_err);
        self.fw
            .emit(&format!("call void @flick_jbuf_dispose(ptr {jbuf})"));
        let pm = self.fw.fresh_reg("rje.pm");
        let pp = self.fw.fresh_reg("rje.pp");
        self.fw.emit(&format!("{pm} = load ptr, ptr {ms}"));
        self.fw.emit(&format!("{pp} = load ptr, ptr {ps}"));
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
        let fv = self.fw.fresh_reg("rje.v");
        self.fw
            .emit(&format!("{fv} = load {}, ptr {slot}", out_ty.ir_name()));
        LlvmVal::new(out_ty, fv)
    }

    pub(super) fn emit_rt_json_decode_call(
        &mut self,
        codec: &LlvmVal,
        input: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_schema_rt(self.mw);
        let cp = self.coerce(codec.clone(), LlvmType::Ptr);
        let doc = self.coerce(input.clone(), LlvmType::Ptr);
        let root = self.fw.fresh_reg("rjd.rt");
        self.fw.emit(&format!(
            "{root} = call i32 @flick_json_root(ptr {})",
            doc.repr
        ));
        let os = self.fw.fresh_reg("rjd.o");
        let ps = self.fw.fresh_reg("rjd.p");
        let ms = self.fw.fresh_reg("rjd.m");
        self.fw.emit_alloca(&os, "ptr");
        self.fw.emit_alloca(&ps, "ptr");
        self.fw.emit_alloca(&ms, "ptr");
        self.fw.emit(&format!("store ptr null, ptr {os}"));
        self.fw.emit(&format!("store ptr null, ptr {ps}"));
        self.fw.emit(&format!("store ptr null, ptr {ms}"));
        let ok = self.fw.fresh_reg("rjd.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @flick_codec_rt_decode_json(ptr {}, ptr {}, i32 {root}, ptr {os}, ptr {ps}, ptr {ms})",
            cp.repr, doc.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cp);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &doc);
        let ok_ty = ret_ty.and_then(|t| match &*self.unfold_ty(t) {
            IrType::Named { args, .. } if args.len() == 2 => Some(args[1].clone()),
            _ => None,
        });
        self.emit_rt_codec_result(&ok, &os, &ps, &ms, ok_ty.as_ref(), ret_ty)
    }
}
