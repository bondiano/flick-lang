//! Native POSIX `Http.ServerResponse` kernel lowering and HTTP option/trampoline
//! helpers for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef, cmp_utf16};

use super::CodegenError;
use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::schema_json_enc::ensure_json_encoder;
use super::schema_plan::NativeCodecKind;
use super::types::LlvmType;
use super::unboxed::{emit_extract_unboxed_field, emit_test_unboxed_tag};

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches Http.ServerResponse kernel constructors and accessors"
    )]
    pub(super) fn try_lower_http_resp_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if fmod != "flick:http/HttpServerResponse" {
            return Ok(None);
        }
        match fname {
            "flickSchemaJson" if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_http_decls();
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let plan = match self.resolve_codec_plan(raw_args[0]) {
                    Some(NativeCodecKind::Json(fb)) => {
                        self.plan_from_val_expr_ty(raw_args[1]).unwrap_or(fb)
                    }
                    _ => self.plan_from_val_expr_ty(raw_args[1]).ok_or_else(|| {
                        CodegenError::at(whole.span, "cannot resolve schema_json codec plan")
                    })?,
                };
                let enc_fn = ensure_json_encoder(self.catalog, self.mw, self.rt, &plan);
                let val = self.coerce(evaled[1].clone(), plan.llvm_type());
                let (status, ct) =
                    self.extract_response_opts(&evaled[2], raw_args[2].ty.as_ref(), 200);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                let stack = self.fw.fresh_reg("hsj.stk");
                let jbuf = self.fw.fresh_reg("hsj.buf");
                self.fw.emit_alloca(&stack, "[2048 x i16]");
                self.fw.emit_alloca(&jbuf, "{ ptr, i32, i32, i32 }");
                self.fw.emit(&format!(
                    "call void @flick_jbuf_init(ptr {jbuf}, ptr {stack}, i32 2048)"
                ));
                let ok = self.fw.fresh_reg("hsj.ok");
                self.fw.emit(&format!(
                    "{ok} = call i1 @{enc_fn}({} {}, ptr {jbuf})",
                    val.ty.ir_name(),
                    val.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                let l_ok = self.fw.fresh_label("hsj.ok");
                let l_err = self.fw.fresh_label("hsj.err");
                self.fw
                    .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
                self.fw.start_block(&l_err);
                self.fw
                    .emit(&format!("call void @flick_jbuf_dispose(ptr {jbuf})"));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &ct);
                let _ = self.emit_schema_throw("JSON encode failed", whole);
                self.fw.start_block(&l_ok);
                let resp = self.fw.fresh_reg("hsj.r");
                self.fw.emit(&format!(
                    "{resp} = call ptr @flick_http_response_from_jbuf(ptr {jbuf}, i32 {}, ptr {})",
                    status.repr, ct.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, resp)))
            }
            "flickText" if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_http_decls();
                let (status, ct) =
                    self.extract_response_opts(&evaled[1], raw_args[1].ty.as_ref(), 200);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let body = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let resp = self.fw.fresh_reg("htxt.r");
                self.fw.emit(&format!(
                    "{resp} = call ptr @flick_http_response_text(ptr {}, i32 {}, ptr {})",
                    body.repr, status.repr, ct.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, resp)))
            }
            "html" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_http_decls();
                let ct =
                    self.rt
                        .emit_utf16_literal(self.mw, &mut self.fw, "text/html; charset=utf-8");
                let body = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let resp = self.fw.fresh_reg("hhtm.r");
                self.fw.emit(&format!(
                    "{resp} = call ptr @flick_http_response_text(ptr {}, i32 200, ptr {})",
                    body.repr, ct.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, resp)))
            }
            "flickEmpty" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_http_decls();
                let (status, ct) =
                    self.extract_response_opts(&evaled[0], raw_args[0].ty.as_ref(), 204);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &ct);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let resp = self.fw.fresh_reg("hemp.r");
                self.fw.emit(&format!(
                    "{resp} = call ptr @flick_http_response_empty(i32 {})",
                    status.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, resp)))
            }
            "flickJson" if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_http_decls();
                let (status, ct) =
                    self.extract_response_opts(&evaled[1], raw_args[1].ty.as_ref(), 200);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let doc = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let resp = self.fw.fresh_reg("hjs.r");
                self.fw.emit(&format!(
                    "{resp} = call ptr @flick_http_response_json_doc(ptr {}, i32 {}, ptr {})",
                    doc.repr, status.repr, ct.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, resp)))
            }
            "flickStatus" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_http_decls();
                let resp = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("hst.i");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_http_response_status(ptr {})",
                    resp.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &resp);
                Ok(Some(LlvmVal::new(LlvmType::I32, out)))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn emit_http_handler_tramp(&mut self) -> String {
        let name = self.fresh_tramp_name("http_handler", "<http:handler>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &[LlvmType::Ptr], 0);
        let res = fw.fresh_reg("hh.res");
        fw.emit(&format!(
            "{res} = call ptr {}(ptr %cl, ptr %req)",
            entry.repr
        ));
        fw.emit_term(&format!("ret ptr {res}"));
        self.mw.push_function(&format!(
            "define internal ptr @{name}(ptr %cl, ptr %req) {{\n{}}}",
            fw.buf
        ));
        name
    }

    pub(super) fn extract_http_record_field(
        &mut self,
        rec: &LlvmVal,
        rec_ty_ref: Option<&TypeRef>,
        field_name: &str,
        fallback_idx: usize,
        fallback_ty: LlvmType,
    ) -> LlvmVal {
        let mut idx = fallback_idx;
        let mut ftypes: Vec<LlvmType> = Vec::new();
        if let Some(ty) = rec_ty_ref {
            let unfolded = self.unfold_ty(ty);
            if let IrType::Record { fields, .. } = &*unfolded {
                let mut sorted: Vec<(String, TypeRef)> =
                    fields.iter().map(|(l, t)| (l.clone(), t.clone())).collect();
                sorted.sort_by(|(a, _), (b, _)| cmp_utf16(a, b));
                for (i, (l, ft)) in sorted.iter().enumerate() {
                    if l == field_name {
                        idx = i;
                    }
                    ftypes.push(self.catalog.resolve_type(self.program, ft));
                }
            }
        }
        if let LlvmType::Agg(agg_id) = rec.ty {
            emit_extract_unboxed_field(self.catalog, &mut self.fw, rec, agg_id, 0, idx)
        } else {
            if ftypes.len() <= idx {
                ftypes.resize(idx + 1, LlvmType::Ptr);
                ftypes[idx] = fallback_ty;
            }
            self.rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, rec, &ftypes, idx)
        }
    }

    fn extract_response_opts(
        &mut self,
        opts: &LlvmVal,
        opts_ty_ref: Option<&TypeRef>,
        default_status: i32,
    ) -> (LlvmVal, LlvmVal) {
        let ct_opt =
            self.extract_http_record_field(opts, opts_ty_ref, "contentType", 0, LlvmType::Ptr);
        let st_opt = self.extract_http_record_field(opts, opts_ty_ref, "status", 3, LlvmType::Ptr);
        let status = self.extract_opt_i32(&st_opt, default_status);
        let ct = self.extract_opt_ptr_retained(&ct_opt);
        (status, ct)
    }

    pub(super) fn extract_opt_i32(&mut self, opt: &LlvmVal, default: i32) -> LlvmVal {
        let some_tag = self.registry.lookup("Prelude", "Some").map_or(1, |c| c.tag);
        match opt.ty {
            LlvmType::Agg(agg_id) => {
                let has = emit_test_unboxed_tag(self.catalog, &mut self.fw, opt, agg_id, some_tag);
                let val = emit_extract_unboxed_field(
                    self.catalog,
                    &mut self.fw,
                    opt,
                    agg_id,
                    some_tag,
                    0,
                );
                let sel = self.fw.fresh_reg("opti.s");
                self.fw.emit(&format!(
                    "{sel} = select i1 {}, i32 {}, i32 {default}",
                    has.repr, val.repr
                ));
                LlvmVal::new(LlvmType::I32, sel)
            }
            LlvmType::Ptr => {
                let tag = self.rt.emit_load_ctor_tag(&mut self.fw, opt);
                let is_s = self.fw.fresh_reg("opti.is");
                self.fw
                    .emit(&format!("{is_s} = icmp eq i32 {}, {some_tag}", tag.repr));
                let l_s = self.fw.fresh_label("opti.s");
                let l_n = self.fw.fresh_label("opti.n");
                let l_j = self.fw.fresh_label("opti.j");
                self.fw
                    .emit_term(&format!("br i1 {is_s}, label %{l_s}, label %{l_n}"));
                self.fw.start_block(&l_s);
                let v = self.rt.emit_load_aggregate_field(
                    &mut self.fw,
                    self.catalog,
                    opt,
                    &[LlvmType::I32],
                    0,
                );
                self.fw.emit_term(&format!("br label %{l_j}"));
                self.fw.start_block(&l_n);
                self.fw.emit_term(&format!("br label %{l_j}"));
                self.fw.start_block(&l_j);
                let out = self.fw.fresh_reg("opti.v");
                self.fw.emit(&format!(
                    "{out} = phi i32 [ {}, %{l_s} ], [ {default}, %{l_n} ]",
                    v.repr
                ));
                LlvmVal::new(LlvmType::I32, out)
            }
            _ => LlvmVal::new(LlvmType::I32, default.to_string()),
        }
    }

    fn extract_opt_ptr_retained(&mut self, opt: &LlvmVal) -> LlvmVal {
        let some_tag = self.registry.lookup("Prelude", "Some").map_or(1, |c| c.tag);
        let ptr_v = match opt.ty {
            LlvmType::Agg(agg_id) => {
                let has = emit_test_unboxed_tag(self.catalog, &mut self.fw, opt, agg_id, some_tag);
                let val = emit_extract_unboxed_field(
                    self.catalog,
                    &mut self.fw,
                    opt,
                    agg_id,
                    some_tag,
                    0,
                );
                let sel = self.fw.fresh_reg("optp.s");
                self.fw.emit(&format!(
                    "{sel} = select i1 {}, ptr {}, ptr null",
                    has.repr, val.repr
                ));
                LlvmVal::new(LlvmType::Ptr, sel)
            }
            LlvmType::Ptr => {
                let tag = self.rt.emit_load_ctor_tag(&mut self.fw, opt);
                let is_s = self.fw.fresh_reg("optp.is");
                self.fw
                    .emit(&format!("{is_s} = icmp eq i32 {}, {some_tag}", tag.repr));
                let l_s = self.fw.fresh_label("optp.s");
                let l_n = self.fw.fresh_label("optp.n");
                let l_j = self.fw.fresh_label("optp.j");
                self.fw
                    .emit_term(&format!("br i1 {is_s}, label %{l_s}, label %{l_n}"));
                self.fw.start_block(&l_s);
                let v = self.rt.emit_load_aggregate_field(
                    &mut self.fw,
                    self.catalog,
                    opt,
                    &[LlvmType::Ptr],
                    0,
                );
                self.fw.emit_term(&format!("br label %{l_j}"));
                self.fw.start_block(&l_n);
                self.fw.emit_term(&format!("br label %{l_j}"));
                self.fw.start_block(&l_j);
                let out = self.fw.fresh_reg("optp.v");
                self.fw.emit(&format!(
                    "{out} = phi ptr [ {}, %{l_s} ], [ null, %{l_n} ]",
                    v.repr
                ));
                LlvmVal::new(LlvmType::Ptr, out)
            }
            _ => LlvmVal::new(LlvmType::Ptr, "null"),
        };
        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &ptr_v);
        ptr_v
    }
}
