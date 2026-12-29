//! Direct `Fln.Codec.encode` / `Fln.Codec.decode` fast-path interceptors
//! plus `Codec.fln` fallback hooks for `flick/native`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SymbolId};
use flick_ir::TypeRef;

use super::CodegenError;
use super::expr::{FnLower, format_call_args};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::schema_fln_dec::ensure_fln_fast_dec;
use super::schema_fln_enc::ensure_fln_text_enc;
use super::schema_plan::NativeSchemaPlan;
use super::tail_trampoline::FnSig;
use super::types::LlvmType;

impl FnLower<'_> {
    /// Intercepts direct `Fln.Codec.encode` and `Fln.Codec.decode` calls when
    /// the `Schema` argument resolves statically, streaming canonical FLN with
    /// zero intermediate `Fln.Value` AST allocations and falling back cleanly
    /// to Flick's full spanned parser on any decode error or edge case.
    pub(super) fn try_lower_fln_direct_call(
        &mut self,
        target: &SymbolId,
        args: &[&SpecExpr],
        whole: &SpecExpr,
        sig: &FnSig,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if args.len() != 2 {
            return Ok(None);
        }
        let Some(def) = self.specialized.definitions.get(target) else {
            return Ok(None);
        };
        if def.source.0 != "Fln.Codec" || self.current_item.as_deref() == Some(target.as_str()) {
            return Ok(None);
        }
        match def.source.1.as_str() {
            "encode" => {
                let Some(plan) = self
                    .plan_from_val_expr_ty(args[1])
                    .or_else(|| self.resolve_schema_plan(args[0]))
                else {
                    return Ok(None);
                };
                let val = self.lower_expr_live(args[1], live_after)?;
                Ok(Some(self.emit_fln_encode_text_call(
                    &plan,
                    &val,
                    whole.ty.as_ref(),
                )))
            }
            "decode" => {
                let Some(plan) = self
                    .plan_from_result_ok_ty(whole.ty.as_ref())
                    .or_else(|| self.resolve_schema_plan(args[0]))
                else {
                    return Ok(None);
                };
                let evaled = self.eval_args(args, &sig.params, live_after)?;
                Ok(Some(self.emit_fln_decode_fast_call(
                    &plan,
                    &evaled,
                    sig,
                    whole.ty.as_ref(),
                )))
            }
            _ => Ok(None),
        }
    }

    fn emit_fln_encode_text_call(
        &mut self,
        plan: &NativeSchemaPlan,
        val: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_json(self.mw);
        let enc_fn = ensure_fln_text_enc(self.catalog, self.mw, self.rt, plan);
        let coerced = self.coerce(val.clone(), plan.llvm_type());
        let stack = self.fw.fresh_reg("fe.stk");
        let jbuf = self.fw.fresh_reg("fe.buf");
        self.fw.emit_alloca(&stack, "[2048 x i16]");
        self.fw.emit_alloca(&jbuf, "{ ptr, i32, i32, i32 }");
        self.fw.emit(&format!(
            "call void @flick_jbuf_init(ptr {jbuf}, ptr {stack}, i32 2048)"
        ));
        let ok = self.fw.fresh_reg("fe.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @{enc_fn}({} {}, ptr {jbuf})",
            coerced.ty.ir_name(),
            coerced.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &coerced);
        let out_ty = ret_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let res_slot = self.fw.fresh_reg("fe.res");
        self.fw.emit_alloca(&res_slot, &out_ty.ir_name());
        let l_ok = self.fw.fresh_label("fe.ok");
        let l_err = self.fw.fresh_label("fe.err");
        let l_end = self.fw.fresh_label("fe.end");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_ok);
        let text = self.fw.fresh_reg("fe.txt");
        self.fw.emit(&format!(
            "{text} = call ptr @flick_jbuf_finish_utf16(ptr {jbuf})"
        ));
        let ok_v = self.emit_schema_result(true, LlvmVal::new(LlvmType::Ptr, text), ret_ty);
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
        let msg = self.rt.emit_utf16_literal(
            self.mw,
            &mut self.fw,
            "non-finite float has no FLN representation",
        );
        let err_v = self.emit_schema_error_result(msg, "(root)", ret_ty);
        let err_c = self.coerce(err_v, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            err_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let fv = self.fw.fresh_reg("fe.v");
        self.fw
            .emit(&format!("{fv} = load {}, ptr {res_slot}", out_ty.ir_name()));
        LlvmVal::new(out_ty, fv)
    }

    fn emit_fln_decode_fast_call(
        &mut self,
        plan: &NativeSchemaPlan,
        evaled: &[LlvmVal],
        sig: &FnSig,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_json(self.mw);
        let dec_fn = ensure_fln_fast_dec(self.catalog, self.mw, self.rt, plan);
        let text = self.coerce(evaled[1].clone(), LlvmType::Ptr);
        let doc = self.fw.fresh_reg("fd.doc");
        self.fw.emit(&format!(
            "{doc} = call ptr @flick_fln_parse(ptr {})",
            text.repr
        ));
        let parsed = self.fw.fresh_reg("fd.p");
        self.fw.emit(&format!("{parsed} = icmp ne ptr {doc}, null"));
        let out_ty = sig.ret;
        let res_slot = self.fw.fresh_reg("fd.res");
        self.fw.emit_alloca(&res_slot, &out_ty.ir_name());
        let l_dec = self.fw.fresh_label("fd.dec");
        let l_ok = self.fw.fresh_label("fd.ok");
        let l_slow = self.fw.fresh_label("fd.slow");
        let l_end = self.fw.fresh_label("fd.end");
        self.fw
            .emit_term(&format!("br i1 {parsed}, label %{l_dec}, label %{l_slow}"));
        self.fw.start_block(&l_dec);
        let root = self.fw.fresh_reg("fd.root");
        self.fw
            .emit(&format!("{root} = call i32 @flick_fln_root(ptr {doc})"));
        let val_ty = plan.llvm_type();
        let vslot = self.fw.fresh_reg("fd.vs");
        self.fw.emit_alloca(&vslot, &val_ty.ir_name());
        let dok = self.fw.fresh_reg("fd.dok");
        self.fw.emit(&format!(
            "{dok} = call i1 @{dec_fn}(ptr {doc}, i32 {root}, ptr {vslot})"
        ));
        emit_release_val(
            self.catalog,
            self.mw,
            self.rt,
            &mut self.fw,
            &LlvmVal::new(LlvmType::Ptr, doc),
        );
        self.fw
            .emit_term(&format!("br i1 {dok}, label %{l_ok}, label %{l_slow}"));
        self.fw.start_block(&l_ok);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &text);
        let lv = self.fw.fresh_reg("fd.lv");
        self.fw
            .emit(&format!("{lv} = load {}, ptr {vslot}", val_ty.ir_name()));
        let ok_v = self.emit_schema_result(true, LlvmVal::new(val_ty, lv), ret_ty);
        let ok_c = self.coerce(ok_v, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            ok_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_slow);
        let fb_args = format_call_args(&[evaled[0].clone(), text]);
        let fb = self.fw.fresh_reg("fd.fb");
        self.fw.emit(&format!(
            "{fb} = call {} @{}({fb_args})",
            out_ty.ir_name(),
            sig.llvm_name
        ));
        self.fw
            .emit(&format!("store {} {fb}, ptr {res_slot}", out_ty.ir_name()));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let fv = self.fw.fresh_reg("fd.v");
        self.fw
            .emit(&format!("{fv} = load {}, ptr {res_slot}", out_ty.ir_name()));
        LlvmVal::new(out_ty, fv)
    }

    pub(super) fn emit_fln_val_encode_call(
        &mut self,
        _plan: &NativeSchemaPlan,
        val: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
        let msg = self
            .rt
            .emit_utf16_literal(self.mw, &mut self.fw, "FLN value encode fallback");
        self.emit_schema_error_result(msg, "(root)", ret_ty)
    }

    pub(super) fn emit_fln_val_decode_call(
        &mut self,
        _plan: &NativeSchemaPlan,
        input: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, input);
        let msg = self
            .rt
            .emit_utf16_literal(self.mw, &mut self.fw, "FLN decode failed");
        self.emit_schema_error_result(msg, "(root)", ret_ty)
    }
}
