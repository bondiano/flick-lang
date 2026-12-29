//! Lowering of runtime `Codec.*`, `Codec.Derive.*`, `Schema.validate`,
//! `Codec.json_schema`, and `"flick:Schema"` foreign calls.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::TAG_ADT;
use super::types::LlvmType;

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches runtime Codec, Codec.Derive, validate, and json_schema calls"
    )]
    pub(super) fn try_lower_codec_ctor_foreign(
        &mut self,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Option<LlvmVal> {
        match fname {
            "schemaValidate" if evaled.len() == 2 => {
                Some(self.emit_schema_validate_call(&evaled[0], &evaled[1], whole.ty.as_ref()))
            }
            "schemaJsonCodec" if evaled.len() == 1 => {
                self.rt.require_schema_rt(self.mw);
                let s = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("cjson");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_of_schema_json(ptr {}, ptr null)",
                    s.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "schemaFlnCodec" if evaled.len() == 1 => {
                self.rt.require_schema_rt(self.mw);
                let s = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("cfln");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_of_schema_fln(ptr {})",
                    s.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "codecBool" if evaled.is_empty() => {
                self.rt.require_schema_rt(self.mw);
                let out = self.fw.fresh_reg("cbool");
                self.fw
                    .emit(&format!("{out} = call ptr @flick_codec_bool()"));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "codecString"
            | "codecInt"
            | "codecNumberFinite"
            | "codecNumberLossless"
            | "codecBigint"
                if evaled.is_empty() =>
            {
                self.rt.require_schema_rt(self.mw);
                let sk = match fname {
                    "codecString" => 12u32,
                    "codecInt" => 2,
                    "codecBigint" => 13,
                    _ => 10,
                };
                let out = self.fw.fresh_reg("cprim");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_prim_json(i32 {sk})"
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "codecList" if evaled.len() == 1 => {
                self.rt.require_schema_rt(self.mw);
                let el = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("clst");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_list(ptr {})",
                    el.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "codecTaggedOption" if evaled.len() == 1 => {
                self.rt.require_schema_rt(self.mw);
                let el = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("ctopt");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_tagged_option(ptr {})",
                    el.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "codecOptionNull" | "codecOptionNullish" if evaled.len() == 1 => {
                self.rt.require_schema_rt(self.mw);
                let el = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let flag = i32::from(fname == "codecOptionNullish");
                let out = self.fw.fresh_reg("conul");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_option_null(ptr {}, i32 {flag})",
                    el.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "codecIgnoreExtra" if evaled.len() == 1 => {
                self.rt.require_schema_rt(self.mw);
                let el = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("cign");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_ignore_extra(ptr {})",
                    el.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "codecTransformPure" | "codecTransformEffect" | "codecTransformResult"
                if evaled.len() == 3 =>
            {
                self.rt.require_schema_rt(self.mw);
                let dec = self.box_schema_unary_cl(&evaled[0], raw_args[0].ty.as_ref());
                let enc = self.box_schema_unary_cl(&evaled[1], raw_args[1].ty.as_ref());
                let base = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let is_res = i32::from(fname == "codecTransformResult");
                let out = self.fw.fresh_reg("ctrf");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_transform(ptr {}, ptr {}, ptr {}, i32 {is_res})",
                    dec.repr, enc.repr, base.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "codecTransformAs" if evaled.len() == 4 => {
                self.rt.require_schema_rt(self.mw);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let dec = self.box_schema_unary_cl(&evaled[1], raw_args[1].ty.as_ref());
                let enc = self.box_schema_unary_cl(&evaled[2], raw_args[2].ty.as_ref());
                let base = self.coerce(evaled[3].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("ctrfa");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_transform(ptr {}, ptr {}, ptr {}, i32 0)",
                    dec.repr, enc.repr, base.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "codecCheckWhole" if evaled.len() == 3 => {
                self.rt.require_schema_rt(self.mw);
                let pred = self.box_schema_unary_cl(&evaled[0], raw_args[0].ty.as_ref());
                let msg = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let base = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("cchk");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_check(ptr {}, ptr {}, ptr {})",
                    pred.repr, msg.repr, base.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "codecJsonSchema" if evaled.len() == 2 => {
                Some(self.emit_codec_json_schema_call(&evaled[0], &evaled[1], whole.ty.as_ref()))
            }
            "dslField" | "dslOptionalField" | "dslFieldEffect" if evaled.len() == 2 => {
                self.rt.require_schema_rt(self.mw);
                let wire = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let codec = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let opt = i32::from(fname == "dslOptionalField");
                let out = self.fw.fresh_reg("dfld");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_dsl_field(ptr {}, ptr {}, i32 {opt})",
                    wire.repr, codec.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "dslOnMissing" | "dslOnMissingEffect" if evaled.len() == 2 => {
                self.rt.require_schema_rt(self.mw);
                let thunk = self.box_schema_unary_cl(&evaled[0], raw_args[0].ty.as_ref());
                let fd = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("dom");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_dsl_on_missing(ptr {}, ptr {})",
                    thunk.repr, fd.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "codecFieldsEmpty" if evaled.is_empty() => {
                self.rt.require_schema_rt(self.mw);
                let out = self.fw.fresh_reg("cfe");
                self.fw
                    .emit(&format!("{out} = call ptr @flick_codec_fields_empty()"));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "codecField" if evaled.len() == 3 => {
                self.rt.require_schema_rt(self.mw);
                let lbl = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let fd = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let rest = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("cfp");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_fields_push(ptr {}, ptr {}, ptr {})",
                    lbl.repr, fd.repr, rest.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "codecRecord" if evaled.len() == 3 => {
                self.rt.require_schema_rt(self.mw);
                let nm = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let sch = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let fs = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("crec");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_codec_record(ptr {}, ptr {}, ptr {})",
                    nm.repr, sch.repr, fs.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            _ => None,
        }
    }

    pub(super) fn try_lower_flick_schema_mod(
        &mut self,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
    ) -> Option<LlvmVal> {
        self.rt.require_schema_rt(self.mw);
        match fname {
            "Json" if evaled.is_empty() => {
                let out = self.fw.fresh_reg("cjsonr");
                self.fw
                    .emit(&format!("{out} = call ptr @flick_codec_json_raw()"));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "flickToType" if evaled.len() == 1 => {
                let c = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("sfromc");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_from_codec(ptr {})",
                    c.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "flickChunk" if evaled.len() == 1 => {
                let elem_s = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let elem_ref = raw_args[0]
                    .ty
                    .as_ref()
                    .and_then(|t| self.unwrap_schema_type(t));
                let (from_sym, to_sym) = self.emit_chunk_pack_fns(elem_ref.as_ref());
                let out = self.fw.fresh_reg("schk");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_chunk(ptr {}, ptr @{from_sym}, ptr @{to_sym})",
                    elem_s.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "flickDuration" | "flickBigDecimal" if evaled.is_empty() => {
                let out = self.fw.fresh_reg("sprim");
                self.fw
                    .emit(&format!("{out} = call ptr @flick_schema_prim(i32 15)"));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            _ => None,
        }
    }

    fn emit_schema_validate_call(
        &mut self,
        schema: &LlvmVal,
        raw_val: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_schema_rt(self.mw);
        let s = self.coerce(schema.clone(), LlvmType::Ptr);
        let v = self.coerce(raw_val.clone(), LlvmType::Ptr);
        let ps = self.fw.fresh_reg("sv.p");
        let ms = self.fw.fresh_reg("sv.m");
        self.fw.emit_alloca(&ps, "ptr");
        self.fw.emit_alloca(&ms, "ptr");
        self.fw.emit(&format!("store ptr null, ptr {ps}"));
        self.fw.emit(&format!("store ptr null, ptr {ms}"));
        let ok = self.fw.fresh_reg("sv.ok");
        self.fw.emit(&format!(
            "{ok} = call i1 @flick_schema_validate(ptr {}, ptr {}, ptr {ps}, ptr {ms})",
            s.repr, v.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
        let out_ty = ret_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let ok_ty = ret_ty.and_then(|t| match &*self.unfold_ty(t) {
            IrType::Named { args, .. } if args.len() == 2 => Some(args[1].clone()),
            _ => None,
        });
        let slot = self.fw.fresh_reg("sv.res");
        self.fw.emit_alloca(&slot, &out_ty.ir_name());
        let l_ok = self.fw.fresh_label("sv.ok");
        let l_err = self.fw.fresh_label("sv.err");
        let l_end = self.fw.fresh_label("sv.end");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_ok);
        let unb = if let Some(okt) = &ok_ty {
            self.emit_unbox_large_agg_if_needed(v.clone(), okt)
        } else {
            v.clone()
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
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
        let pm = self.fw.fresh_reg("sv.pm");
        let pp = self.fw.fresh_reg("sv.pp");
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
        let fv = self.fw.fresh_reg("sv.v");
        self.fw
            .emit(&format!("{fv} = load {}, ptr {slot}", out_ty.ir_name()));
        LlvmVal::new(out_ty, fv)
    }

    fn emit_codec_json_schema_call(
        &mut self,
        name: &LlvmVal,
        codec: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_schema_rt(self.mw);
        let nm = self.coerce(name.clone(), LlvmType::Ptr);
        let c = self.coerce(codec.clone(), LlvmType::Ptr);
        let is_err_s = self.fw.fresh_reg("js.ie");
        self.fw.emit_alloca(&is_err_s, "i32");
        self.fw.emit(&format!("store i32 0, ptr {is_err_s}"));
        let txt = self.fw.fresh_reg("js.t");
        self.fw.emit(&format!(
            "{txt} = call ptr @flick_codec_json_schema_export(ptr {}, ptr {}, ptr {is_err_s})",
            nm.repr, c.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &nm);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &c);
        let ie = self.fw.fresh_reg("js.iev");
        let is_ok = self.fw.fresh_reg("js.ok");
        self.fw.emit(&format!("{ie} = load i32, ptr {is_err_s}"));
        self.fw.emit(&format!("{is_ok} = icmp eq i32 {ie}, 0"));
        let out_ty = ret_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let slot = self.fw.fresh_reg("js.res");
        self.fw.emit_alloca(&slot, &out_ty.ir_name());
        let l_ok = self.fw.fresh_label("js.ok");
        let l_err = self.fw.fresh_label("js.err");
        let l_end = self.fw.fresh_label("js.end");
        self.fw
            .emit_term(&format!("br i1 {is_ok}, label %{l_ok}, label %{l_err}"));
        self.fw.start_block(&l_ok);
        let ok_v = self.emit_schema_result(true, LlvmVal::new(LlvmType::Ptr, txt.clone()), ret_ty);
        let ok_c = self.coerce(ok_v, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {slot}",
            out_ty.ir_name(),
            ok_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_err);
        let exp_tag = self
            .registry
            .lookup("Codec", "ExportError")
            .map_or(0, |ci| ci.tag);
        let err_obj = self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            exp_tag,
            &[LlvmVal::new(LlvmType::Ptr, txt)],
        );
        let err_v = self.emit_schema_result(false, err_obj, ret_ty);
        let err_c = self.coerce(err_v, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {slot}",
            out_ty.ir_name(),
            err_c.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let fv = self.fw.fresh_reg("js.v");
        self.fw
            .emit(&format!("{fv} = load {}, ptr {slot}", out_ty.ir_name()));
        LlvmVal::new(out_ty, fv)
    }
}
