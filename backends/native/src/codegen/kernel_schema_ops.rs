//! Lowering of runtime `Schema.*` constructors (`schemaUnit`..`schemaRefinedOf`).

use flick_backend_support::specialize::SpecExpr;

use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::LlvmType;

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches all runtime Schema.* constructors and delegates Codec.* constructors"
    )]
    pub(super) fn try_lower_schema_rt_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Option<LlvmVal> {
        if fmod == "flick:Schema" {
            return self.try_lower_flick_schema_mod(fname, evaled, raw_args);
        }
        if fmod != "flick:rt" {
            return None;
        }
        if let Some(val) = self.try_lower_codec_ctor_foreign(fname, evaled, raw_args, whole) {
            return Some(val);
        }
        let prim_sk = match fname {
            "schemaUnit" => Some(0u32),
            "schemaBool" => Some(1),
            "schemaInt" => Some(2),
            "schemaInt8" => Some(3),
            "schemaInt16" => Some(4),
            "schemaInt64" => Some(5),
            "schemaUInt8" => Some(6),
            "schemaUInt16" => Some(7),
            "schemaUInt32" => Some(8),
            "schemaUInt64" => Some(9),
            "schemaNumber" => Some(10),
            "schemaFloat32" => Some(11),
            "schemaString" => Some(12),
            "schemaBigint" => Some(13),
            "schemaNever" => Some(14),
            "schemaUnknown" => Some(15),
            _ => None,
        };
        if let Some(sk) = prim_sk
            && evaled.is_empty()
        {
            self.rt.require_schema_rt(self.mw);
            let out = self.fw.fresh_reg("sp");
            self.fw
                .emit(&format!("{out} = call ptr @flick_schema_prim(i32 {sk})"));
            return Some(LlvmVal::new(LlvmType::Ptr, out));
        }
        match fname {
            "schemaList" if evaled.len() == 1 => {
                self.rt.require_schema_rt(self.mw);
                let inner = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let pack_sym = whole
                    .ty
                    .as_ref()
                    .and_then(|t| self.unwrap_schema_type(t))
                    .and_then(|t| super::collections::collection_item_type(Some(&t)).cloned())
                    .and_then(|er| self.emit_list_pack_fn(&er));
                let pack_arg = pack_sym.map_or_else(|| "null".to_owned(), |s| format!("@{s}"));
                let out = self.fw.fresh_reg("slist");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_list(ptr {}, ptr {pack_arg})",
                    inner.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "schemaOption" | "schemaRedacted" | "schemaUnboxed" if evaled.len() == 1 => {
                self.rt.require_schema_rt(self.mw);
                let sk = match fname {
                    "schemaOption" => 17u32,
                    "schemaRedacted" => 19,
                    _ => 24,
                };
                let inner = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("sun");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_unary(i32 {sk}, ptr {})",
                    inner.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "schemaResult" if evaled.len() == 2 => {
                self.rt.require_schema_rt(self.mw);
                let e = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let ok = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("sres");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_result(ptr {}, ptr {})",
                    e.repr, ok.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "schemaOpaque" if evaled.len() == 2 => {
                self.rt.require_schema_rt(self.mw);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let out = self.fw.fresh_reg("sopa");
                self.fw
                    .emit(&format!("{out} = call ptr @flick_schema_prim(i32 28)"));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "schemaWithGenerator" if evaled.len() == 2 => {
                self.rt.require_schema_rt(self.mw);
                let g = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let s = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("swg");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_with_gen(ptr {}, ptr {})",
                    g.repr, s.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "schemaField" if evaled.len() == 2 => {
                self.rt.require_schema_rt(self.mw);
                let lbl = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let s = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("sfld");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_field(ptr {}, ptr {})",
                    lbl.repr, s.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "schemaRecordOf" if evaled.len() == 1 => {
                self.rt.require_schema_rt(self.mw);
                let fs = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("srec");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_record(ptr {})",
                    fs.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "schemaItem" if evaled.len() == 1 => {
                Some(self.coerce(evaled[0].clone(), LlvmType::Ptr))
            }
            "schemaTupleOf" if evaled.len() == 1 => {
                self.rt.require_schema_rt(self.mw);
                let xs = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("stup");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_tuple(ptr {})",
                    xs.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "schemaAdtOf" if evaled.len() == 2 => {
                self.rt.require_schema_rt(self.mw);
                let nm = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let cs = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("sadt");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_adt(ptr {}, ptr {})",
                    nm.repr, cs.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "schemaLazyOf" | "schemaRecursive" if evaled.len() == 2 => {
                self.rt.require_schema_rt(self.mw);
                let nm = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let cl = self.box_schema_unary_cl(&evaled[1], raw_args[1].ty.as_ref());
                let cfn = if fname == "schemaLazyOf" {
                    "flick_schema_lazy"
                } else {
                    "flick_schema_recursive"
                };
                let out = self.fw.fresh_reg("slaz");
                self.fw.emit(&format!(
                    "{out} = call ptr @{cfn}(ptr {}, ptr {})",
                    nm.repr, cl.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "schemaLiterals" if evaled.len() == 3 => {
                self.rt.require_schema_rt(self.mw);
                let base = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let vfn = self.box_schema_unary_cl(&evaled[1], raw_args[1].ty.as_ref());
                let vals = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("slit");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_literals(ptr {}, ptr {}, ptr {})",
                    base.repr, vfn.repr, vals.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "schemaEnumTags" if evaled.len() == 2 => {
                self.rt.require_schema_rt(self.mw);
                let base = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let pairs = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("setag");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_enum_tags(ptr {}, ptr {})",
                    base.repr, pairs.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "schemaRefinedOf" if evaled.len() == 4 => {
                self.rt.require_schema_rt(self.mw);
                let nm = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let known = self.extract_opt_str_ptr(&evaled[1]);
                let base = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let parse = self.box_schema_unary_cl(&evaled[3], raw_args[3].ty.as_ref());
                let out = self.fw.fresh_reg("sref");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_schema_refined(ptr {}, ptr {}, ptr {}, ptr {})",
                    nm.repr, known.repr, base.repr, parse.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            _ => None,
        }
    }

    fn extract_opt_str_ptr(&mut self, opt: &LlvmVal) -> LlvmVal {
        if let LlvmType::Agg(_) = opt.ty {
            let flg = self.fw.fresh_reg("os.f");
            let pay = self.fw.fresh_reg("os.p");
            let out = self.fw.fresh_reg("os.o");
            self.fw.emit(&format!(
                "{flg} = extractvalue {} {}, 0",
                opt.ty.ir_name(),
                opt.repr
            ));
            self.fw.emit(&format!(
                "{pay} = extractvalue {} {}, 1",
                opt.ty.ir_name(),
                opt.repr
            ));
            self.fw
                .emit(&format!("{out} = select i1 {flg}, ptr {pay}, ptr null"));
            LlvmVal::new(LlvmType::Ptr, out)
        } else {
            let tag = self.rt.emit_load_ctor_tag(&mut self.fw, opt);
            let is_s = self.fw.fresh_reg("os.is");
            self.fw
                .emit(&format!("{is_s} = icmp eq i32 {}, 1", tag.repr));
            let res = self.emit_cond_phi(
                &is_s,
                LlvmType::Ptr,
                "os",
                |this| {
                    let f = this.rt.emit_load_aggregate_field(
                        &mut this.fw,
                        this.catalog,
                        opt,
                        &[LlvmType::Ptr],
                        0,
                    );
                    emit_retain_val(this.catalog, this.mw, this.rt, &mut this.fw, &f);
                    f
                },
                |_| LlvmVal::new(LlvmType::Ptr, "null"),
            );
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, opt);
            res
        }
    }
}
