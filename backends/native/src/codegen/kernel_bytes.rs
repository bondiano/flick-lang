//! `"flick:String"` and `"flick:rt"` `Bytes` kernel intrinsics plus shared
//! `Option`/`Result`/tuple construction helpers for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, ItemKind, TypeRef};

use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::TAG_ADT;
use super::types::LlvmType;
use super::unboxed::emit_construct_unboxed;

impl FnLower<'_> {
    /// Resolves `(foreign_module, foreign_export)` for a `CallForeign` target via `Program.modules`.
    pub(super) fn lookup_foreign_binding(
        &self,
        module: &str,
        name: &str,
    ) -> Option<(String, String)> {
        if module.starts_with("flick:") {
            return Some((module.to_owned(), name.to_owned()));
        }
        self.program.modules.iter().find_map(|m| {
            (m.name == module).then(|| {
                m.items.iter().find_map(|item| match &item.kind {
                    ItemKind::Foreign(f) if f.name == name => f
                        .binding
                        .module_export()
                        .map(|(fm, fn_name)| (fm.to_owned(), fn_name.to_owned())),
                    _ => None,
                })
            })?
        })
    }

    pub(super) fn emit_option_some(&mut self, val: LlvmVal, ret_ty: Option<&TypeRef>) -> LlvmVal {
        let some_tag = self.option_ctor_tag("Some").unwrap_or(0);
        if let Some(t) = ret_ty
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            let layout = self.catalog.get(agg_id).clone();
            let field_ty = layout.fields.last().copied().unwrap_or(val.ty);
            let coerced = self.coerce(val, field_ty);
            return emit_construct_unboxed(
                self.catalog,
                &mut self.fw,
                agg_id,
                some_tag,
                &[coerced],
            );
        }
        self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            some_tag,
            &[val],
        )
    }

    pub(super) fn emit_option_none(&mut self, ret_ty: Option<&TypeRef>) -> LlvmVal {
        let none_tag = self.option_ctor_tag("None").unwrap_or(1);
        if let Some(t) = ret_ty
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            return emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, none_tag, &[]);
        }
        self.rt
            .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, none_tag, &[])
    }

    fn option_ctor_tag(&self, ctor_name: &str) -> Option<u32> {
        self.registry
            .ctors
            .iter()
            .find(|((m, n), _)| n == ctor_name && (m == "Prelude" || m == "Core" || m == "Option"))
            .or_else(|| {
                self.registry
                    .ctors
                    .iter()
                    .find(|((_, n), _)| n == ctor_name)
            })
            .map(|(_, info)| info.tag)
    }

    fn result_ctor_tag(&self, ctor_name: &str) -> Option<u32> {
        self.registry
            .ctors
            .iter()
            .find(|((m, n), _)| n == ctor_name && (m == "Prelude" || m == "Core" || m == "Result"))
            .or_else(|| {
                self.registry
                    .ctors
                    .iter()
                    .find(|((_, n), _)| n == ctor_name)
            })
            .map(|(_, info)| info.tag)
    }

    pub(super) fn emit_result_ctor(
        &mut self,
        ctor_name: &str,
        fallback_tag: u32,
        val: LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let tag = self.result_ctor_tag(ctor_name).unwrap_or(fallback_tag);
        if let Some(t) = ret_ty
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            let layout = self.catalog.get(agg_id).clone();
            let field_ty = match &layout.kind {
                super::unboxed::AggKind::TaggedPacked { ctor_fields } => ctor_fields
                    .get(&tag)
                    .and_then(|fs| fs.first())
                    .copied()
                    .unwrap_or(val.ty),
                _ => layout.fields.last().copied().unwrap_or(val.ty),
            };
            let coerced = self.coerce(val, field_ty);
            return emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, tag, &[coerced]);
        }
        self.rt
            .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, tag, &[val])
    }

    pub(super) fn emit_pair(
        &mut self,
        a: LlvmVal,
        b: LlvmVal,
        pair_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        if let Some(t) = pair_ty
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            let expected = self.catalog.get(agg_id).fields.clone();
            let ca = self.coerce(a, expected.first().copied().unwrap_or(LlvmType::Ptr));
            let cb = self.coerce(b, expected.get(1).copied().unwrap_or(LlvmType::Ptr));
            return emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, 0, &[ca, cb]);
        }
        self.rt
            .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, 0, &[a, b])
    }

    pub(super) fn emit_triple(
        &mut self,
        a: LlvmVal,
        b: LlvmVal,
        c: LlvmVal,
        triple_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        if let Some(t) = triple_ty
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            let expected = self.catalog.get(agg_id).fields.clone();
            let ca = self.coerce(a, expected.first().copied().unwrap_or(LlvmType::Ptr));
            let cb = self.coerce(b, expected.get(1).copied().unwrap_or(LlvmType::Ptr));
            let cc = self.coerce(c, expected.get(2).copied().unwrap_or(LlvmType::Ptr));
            return emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, 0, &[ca, cb, cc]);
        }
        self.rt
            .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, 0, &[a, b, c])
    }

    pub(super) fn emit_cond_option(
        &mut self,
        cond_reg: &str,
        option_ty: Option<&TypeRef>,
        build_some: impl FnOnce(&mut Self) -> LlvmVal,
    ) -> LlvmVal {
        let lbl_some = self.fw.fresh_label("opt.some");
        let lbl_none = self.fw.fresh_label("opt.none");
        let lbl_join = self.fw.fresh_label("opt.join");
        self.fw.emit_term(&format!(
            "br i1 {cond_reg}, label %{lbl_some}, label %{lbl_none}"
        ));
        let out_llvm = option_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });

        self.fw.start_block(&lbl_some);
        let payload = build_some(self);
        let some_v = self.emit_option_some(payload, option_ty);
        let some_c = self.coerce(some_v, out_llvm);
        let some_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_none);
        let none_v = self.emit_option_none(option_ty);
        let none_c = self.coerce(none_v, out_llvm);
        let none_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_join);
        let out = self.fw.fresh_reg("opt.res");
        self.fw.emit(&format!(
            "{out} = phi {} [ {}, %{some_blk} ], [ {}, %{none_blk} ]",
            out_llvm.ir_name(),
            some_c.repr,
            none_c.repr
        ));
        LlvmVal::new(out_llvm, out)
    }

    /// Lowers `"flick:String"` and `"flick:rt"` `Bytes` kernel calls.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches canonical String and Bytes kernel primitives"
    )]
    pub(super) fn try_lower_string_or_bytes_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        whole: &SpecExpr,
    ) -> Option<LlvmVal> {
        let ret_ty = whole.ty.as_ref();
        match (fmod, fname) {
            ("flick:String", "length") if evaled.len() == 1 => {
                let out = self.rt.emit_utf16_len(self.mw, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(out)
            }
            ("flick:String", "slice" | "flickSlice") if evaled.len() == 3 => {
                let (s_val, start, end) = if evaled[0].ty == LlvmType::Ptr {
                    (&evaled[0], &evaled[1], &evaled[2])
                } else {
                    (&evaled[2], &evaled[0], &evaled[1])
                };
                let out = self.emit_utf16_slice_arena_or_rc(whole, s_val, start, end);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, s_val);
                Some(out)
            }
            ("flick:String", "charCodeAt" | "flickCharCodeAt") if evaled.len() == 2 => {
                self.rt.require_utf16(self.mw);
                let (idx, s_val) = if evaled[0].ty == LlvmType::Ptr {
                    (&evaled[1], &evaled[0])
                } else {
                    (&evaled[0], &evaled[1])
                };
                let len = self.rt.emit_utf16_len(self.mw, &mut self.fw, s_val);
                let ge0 = self.fw.fresh_reg("cge");
                let ltl = self.fw.fresh_reg("clt");
                let ok = self.fw.fresh_reg("cok");
                self.fw
                    .emit(&format!("{ge0} = icmp sge i32 {}, 0", idx.repr));
                self.fw
                    .emit(&format!("{ltl} = icmp slt i32 {}, {}", idx.repr, len.repr));
                self.fw.emit(&format!("{ok} = and i1 {ge0}, {ltl}"));
                let out = self.emit_cond_option(&ok, ret_ty, |this| {
                    let u = this.fw.fresh_reg("cu");
                    let ext = this.fw.fresh_reg("ci");
                    this.fw.emit(&format!(
                        "{u} = call zeroext i16 @flick_utf16_unit_at(ptr {}, i32 {})",
                        s_val.repr, idx.repr
                    ));
                    this.fw.emit(&format!("{ext} = zext i16 {u} to i32"));
                    LlvmVal::new(LlvmType::I32, ext)
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, s_val);
                Some(out)
            }
            ("flick:String", "indexOf" | "flickIndexOf" | "lastIndexOf" | "flickLastIndexOf")
                if evaled.len() == 2 =>
            {
                self.rt.require_utf16(self.mw);
                let sym = if fname.contains("last") || fname.contains("Last") {
                    "flick_utf16_last_index_of"
                } else {
                    "flick_utf16_index_of"
                };
                let pos = self.fw.fresh_reg("idxof");
                self.fw.emit(&format!(
                    "{pos} = call i32 @{sym}(ptr {}, ptr {})",
                    evaled[1].repr, evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let found = self.fw.fresh_reg("ifnd");
                self.fw.emit(&format!("{found} = icmp sge i32 {pos}, 0"));
                let out = self
                    .emit_cond_option(&found, ret_ty, |_| LlvmVal::new(LlvmType::I32, pos.clone()));
                Some(out)
            }

            ("flick:rt", "bytesEmpty") if evaled.is_empty() => {
                Some(self.emit_bytes_empty_arena_or_rc(whole))
            }
            ("flick:rt", "bytesLength") if evaled.len() == 1 => {
                self.rt.require_bytes(self.mw);
                let out = self.fw.fresh_reg("blen");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_bytes_len(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::I32, out))
            }
            ("flick:rt", "bytesAt") if evaled.len() == 2 => {
                self.rt.require_bytes(self.mw);
                let out = self.fw.fresh_reg("bat");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_bytes_at(ptr {}, i32 {})",
                    evaled[1].repr, evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::new(LlvmType::I32, out))
            }
            ("flick:rt", "bytesGet") if evaled.len() == 2 => {
                self.rt.require_bytes(self.mw);
                let slot = self.fw.fresh_reg("bget.out");
                self.fw.emit_alloca(&slot, "i32");
                let ok = self.fw.fresh_reg("bget.ok");
                self.fw.emit(&format!(
                    "{ok} = call i1 @flick_bytes_get(ptr {}, i32 {}, ptr {slot})",
                    evaled[1].repr, evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let out = self.emit_cond_option(&ok, ret_ty, |this| {
                    let b = this.fw.fresh_reg("bval");
                    this.fw.emit(&format!("{b} = load i32, ptr {slot}"));
                    LlvmVal::new(LlvmType::I32, b)
                });
                Some(out)
            }
            ("flick:rt", "bytesSlice") if evaled.len() == 3 => {
                self.rt.require_bytes(self.mw);
                let sl = self.fw.fresh_reg("bsl");
                self.fw.emit(&format!(
                    "{sl} = call ptr @flick_bytes_slice(ptr {}, i32 {}, i32 {})",
                    evaled[2].repr, evaled[0].repr, evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                let ok = self.fw.fresh_reg("bsl.ok");
                self.fw.emit(&format!("{ok} = icmp ne ptr {sl}, null"));
                let out =
                    self.emit_cond_option(&ok, ret_ty, |_| LlvmVal::new(LlvmType::Ptr, sl.clone()));
                Some(out)
            }
            ("flick:rt", "bytesEqualConstantTime") if evaled.len() == 2 => {
                self.rt.require_bytes(self.mw);
                let eq = self.fw.fresh_reg("beq");
                self.fw.emit(&format!(
                    "{eq} = call i1 @flick_bytes_equal_ct(ptr {}, ptr {})",
                    evaled[0].repr, evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::new(LlvmType::I1, eq))
            }
            ("flick:rt", "bytesEncodeUtf8") if evaled.len() == 1 => {
                self.rt.require_bytes(self.mw);
                let out = self.fw.fresh_reg("butf8");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_bytes_encode_utf8(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("flick:rt", "bytesDecodeUtf8") if evaled.len() == 1 => {
                self.rt.require_bytes(self.mw);
                let dec = self.fw.fresh_reg("bdec");
                self.fw.emit(&format!(
                    "{dec} = call ptr @flick_bytes_decode_utf8(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let ok = self.fw.fresh_reg("bdec.ok");
                self.fw.emit(&format!("{ok} = icmp ne ptr {dec}, null"));
                let out = self
                    .emit_cond_option(&ok, ret_ty, |_| LlvmVal::new(LlvmType::Ptr, dec.clone()));
                Some(out)
            }
            ("flick:rt", "bytesToList") if evaled.len() == 1 => {
                self.rt.require_bytes(self.mw);
                let out = self.fw.fresh_reg("btol");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_bytes_to_list(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("flick:rt", "bytesFromList") if evaled.len() == 1 => {
                self.rt.require_bytes(self.mw);
                let eidx = self.fw.fresh_reg("bf.eidx");
                let eval = self.fw.fresh_reg("bf.eval");
                self.fw.emit_alloca(&eidx, "i32");
                self.fw.emit_alloca(&eval, "i32");
                let packed = self.fw.fresh_reg("bf.out");
                self.fw.emit(&format!(
                    "{packed} = call ptr @flick_bytes_from_list(ptr {}, ptr {eidx}, ptr {eval})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let ok = self.fw.fresh_reg("bf.ok");
                self.fw.emit(&format!("{ok} = icmp ne ptr {packed}, null"));
                let lbl_ok = self.fw.fresh_label("bfl.ok");
                let lbl_err = self.fw.fresh_label("bfl.err");
                let lbl_join = self.fw.fresh_label("bfl.join");
                self.fw
                    .emit_term(&format!("br i1 {ok}, label %{lbl_ok}, label %{lbl_err}"));
                let res_llvm = ret_ty.map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                self.fw.start_block(&lbl_ok);
                let ok_v =
                    self.emit_result_ctor("Ok", 0, LlvmVal::new(LlvmType::Ptr, packed), ret_ty);
                let ok_c = self.coerce(ok_v, res_llvm);
                let ok_blk = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{lbl_join}"));

                self.fw.start_block(&lbl_err);
                let ei = self.fw.fresh_reg("ei");
                let ev = self.fw.fresh_reg("ev");
                self.fw.emit(&format!("{ei} = load i32, ptr {eidx}"));
                self.fw.emit(&format!("{ev} = load i32, ptr {eval}"));
                let err_pair_ty = ret_ty.and_then(|t| match &**t {
                    IrType::Named { args, .. } => args.first(),
                    _ => None,
                });
                let pair = self.emit_pair(
                    LlvmVal::new(LlvmType::I32, ei),
                    LlvmVal::new(LlvmType::I32, ev),
                    err_pair_ty,
                );
                let err_v = self.emit_result_ctor("Err", 1, pair, ret_ty);
                let err_c = self.coerce(err_v, res_llvm);
                let err_blk = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{lbl_join}"));

                self.fw.start_block(&lbl_join);
                let out = self.fw.fresh_reg("bfl.res");
                self.fw.emit(&format!(
                    "{out} = phi {} [ {}, %{ok_blk} ], [ {}, %{err_blk} ]",
                    res_llvm.ir_name(),
                    ok_c.repr,
                    err_c.repr
                ));
                Some(LlvmVal::new(res_llvm, out))
            }
            _ => None,
        }
    }
}
