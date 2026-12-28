//! Shared `Option`/`Result`/tuple construction and foreign binding lookup
//! helpers for `flick/native` kernel lowering.

use flick_ir::{IrType, ItemKind, TypeRef};

use super::expr::FnLower;
use super::numeric::LlvmVal;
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
        let coerced = if ret_ty.is_some() {
            let payload_ty = self.option_payload_type(ret_ty);
            self.coerce(val, payload_ty)
        } else {
            val
        };
        self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            some_tag,
            &[coerced],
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

    pub(super) fn option_ctor_tag_pub(&self, ctor_name: &str) -> Option<u32> {
        self.option_ctor_tag(ctor_name)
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
        let coerced = if let Some(t) = ret_ty
            && let IrType::Named { args, .. } = &**t
            && args.len() == 2
        {
            let idx = usize::from(ctor_name != "Err");
            let payload_ty = self.catalog.resolve_type(self.program, &args[idx]);
            self.coerce(val, payload_ty)
        } else {
            val
        };
        self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            tag,
            &[coerced],
        )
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
        let (ca, cb) = if let Some(t) = pair_ty
            && let IrType::Tuple(elems) = &**t
            && elems.len() == 2
        {
            let ta = self.catalog.resolve_type(self.program, &elems[0]);
            let tb = self.catalog.resolve_type(self.program, &elems[1]);
            (self.coerce(a, ta), self.coerce(b, tb))
        } else {
            (a, b)
        };
        self.rt
            .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, 0, &[ca, cb])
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
        let (ca, cb, cc) = if let Some(t) = triple_ty
            && let IrType::Tuple(elems) = &**t
            && elems.len() == 3
        {
            let ta = self.catalog.resolve_type(self.program, &elems[0]);
            let tb = self.catalog.resolve_type(self.program, &elems[1]);
            let tc = self.catalog.resolve_type(self.program, &elems[2]);
            (self.coerce(a, ta), self.coerce(b, tb), self.coerce(c, tc))
        } else {
            (a, b, c)
        };
        self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            0,
            &[ca, cb, cc],
        )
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
}
