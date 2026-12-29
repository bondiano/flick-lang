//! ADT constructor application and partial-application closure lowering.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::SpecExpr;
use flick_ir::Constructor;

use super::CodegenError;
use super::expr::FnLower;
use super::ir_writer::{FuncWriter, SourceMapEntry};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_retain_val};
use super::pattern::CtorInfo;
use super::runtime_calls::TAG_ADT;
use super::types::{AggId, LlvmType, split_fun_type};
use super::unboxed::{
    AggKind, emit_box_value, emit_coerce_agg, emit_construct_unboxed, emit_unbox_value,
};

impl FnLower<'_> {
    pub(super) fn lower_ctor_apply(
        &mut self,
        ctor: &Constructor,
        args: &[&SpecExpr],
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let info = self
            .registry
            .lookup(&ctor.module, &ctor.name)
            .cloned()
            .ok_or_else(|| {
                CodegenError::at(
                    expr.span,
                    format!("unknown constructor `{}.{}`", ctor.module, ctor.name),
                )
            })?;
        let arity = info.field_types.len();
        if arity == 0 && args.is_empty() {
            return self.lower_nullary_ctor(ctor, expr.ty.as_ref(), expr.span);
        }
        if args.len() < arity {
            return self.emit_ctor_partial_application(ctor, &info, args, expr, live_after);
        }

        let field_tys = self
            .catalog
            .resolve_ctor_fields(self.program, ctor, expr.ty.as_ref());
        let use_tys = if field_tys.len() == args.len() {
            field_tys
        } else {
            info.field_types.clone()
        };
        let mut arg_live = vec![BTreeSet::new(); args.len()];
        let mut acc = live_after.clone();
        for i in (0..args.len()).rev() {
            arg_live[i].clone_from(&acc);
            collect_used_locals(args[i], &self.direct_closures, &mut acc);
        }
        let tmark = self.wasm_temps_mark();
        let mut vals = Vec::with_capacity(args.len());
        for ((arg, fty), lv) in args.iter().zip(&use_tys).zip(&arg_live) {
            let v = self.lower_expr_live(arg, lv)?;
            let c = self.coerce(v, *fty);
            self.wasm_push_temp(&c);
            vals.push(c);
        }
        self.wasm_truncate_temps(tmark);
        let adt_ty = self
            .catalog
            .resolve_ctor_type(self.program, ctor, expr.ty.as_ref());
        if let LlvmType::Agg(agg_id) = adt_ty {
            let expected = self.unboxed_ctor_expected_fields(agg_id, info.tag);
            let coerced: Vec<LlvmVal> = vals
                .into_iter()
                .enumerate()
                .map(|(idx, v)| {
                    expected
                        .get(idx)
                        .copied()
                        .map_or(v.clone(), |tty| self.coerce(v, tty))
                })
                .collect();
            return Ok(emit_construct_unboxed(
                self.catalog,
                &mut self.fw,
                agg_id,
                info.tag,
                &coerced,
            ));
        }
        if let Some((arena_reg, needs_fin)) = self.active_arena_for(expr) {
            return Ok(self.rt.emit_arena_heap_aggregate(
                self.mw,
                &mut self.fw,
                self.catalog,
                &arena_reg,
                needs_fin,
                TAG_ADT,
                &info.tag.to_string(),
                &vals,
            ));
        }
        let reuse_tok = self.pending_reuse.take();
        Ok(self.rt.emit_heap_aggregate_with_reuse(
            self.mw,
            &mut self.fw,
            self.catalog,
            reuse_tok.as_ref(),
            TAG_ADT,
            &info.tag.to_string(),
            &vals,
        ))
    }

    fn unboxed_ctor_expected_fields(&self, agg_id: AggId, tag: u32) -> Vec<LlvmType> {
        let layout = self.catalog.get(agg_id);
        match &layout.kind {
            AggKind::Product => layout.fields.clone(),
            AggKind::OptionTag { payload_ty, .. } => vec![*payload_ty],
            AggKind::TaggedUniform { .. } => layout.fields.get(1..).unwrap_or(&[]).to_vec(),
            AggKind::TaggedPacked { ctor_fields } => {
                ctor_fields.get(&tag).cloned().unwrap_or_default()
            }
        }
    }

    /// Returns a pointer to a static immortal (`FLICK_FLAG_STATIC`) nullary heap
    /// ADT singleton for `tag`, avoiding heap allocations and RC traffic.
    pub(super) fn emit_static_nullary_adt(&mut self, tag: u32) -> LlvmVal {
        self.rt.require_rc(self.mw);
        let sym = format!("__flick_nullary_adt_{tag}");
        if self.mw.emitted_helpers.insert(sym.clone()) {
            let sz = if self.rt.profile.pointer_bits == 32 {
                24u32
            } else {
                32u32
            };
            let _ = writeln!(
                self.mw.globals,
                "@{sym} = internal constant {{ %flick_header, i32 }} {{ %flick_header {{ i32 -1, i16 {TAG_ADT}, i16 1, i32 {sz}, i32 0, ptr null }}, i32 {tag} }}"
            );
        }
        LlvmVal::new(LlvmType::Ptr, format!("@{sym}"))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "emits closure thunk and environment for bare or partially applied ADT constructors"
    )]
    fn emit_ctor_partial_application(
        &mut self,
        ctor: &Constructor,
        info: &CtorInfo,
        args: &[&SpecExpr],
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let arity = info.field_types.len();
        let missing = arity - args.len();
        let (rem_param_tys, ret_adt_ref) = if let Some(ety) = expr.ty.as_ref() {
            let (rem_refs, ret_ref) = split_fun_type(ety, missing);
            let rem_tys: Vec<LlvmType> = rem_refs
                .iter()
                .map(|r| self.catalog.resolve_type(self.program, r))
                .collect();
            (rem_tys, Some(ret_ref))
        } else {
            (Vec::new(), None)
        };
        let adt_ty = self
            .catalog
            .resolve_ctor_type(self.program, ctor, ret_adt_ref.as_ref());
        let resolved_fields =
            self.catalog
                .resolve_ctor_fields(self.program, ctor, ret_adt_ref.as_ref());
        let field_tys = if resolved_fields.len() == arity {
            resolved_fields
        } else {
            info.field_types.clone()
        };
        let target_fields: Vec<LlvmType> = if let LlvmType::Agg(agg_id) = adt_ty {
            self.unboxed_ctor_expected_fields(agg_id, info.tag)
        } else {
            field_tys.clone()
        };
        let rem_tys = if rem_param_tys.len() == missing {
            rem_param_tys
        } else {
            field_tys[args.len()..].to_vec()
        };

        let mut arg_live = vec![BTreeSet::new(); args.len()];
        let mut acc = live_after.clone();
        for i in (0..args.len()).rev() {
            arg_live[i].clone_from(&acc);
            collect_used_locals(args[i], &self.direct_closures, &mut acc);
        }
        let tmark = self.wasm_temps_mark();
        let mut captured = Vec::with_capacity(args.len());
        for ((arg, &fty), lv) in args.iter().zip(&target_fields).zip(&arg_live) {
            let v = self.lower_expr_live(arg, lv)?;
            let c = self.coerce(v, fty);
            self.wasm_push_temp(&c);
            captured.push(c);
        }
        self.wasm_truncate_temps(tmark);

        let closure_id = self.mw.source_map.len();
        let fn_name = format!("__flick_ctor_cl_{closure_id}");
        self.mw.source_map.push(SourceMapEntry {
            symbol: fn_name.clone(),
            file: "<closure:ctor>".into(),
            line: 0,
            column: 0,
        });

        let mut env_field_types = Vec::with_capacity(1 + captured.len());
        env_field_types.push(LlvmType::Ptr);
        for val in &captured {
            env_field_types.push(val.ty);
        }

        let mut sub_fw = FuncWriter::new();
        sub_fw.start_block("entry");
        let env_ptr = LlvmVal::new(LlvmType::Ptr, "%cl.env");
        let mut all_fields = Vec::with_capacity(arity);
        for idx in 0..captured.len() {
            let loaded = self.rt.emit_load_aggregate_field(
                &mut sub_fw,
                self.catalog,
                &env_ptr,
                &env_field_types,
                idx + 1,
            );
            if self.catalog.is_managed(loaded.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut sub_fw, &loaded);
            }
            all_fields.push(loaded);
        }
        for (idx, &pty) in rem_tys.iter().enumerate() {
            let raw = LlvmVal::new(pty, format!("%p.{idx}"));
            let want = target_fields
                .get(captured.len() + idx)
                .copied()
                .unwrap_or(pty);
            let coerced = if raw.ty == want {
                raw
            } else if want == LlvmType::Ptr {
                emit_box_value(self.catalog, self.mw, self.rt, &mut sub_fw, &raw)
            } else if raw.ty == LlvmType::Ptr {
                emit_unbox_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut sub_fw,
                    &raw,
                    want,
                    true,
                )
            } else if let (LlvmType::Agg(from_id), LlvmType::Agg(to_id)) = (raw.ty, want) {
                emit_coerce_agg(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut sub_fw,
                    &raw,
                    from_id,
                    to_id,
                )
            } else {
                raw
            };
            all_fields.push(coerced);
        }

        let built = if let LlvmType::Agg(agg_id) = adt_ty {
            emit_construct_unboxed(self.catalog, &mut sub_fw, agg_id, info.tag, &all_fields)
        } else {
            self.rt.emit_heap_aggregate(
                self.mw,
                &mut sub_fw,
                self.catalog,
                TAG_ADT,
                info.tag,
                &all_fields,
            )
        };
        sub_fw.emit_ret(adt_ty, &built.repr);

        let mut hdr = String::from("ptr %cl.env");
        for (idx, &pty) in rem_tys.iter().enumerate() {
            let _ = write!(hdr, ", {} %p.{idx}", pty.ir_name());
        }
        let fn_ir = format!(
            "define internal {} @{fn_name}({hdr}) {{\n{}}}",
            adt_ty.ir_name(),
            sub_fw.buf
        );
        self.mw.push_function(&fn_ir);

        let entry_fn = LlvmVal::new(LlvmType::Ptr, format!("@{fn_name}"));
        Ok(self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry_fn,
            &captured,
        ))
    }
}
