//! ADT constructor application and partial-application closure lowering.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecDict, SpecExpr};
use flick_ir::{Constructor, Span, TypeRef};

use super::CodegenError;
use super::closure_abi::{closure_abi_tag, emit_boxed_closure_thunk, emit_dual_abi_closure};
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
    #[expect(
        clippy::too_many_lines,
        reason = "handles nullary, unboxed, boxed, and Test.AssertionFailed constructor lowering"
    )]
    pub(super) fn lower_ctor_apply(
        &mut self,
        ctor: &Constructor,
        dicts: &[SpecDict],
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
        if arity == 0 && args.is_empty() && dicts.is_empty() && info.dict_count == 0 {
            return self.lower_nullary_ctor(ctor, expr.ty.as_ref(), expr.span);
        }
        if args.len() < arity {
            return self.emit_ctor_partial_application(ctor, &info, dicts, args, expr, live_after);
        }

        let adt_ty = self
            .catalog
            .resolve_ctor_type(self.program, ctor, expr.ty.as_ref());
        let field_tys = self
            .catalog
            .resolve_ctor_fields(self.program, ctor, expr.ty.as_ref());
        let use_tys = if adt_ty.is_agg() && field_tys.len() == args.len() {
            field_tys
        } else {
            info.field_types.clone()
        };
        let tmark = self.wasm_temps_mark();
        let mut vals = Vec::with_capacity(args.len() + dicts.len());
        let skip_live = self.owned.is_empty() && live_after.is_empty();
        let arg_live = if skip_live {
            Vec::new()
        } else {
            let mut v = vec![BTreeSet::new(); args.len()];
            let mut acc = live_after.clone();
            for i in (0..args.len()).rev() {
                v[i].clone_from(&acc);
                collect_used_locals(args[i], &self.direct_closures, &mut acc);
            }
            v
        };
        let is_poly_adt = self
            .catalog
            .index
            .find_type_decl(self.program, &ctor.module, &ctor.ty)
            .is_some_and(|d| !d.params.is_empty() && !d.error);
        for (idx, (arg, fty)) in args.iter().zip(&use_tys).enumerate() {
            let lv = if skip_live {
                live_after
            } else {
                &arg_live[idx]
            };
            let v = self.lower_expr_live(arg, lv)?;
            let c = if !adt_ty.is_agg()
                && *fty == LlvmType::Ptr
                && (is_poly_adt || v.ty != LlvmType::Ptr)
                && arg.ty.is_some()
            {
                self.emit_box_large_agg_if_needed(v, arg.ty.as_ref())
            } else {
                self.coerce(v, *fty)
            };
            self.wasm_push_temp(&c);
            vals.push(c);
        }
        for d in dicts {
            let dv = self.lower_spec_dict(d, live_after, expr.span)?;
            self.wasm_push_temp(&dv);
            vals.push(dv);
        }
        self.wasm_truncate_temps(tmark);
        if let LlvmType::Agg(agg_id) = adt_ty {
            let expected = self.unboxed_ctor_expected_fields(agg_id, info.tag);
            let coerced: Vec<LlvmVal> = vals
                .into_iter()
                .enumerate()
                .map(|(idx, v)| {
                    expected.get(idx).copied().map_or(v.clone(), |tty| {
                        let arg_ty = args.get(idx).and_then(|a| a.ty.as_ref());
                        if v.ty != LlvmType::Ptr && tty == LlvmType::Ptr && arg_ty.is_some() {
                            self.emit_box_large_agg_if_needed(v, arg_ty)
                        } else {
                            self.coerce(v, tty)
                        }
                    })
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
        let out = self.rt.emit_heap_aggregate_with_reuse(
            self.mw,
            &mut self.fw,
            self.catalog,
            reuse_tok.as_ref(),
            TAG_ADT,
            &info.tag.to_string(),
            &vals,
        );
        if ctor.module == "Test" && ctor.name == "AssertionFailed" {
            let fp = self.fw.fresh_reg("tafp");
            let fv = self.fw.fresh_reg("tafv");
            let fnx = self.fw.fresh_reg("tafn");
            self.fw.emit(&format!(
                "{fp} = getelementptr inbounds %flick_header, ptr {}, i32 0, i32 2",
                out.repr
            ));
            self.fw.emit(&format!("{fv} = load i16, ptr {fp}"));
            self.fw.emit(&format!("{fnx} = or i16 {fv}, 256"));
            self.fw.emit(&format!("store i16 {fnx}, ptr {fp}"));
        }
        Ok(out)
    }

    pub(super) fn unboxed_ctor_expected_fields(&self, agg_id: AggId, tag: u32) -> Vec<LlvmType> {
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

    fn emit_ctor_partial_application(
        &mut self,
        ctor: &Constructor,
        info: &CtorInfo,
        dicts: &[SpecDict],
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
            info.field_types.clone()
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
        // Capture any constructor-stored dictionaries first so subsequent curried
        // steps can simply append value arguments and reorder dicts to the end on finish.
        let mut captured = Vec::with_capacity(dicts.len() + args.len());
        for d in dicts {
            let dv = self.lower_spec_dict(d, &acc, expr.span)?;
            self.wasm_push_temp(&dv);
            captured.push(dv);
        }
        for ((arg, &fty), lv) in args.iter().zip(&target_fields).zip(&arg_live) {
            let v = self.lower_expr_live(arg, lv)?;
            let c = self.coerce(v, fty);
            self.wasm_push_temp(&c);
            captured.push(c);
        }
        self.wasm_truncate_temps(tmark);

        let base_id = self.mw.source_map.len();
        let cap_tys: Vec<LlvmType> = captured.iter().map(|v| v.ty).collect();
        let (abi_tag, boxed_sym, spec_sym) = self.emit_ctor_pap_step(
            info.tag,
            adt_ty,
            dicts.len(),
            &cap_tys,
            &rem_tys,
            &target_fields,
            base_id,
            0,
        );
        let boxed_fn = LlvmVal::new(LlvmType::Ptr, format!("@{boxed_sym}"));
        let spec_fn = LlvmVal::new(LlvmType::Ptr, format!("@{spec_sym}"));
        Ok(emit_dual_abi_closure(
            self.mw,
            &mut self.fw,
            self.catalog,
            self.rt,
            abi_tag,
            &boxed_fn,
            &spec_fn,
            &captured,
        ))
    }

    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "emits one 1-arg curried constructor partial-application step"
    )]
    fn emit_ctor_pap_step(
        &mut self,
        ctor_tag: u32,
        adt_ty: LlvmType,
        dict_count: usize,
        cap_tys: &[LlvmType],
        rem_tys: &[LlvmType],
        target_fields: &[LlvmType],
        base_id: usize,
        step: usize,
    ) -> (u32, String, String) {
        let fn_name = if step == 0 {
            format!("__flick_ctor_cl_{base_id}")
        } else {
            format!("__flick_ctor_cl_{base_id}_{step}")
        };
        self.mw.source_map.push(SourceMapEntry {
            symbol: fn_name.clone(),
            file: "<closure:ctor>".into(),
            line: 0,
            column: 0,
        });

        let pty = rem_tys[0];
        let val_idx = cap_tys.len().saturating_sub(dict_count);
        let want = target_fields.get(val_idx).copied().unwrap_or(pty);
        let is_last = rem_tys.len() == 1;
        let step_ret = if is_last { adt_ty } else { LlvmType::Ptr };
        let abi_tag = closure_abi_tag(self.catalog, Some(pty), step_ret);
        let header_ptrs = if abi_tag == 0 { 1 } else { 2 };

        let mut env_field_types = Vec::with_capacity(header_ptrs + cap_tys.len());
        for _ in 0..header_ptrs {
            env_field_types.push(LlvmType::Ptr);
        }
        env_field_types.extend_from_slice(cap_tys);

        let next_step = if is_last {
            None
        } else {
            let mut next_cap_tys = cap_tys.to_vec();
            next_cap_tys.push(want);
            Some(self.emit_ctor_pap_step(
                ctor_tag,
                adt_ty,
                dict_count,
                &next_cap_tys,
                &rem_tys[1..],
                target_fields,
                base_id,
                step + 1,
            ))
        };

        let mut sub_fw = FuncWriter::new();
        sub_fw.start_block("entry");
        let env_ptr = LlvmVal::new(LlvmType::Ptr, "%cl.env");
        let mut all_fields = Vec::with_capacity(cap_tys.len() + 1);
        for idx in 0..cap_tys.len() {
            let loaded = self.rt.emit_load_aggregate_field(
                &mut sub_fw,
                self.catalog,
                &env_ptr,
                &env_field_types,
                idx + header_ptrs,
            );
            if self.catalog.is_managed(loaded.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut sub_fw, &loaded);
            }
            all_fields.push(loaded);
        }
        let raw = LlvmVal::new(pty, "%p.0");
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

        if let Some((next_tag, next_box, next_spec)) = next_step {
            let nb = LlvmVal::new(LlvmType::Ptr, format!("@{next_box}"));
            let ns = LlvmVal::new(LlvmType::Ptr, format!("@{next_spec}"));
            let next_cl = emit_dual_abi_closure(
                self.mw,
                &mut sub_fw,
                self.catalog,
                self.rt,
                next_tag,
                &nb,
                &ns,
                &all_fields,
            );
            sub_fw.emit_ret(LlvmType::Ptr, &next_cl.repr);
        } else {
            // Move captured constructor dictionaries to the tail to match `[fields..., dicts...]`.
            let ordered_fields: Vec<LlvmVal> = if dict_count > 0 && dict_count <= all_fields.len() {
                all_fields[dict_count..]
                    .iter()
                    .chain(&all_fields[..dict_count])
                    .cloned()
                    .collect()
            } else {
                all_fields
            };
            let built = if let LlvmType::Agg(agg_id) = adt_ty {
                emit_construct_unboxed(self.catalog, &mut sub_fw, agg_id, ctor_tag, &ordered_fields)
            } else {
                self.rt.emit_heap_aggregate(
                    self.mw,
                    &mut sub_fw,
                    self.catalog,
                    TAG_ADT,
                    ctor_tag,
                    &ordered_fields,
                )
            };
            sub_fw.emit_ret(adt_ty, &built.repr);
        }

        let fn_ir = format!(
            "define internal {} @{fn_name}(ptr %cl.env, {} %p.0) {{\n{}}}",
            step_ret.ir_name(),
            pty.ir_name(),
            sub_fw
        );
        self.mw.push_function(&fn_ir);
        let boxed_name = if abi_tag == 0 {
            fn_name.clone()
        } else {
            emit_boxed_closure_thunk(
                self.catalog,
                self.mw,
                self.rt,
                &fn_name,
                Some(pty),
                step_ret,
            )
        };
        (abi_tag, boxed_name, fn_name)
    }

    pub(super) fn lower_nullary_ctor(
        &mut self,
        ctor: &Constructor,
        expr_ty: Option<&TypeRef>,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        let info = self
            .registry
            .lookup(&ctor.module, &ctor.name)
            .cloned()
            .ok_or_else(|| {
                CodegenError::at(
                    span,
                    format!("unknown constructor `{}.{}`", ctor.module, ctor.name),
                )
            })?;
        match &info.rep {
            flick_ir::Rep::Literal(flick_ir::EnumLit::String(s)) => {
                return Ok(self.rt.emit_utf16_literal(self.mw, &mut self.fw, s));
            }
            flick_ir::Rep::Literal(flick_ir::EnumLit::Int(n)) => {
                return Ok(LlvmVal::new(LlvmType::I32, n.to_string()));
            }
            _ => {}
        }
        if info.is_enum {
            return Ok(LlvmVal::new(LlvmType::I32, info.tag.to_string()));
        }
        let adt_ty = self.catalog.resolve_ctor_type(self.program, ctor, expr_ty);
        if let LlvmType::Agg(agg_id) = adt_ty {
            return Ok(emit_construct_unboxed(
                self.catalog,
                &mut self.fw,
                agg_id,
                info.tag,
                &[],
            ));
        }
        Ok(self.emit_static_nullary_adt(info.tag))
    }
}
