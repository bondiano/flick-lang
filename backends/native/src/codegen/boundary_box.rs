//! Boundary boxing and unboxing for records, tuples, lists, and closures
//! crossing monomorphic / polymorphic boundaries.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, ValueRep};
use flick_ir::{IrType, TypeRef};

use super::CodegenError;
use super::collections::collection_item_type;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::record_dict::resolve_record_shape;
use super::runtime_calls::TAG_ADT;
use super::types::LlvmType;
use super::unboxed::{emit_box_value, emit_unbox_value};

impl FnLower<'_> {
    pub(super) fn lower_unbox_expr(
        &mut self,
        inner: &SpecExpr,
        to_ty: &TypeRef,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let cancelled_box = matches!(inner.kind, SpecExprKind::Box { .. });
        let raw_inner = match &inner.kind {
            SpecExprKind::Box { expr: raw, .. } => raw.as_ref(),
            _ => inner,
        };
        let v = self.lower_expr_live(raw_inner, live_after)?;
        let unboxed = self.emit_unbox_large_agg_if_needed(v, to_ty);
        if !cancelled_box && unboxed.ty == LlvmType::Ptr {
            let inner_boxed_cl = matches!(inner.rep, ValueRep::Boxed)
                && match &inner.kind {
                    SpecExprKind::Lambda { params, body } => {
                        params.iter().any(|p| matches!(p.rep, ValueRep::Boxed))
                            || matches!(body.rep, ValueRep::Boxed)
                    }
                    SpecExprKind::Local(n) => {
                        !self.local_lambda_abis.contains_key(n)
                            && (self.boxed_params.contains(n) || self.is_fallback_abi())
                    }
                    SpecExprKind::MethodCall { dict, name } => {
                        !(super::dict_structural::resolve_structural_dict(dict).is_some_and(
                            |(cls, _)| {
                                matches!(
                                    (cls.as_str(), name.as_str()),
                                    ("Show", "show")
                                        | ("Hash", "hash")
                                        | ("Eq", "eq")
                                        | ("Ord", "compare")
                                )
                            },
                        ) && inner.ty.is_some())
                    }
                    _ => true,
                };
            if inner_boxed_cl {
                return Ok(self.emit_unbox_boxed_closure_if_needed(unboxed, to_ty));
            }
            if let Some(src_ty) = inner.ty.as_ref()
                && self.fun_abi_differs(src_ty, to_ty)
            {
                return Ok(self.emit_closure_abi_adapter(&unboxed, src_ty, to_ty));
            }
        }
        Ok(unboxed)
    }

    /// Boxes a value crossing into polymorphic `Ptr` representation, recursively
    /// adapting function fields inside `Option` / single-constructor ADTs and
    /// converting monomorphic `> 4`-field records/tuples to canonical boxed form.
    pub(super) fn emit_box_large_agg_if_needed(
        &mut self,
        val: LlvmVal,
        from_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        if let Some(ty) = from_ty {
            if let Some(boxed) = self.try_box_option_boundary(&val, ty, 0) {
                return boxed;
            }
            if let Some(boxed) = self.try_box_multi_ctor_adt(&val, ty, 0) {
                return boxed;
            }
            if let Some(boxed) = self.try_box_tuple_boundary(&val, ty, 0) {
                return boxed;
            }
            if let Some(boxed) = self.try_box_record_boundary(&val, ty, 0) {
                return boxed;
            }
            if let Some(boxed) = self.try_box_single_ctor_adt(&val, ty, 0) {
                return boxed;
            }
            if val.ty != LlvmType::Ptr {
                return emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, &val);
            }
            return self.emit_box_ptr_record_or_tuple(val, Some(ty));
        }
        if val.ty != LlvmType::Ptr {
            return emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, &val);
        }
        val
    }

    /// Runtime-guarded boundary boxing for heap `Ptr` records (`TAG_ADT -> FLICK_TAG_DICT`)
    /// and tuples without touching polymorphic single-constructor ADTs (e.g. `HashMap`).
    #[expect(
        clippy::too_many_lines,
        reason = "handles runtime-guarded closed record dict boxing and large/nested tuples"
    )]
    pub(super) fn emit_box_ptr_record_or_tuple(
        &mut self,
        val: LlvmVal,
        from_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let Some(ty) = from_ty else {
            return val;
        };
        if val.ty != LlvmType::Ptr || self.catalog.resolve_type(self.program, ty).is_agg() {
            return val;
        }
        if let Some((fields, false)) =
            resolve_record_shape(self.program, &self.catalog.index, Some(ty))
            && !fields.is_empty()
        {
            self.rt.require_dict(self.mw);
            let is_d = self.fw.fresh_reg("box.isd");
            let is_dict = self.fw.fresh_reg("box.dict");
            self.fw.emit(&format!(
                "{is_d} = call i32 @flick_struct_is_dict(ptr {})",
                val.repr
            ));
            self.fw.emit(&format!("{is_dict} = icmp ne i32 {is_d}, 0"));
            let l_keep = self.fw.fresh_label("box.keep");
            let l_conv = self.fw.fresh_label("box.conv");
            let l_done = self.fw.fresh_label("box.done");
            self.fw.emit_term(&format!(
                "br i1 {is_dict}, label %{l_keep}, label %{l_conv}"
            ));
            self.fw.start_block(&l_keep);
            self.fw.emit_term(&format!("br label %{l_done}"));
            self.fw.start_block(&l_conv);
            let ftypes: Vec<LlvmType> = fields
                .iter()
                .map(|(_, t)| self.catalog.resolve_type(self.program, t))
                .collect();
            let mut pairs = Vec::with_capacity(fields.len());
            for (idx, (label, fty_ref)) in fields.iter().enumerate() {
                let loaded = self.rt.emit_load_aggregate_field(
                    &mut self.fw,
                    self.catalog,
                    &val,
                    &ftypes,
                    idx,
                );
                if self.catalog.is_managed(loaded.ty) {
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &loaded);
                }
                let adapted = self.emit_box_boundary_field(loaded, fty_ref);
                pairs.push((label.clone(), adapted));
            }
            let dict = self.emit_record_dict(&pairs);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
            let conv_end = self.fw.current_block.clone();
            self.fw.emit_term(&format!("br label %{l_done}"));
            self.fw.start_block(&l_done);
            let res = self.fw.fresh_reg("box.res");
            self.fw.emit(&format!(
                "{res} = phi ptr [ {}, %{l_keep} ], [ {}, %{conv_end} ]",
                val.repr, dict.repr
            ));
            return LlvmVal::new(LlvmType::Ptr, res);
        }
        if let IrType::Tuple(elems) = &**ty
            && !elems.is_empty()
        {
            let uniform_heap = elems.len() <= super::unboxed::MAX_UNBOXED_FIELDS;
            let needs_adapt = elems.iter().any(|e| self.type_needs_boundary_adapt(e, 0));
            let ftypes: Vec<LlvmType> = elems
                .iter()
                .map(|e| self.catalog.resolve_type(self.program, e))
                .collect();
            if (!uniform_heap && ftypes.iter().any(|&t| t != LlvmType::Ptr)) || needs_adapt {
                let guard_all_ptr = !uniform_heap && (!needs_adapt || self.is_fallback_abi());
                let (l_keep, l_done) = if guard_all_ptr {
                    let is_ap = self.emit_is_all_ptr_adt(&val);
                    let lk = self.fw.fresh_label("btup.keep");
                    let lc = self.fw.fresh_label("btup.conv");
                    let ld = self.fw.fresh_label("btup.done");
                    self.fw
                        .emit_term(&format!("br i1 {is_ap}, label %{lk}, label %{lc}"));
                    self.fw.start_block(&lk);
                    self.fw.emit_term(&format!("br label %{ld}"));
                    self.fw.start_block(&lc);
                    (Some(lk), Some(ld))
                } else {
                    (None, None)
                };
                let slot_tys = if uniform_heap {
                    vec![LlvmType::Ptr; elems.len()]
                } else {
                    ftypes
                };
                let mut boxed = Vec::with_capacity(elems.len());
                for (idx, ety) in elems.iter().enumerate() {
                    let loaded = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        &val,
                        &slot_tys,
                        idx,
                    );
                    if self.catalog.is_managed(loaded.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &loaded);
                    }
                    boxed.push(self.emit_box_boundary_field(loaded, ety));
                }
                let out = self.rt.emit_heap_aggregate(
                    self.mw,
                    &mut self.fw,
                    self.catalog,
                    TAG_ADT,
                    0,
                    &boxed,
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                if let (Some(lk), Some(ld)) = (l_keep, l_done) {
                    let conv_end = self.fw.current_block.clone();
                    self.fw.emit_term(&format!("br label %{ld}"));
                    self.fw.start_block(&ld);
                    let res = self.fw.fresh_reg("btup.res");
                    self.fw.emit(&format!(
                        "{res} = phi ptr [ {}, %{lk} ], [ {}, %{conv_end} ]",
                        val.repr, out.repr
                    ));
                    return LlvmVal::new(LlvmType::Ptr, res);
                }
                return out;
            }
        }
        val
    }

    /// Unboxes a polymorphic `Ptr` back into its concrete monomorphic type,
    /// recursively adapting function fields inside `Option` / single-constructor
    /// ADTs and unpacking boxed-element `List T` arrays into typed unboxed arrays.
    pub(super) fn emit_unbox_large_agg_if_needed(
        &mut self,
        val: LlvmVal,
        to_ty: &TypeRef,
    ) -> LlvmVal {
        let target = self.catalog.resolve_type(self.program, to_ty);
        if let Some(unboxed) = self.try_unbox_option_boundary(&val, to_ty, target, 0) {
            return unboxed;
        }
        if let Some(unboxed) = self.try_unbox_multi_ctor_adt(&val, to_ty, target, 0) {
            return unboxed;
        }
        if let Some(unboxed) = self.try_unbox_tuple_boundary(&val, to_ty, target, 0) {
            return unboxed;
        }
        if let Some(unboxed) = self.try_unbox_record_boundary(&val, to_ty, target, 0) {
            return unboxed;
        }
        if let Some(unboxed) = self.try_unbox_single_ctor_adt(&val, to_ty, target, 0) {
            return unboxed;
        }
        if val.ty != target {
            return emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &val,
                target,
                true,
            );
        }
        if val.ty != LlvmType::Ptr {
            return val;
        }
        self.emit_unbox_ptr_container(val, to_ty)
    }

    /// Runtime-guarded boundary unboxing for heap `Ptr` lists, closed records, and
    /// tuples without re-wrapping polymorphic single-constructor ADTs (e.g. `HashMap`).
    #[expect(
        clippy::too_many_lines,
        reason = "handles boxed-element List unpacking, closed record dict unboxing, and tuples"
    )]
    pub(super) fn emit_unbox_ptr_container(&mut self, val: LlvmVal, to_ty: &TypeRef) -> LlvmVal {
        if val.ty != LlvmType::Ptr {
            return val;
        }
        if super::adt_eq::is_list_type(self.program, Some(to_ty))
            && let Some(elem_ref) = collection_item_type(Some(to_ty)).cloned()
        {
            return self.emit_unbox_list_if_needed(val, &elem_ref);
        }
        if let Some((fields, false)) =
            resolve_record_shape(self.program, &self.catalog.index, Some(to_ty))
            && !fields.is_empty()
        {
            self.rt.require_dict(self.mw);
            let is_d = self.fw.fresh_reg("unb.isd");
            let is_dict = self.fw.fresh_reg("unb.dict");
            self.fw.emit(&format!(
                "{is_d} = call i32 @flick_struct_is_dict(ptr {})",
                val.repr
            ));
            self.fw.emit(&format!("{is_dict} = icmp ne i32 {is_d}, 0"));
            let l_conv = self.fw.fresh_label("unb.conv");
            let l_keep = self.fw.fresh_label("unb.keep");
            let l_done = self.fw.fresh_label("unb.done");
            self.fw.emit_term(&format!(
                "br i1 {is_dict}, label %{l_conv}, label %{l_keep}"
            ));
            self.fw.start_block(&l_conv);
            let mut unboxed = Vec::with_capacity(fields.len());
            for (idx, (label, fty_ref)) in fields.iter().enumerate() {
                let fty = self.catalog.resolve_type(self.program, fty_ref);
                let fv = self.emit_dict_record_get(&val, label, idx, fty);
                unboxed.push(self.emit_unbox_boundary_field(fv, fty_ref));
            }
            let out = self.rt.emit_heap_aggregate(
                self.mw,
                &mut self.fw,
                self.catalog,
                TAG_ADT,
                0,
                &unboxed,
            );
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
            let conv_end = self.fw.current_block.clone();
            self.fw.emit_term(&format!("br label %{l_done}"));
            self.fw.start_block(&l_keep);
            self.fw.emit_term(&format!("br label %{l_done}"));
            self.fw.start_block(&l_done);
            let res = self.fw.fresh_reg("unb.res");
            self.fw.emit(&format!(
                "{res} = phi ptr [ {}, %{conv_end} ], [ {}, %{l_keep} ]",
                out.repr, val.repr
            ));
            return LlvmVal::new(LlvmType::Ptr, res);
        }
        if let IrType::Tuple(elems) = &**to_ty
            && !elems.is_empty()
        {
            let uniform_heap = elems.len() <= super::unboxed::MAX_UNBOXED_FIELDS;
            let needs_adapt = elems.iter().any(|e| self.type_needs_boundary_adapt(e, 0));
            let ftypes: Vec<LlvmType> = elems
                .iter()
                .map(|e| self.catalog.resolve_type(self.program, e))
                .collect();
            if (!uniform_heap && ftypes.iter().any(|&t| t != LlvmType::Ptr)) || needs_adapt {
                let guard_all_ptr = !uniform_heap && !needs_adapt;
                let (l_keep, l_done) = if guard_all_ptr {
                    let is_ap = self.emit_is_all_ptr_adt(&val);
                    let lc = self.fw.fresh_label("utup.conv");
                    let lk = self.fw.fresh_label("utup.keep");
                    let ld = self.fw.fresh_label("utup.done");
                    self.fw
                        .emit_term(&format!("br i1 {is_ap}, label %{lc}, label %{lk}"));
                    self.fw.start_block(&lk);
                    self.fw.emit_term(&format!("br label %{ld}"));
                    self.fw.start_block(&lc);
                    (Some(lk), Some(ld))
                } else {
                    (None, None)
                };
                let ptr_tys = vec![LlvmType::Ptr; ftypes.len()];
                let mut unboxed = Vec::with_capacity(ftypes.len());
                for (idx, (&fty, ety)) in ftypes.iter().zip(elems).enumerate() {
                    let raw = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        &val,
                        &ptr_tys,
                        idx,
                    );
                    let fv = if uniform_heap {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
                        if self.type_needs_boundary_adapt(ety, 0) {
                            let adapted = self.emit_unbox_boundary_field(raw, ety);
                            self.coerce(adapted, LlvmType::Ptr)
                        } else {
                            raw
                        }
                    } else if fty == LlvmType::Ptr {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
                        self.emit_unbox_boundary_field(raw, ety)
                    } else {
                        emit_unbox_value(
                            self.catalog,
                            self.mw,
                            self.rt,
                            &mut self.fw,
                            &raw,
                            fty,
                            false,
                        )
                    };
                    unboxed.push(fv);
                }
                let out = self.rt.emit_heap_aggregate(
                    self.mw,
                    &mut self.fw,
                    self.catalog,
                    TAG_ADT,
                    0,
                    &unboxed,
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                if let (Some(lk), Some(ld)) = (l_keep, l_done) {
                    let conv_end = self.fw.current_block.clone();
                    self.fw.emit_term(&format!("br label %{ld}"));
                    self.fw.start_block(&ld);
                    let res = self.fw.fresh_reg("utup.res");
                    self.fw.emit(&format!(
                        "{res} = phi ptr [ {}, %{conv_end} ], [ {}, %{lk} ]",
                        out.repr, val.repr
                    ));
                    return LlvmVal::new(LlvmType::Ptr, res);
                }
                return out;
            }
        }
        val
    }

    pub(super) fn emit_box_boundary_field(&mut self, val: LlvmVal, ty: &TypeRef) -> LlvmVal {
        if val.ty == LlvmType::Ptr && is_fun_ty(ty) {
            return self.emit_box_service_method(&val, ty);
        }
        self.emit_box_large_agg_if_needed(val, Some(ty))
    }

    pub(super) fn emit_unbox_boundary_field(&mut self, val: LlvmVal, ty: &TypeRef) -> LlvmVal {
        if val.ty == LlvmType::Ptr && is_fun_ty(ty) {
            return self.emit_unbox_boxed_closure_if_needed(val, ty);
        }
        self.emit_unbox_large_agg_if_needed(val, ty)
    }
}

pub(super) fn is_fun_ty(ty: &TypeRef) -> bool {
    let mut cur = ty;
    while let IrType::Forall { body, .. } = &**cur {
        cur = body;
    }
    matches!(&**cur, IrType::Fun { .. })
}
