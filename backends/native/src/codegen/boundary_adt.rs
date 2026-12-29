//! Boundary boxing and unboxing for `Option` and higher-kinded single-constructor
//! ADTs containing function fields (e.g. `ReaderT`, `StateT`, `ComposeT`).

use std::collections::BTreeSet;
use std::ptr;

use flick_ir::{IrType, TypeRef};

use super::boundary_box::is_fun_ty;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::record_dict::resolve_record_shape;
use super::runtime_calls::TAG_ADT;
use super::types::LlvmType;
use super::unboxed::{
    AggKind, emit_construct_unboxed, emit_extract_unboxed_field, emit_unbox_value,
};
use super::unboxed_util::{build_subst, normalize_type_app, subst_full};

impl FnLower<'_> {
    pub(super) fn resolve_single_ctor_fields(&self, ty: &TypeRef) -> Option<Vec<TypeRef>> {
        let norm = normalize_type_app(ty);
        let IrType::Named { module, name, args } = &*norm else {
            return None;
        };
        let decl = self
            .catalog
            .index
            .find_type_decl(self.program, module, name)?;
        if let Some(alias) = &decl.alias {
            let subst = build_subst(&decl.params, args);
            let inst = subst_full(alias, &subst);
            return self.resolve_single_ctor_fields(&inst);
        }
        if decl.constructors.len() != 1 || decl.constructors[0].fields.is_empty() {
            return None;
        }
        let subst = build_subst(&decl.params, args);
        Some(
            decl.constructors[0]
                .fields
                .iter()
                .map(|f| subst_full(f, &subst))
                .collect(),
        )
    }

    pub(super) fn type_needs_boundary_adapt(&mut self, ty: &TypeRef, depth: u8) -> bool {
        self.type_needs_adapt_vis(ty, depth, false, &mut BTreeSet::new())
    }

    fn type_needs_adapt_vis(
        &mut self,
        ty: &TypeRef,
        depth: u8,
        fun_only: bool,
        vis: &mut BTreeSet<String>,
    ) -> bool {
        if depth > 6 {
            return false;
        }
        let cache_key = vis
            .is_empty()
            .then(|| (ptr::from_ref::<IrType>(&**ty) as usize, fun_only));
        if let Some(ck) = cache_key
            && let Some(&(_, cached)) = self.catalog.adapt_cache.get(&ck)
        {
            return cached;
        }
        let res = self.type_needs_adapt_uncached(ty, depth, fun_only, vis);
        if let Some(ck) = cache_key {
            self.catalog.adapt_cache.insert(ck, (ty.clone(), res));
        }
        res
    }

    fn type_needs_adapt_uncached(
        &mut self,
        ty: &TypeRef,
        depth: u8,
        fun_only: bool,
        vis: &mut BTreeSet<String>,
    ) -> bool {
        let norm = normalize_type_app(ty);
        if is_fun_ty(&norm) {
            return Self::peel_one_fun(&norm).is_some_and(|(dp, dr)| {
                self.catalog.resolve_type(self.program, &dp) != LlvmType::Ptr
                    || self.catalog.resolve_type(self.program, &dr) != LlvmType::Ptr
                    || self.type_needs_adapt_vis(&dp, depth + 1, fun_only, vis)
                    || self.type_needs_adapt_vis(&dr, depth + 1, fun_only, vis)
            });
        }
        if let Some(fields) = self.resolve_single_ctor_fields(&norm) {
            let key = match &*norm {
                IrType::Named { module, name, .. } => Some(format!("{module}.{name}")),
                _ => None,
            };
            if let Some(ref k) = key
                && !vis.insert(k.clone())
            {
                return false;
            }
            let res = fields
                .iter()
                .any(|f| self.type_needs_adapt_vis(f, depth + 1, fun_only, vis));
            if let Some(ref k) = key {
                vis.remove(k);
            }
            return res;
        }
        if let Some(ctors) = self.resolve_multi_ctor_fields(&norm) {
            let key = match &*norm {
                IrType::Named { module, name, .. } => Some(format!("{module}.{name}")),
                _ => None,
            };
            if let Some(ref k) = key
                && !vis.insert(k.clone())
            {
                return false;
            }
            let res = ctors.iter().any(|(_, fs)| {
                fs.iter()
                    .any(|f| self.type_needs_adapt_vis(f, depth + 1, fun_only, vis))
            });
            if let Some(ref k) = key {
                vis.remove(k);
            }
            return res;
        }
        if let IrType::Tuple(elems) = &*norm {
            if !fun_only
                && elems.len() > super::unboxed::MAX_UNBOXED_FIELDS
                && elems
                    .iter()
                    .any(|e| self.catalog.resolve_type(self.program, e) != LlvmType::Ptr)
            {
                return true;
            }
            return elems
                .iter()
                .any(|e| self.type_needs_adapt_vis(e, depth + 1, fun_only, vis));
        }
        !fun_only
            && resolve_record_shape(self.program, &self.catalog.index, Some(&norm)).is_some_and(
                |(fs, open)| {
                    !open
                        && !fs.is_empty()
                        && !self.catalog.resolve_type(self.program, &norm).is_agg()
                },
            )
    }

    pub(super) fn try_box_tuple_boundary(
        &mut self,
        val: &LlvmVal,
        ty: &TypeRef,
        depth: u8,
    ) -> Option<LlvmVal> {
        if depth > 6 {
            return None;
        }
        let LlvmType::Agg(agg_id) = val.ty else {
            return None;
        };
        if !matches!(self.catalog.get(agg_id).kind, AggKind::Product) {
            return None;
        }
        let norm = normalize_type_app(ty);
        let IrType::Tuple(elems) = &*norm else {
            return None;
        };
        if elems.len() != self.catalog.get(agg_id).fields.len()
            || !elems
                .iter()
                .any(|e| self.type_needs_boundary_adapt(e, depth + 1))
        {
            return None;
        }
        let mut boxed = Vec::with_capacity(elems.len());
        for (i, ety) in elems.iter().enumerate() {
            let raw = emit_extract_unboxed_field(self.catalog, &mut self.fw, val, agg_id, 0, i);
            boxed.push(self.emit_box_boundary_field(raw, ety));
        }
        Some(
            self.rt
                .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, 0, &boxed),
        )
    }

    pub(super) fn try_unbox_tuple_boundary(
        &mut self,
        val: &LlvmVal,
        ty: &TypeRef,
        target: LlvmType,
        depth: u8,
    ) -> Option<LlvmVal> {
        if depth > 6 || val.ty != LlvmType::Ptr {
            return None;
        }
        let LlvmType::Agg(agg_id) = target else {
            return None;
        };
        if !matches!(self.catalog.get(agg_id).kind, AggKind::Product) {
            return None;
        }
        let norm = normalize_type_app(ty);
        let IrType::Tuple(elems) = &*norm else {
            return None;
        };
        let expected = self.catalog.get(agg_id).fields.clone();
        if elems.len() != expected.len()
            || !elems
                .iter()
                .any(|e| self.type_needs_boundary_adapt(e, depth + 1))
        {
            return None;
        }
        let ptr_tys = vec![LlvmType::Ptr; elems.len()];
        let mut unboxed = Vec::with_capacity(elems.len());
        for (i, (ety, fty)) in elems.iter().zip(expected).enumerate() {
            let raw =
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, val, &ptr_tys, i);
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
            let fv = self.emit_unbox_boundary_field(raw, ety);
            unboxed.push(self.coerce(fv, fty));
        }
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
        Some(emit_construct_unboxed(
            self.catalog,
            &mut self.fw,
            agg_id,
            0,
            &unboxed,
        ))
    }

    pub(super) fn try_box_option_boundary(
        &mut self,
        val: &LlvmVal,
        ty: &TypeRef,
        depth: u8,
    ) -> Option<LlvmVal> {
        if depth > 6 {
            return None;
        }
        let LlvmType::Agg(agg_id) = val.ty else {
            return None;
        };
        let AggKind::OptionTag {
            nullary_tag,
            payload_tag,
            payload_ty,
        } = self.catalog.get(agg_id).kind
        else {
            return None;
        };
        let norm = normalize_type_app(ty);
        let IrType::Named { args, .. } = &*norm else {
            return None;
        };
        let inner_ty = args.first()?;
        if !self.type_needs_boundary_adapt(inner_ty, depth + 1) {
            return None;
        }
        let agg_name = val.ty.ir_name();
        let slot = self.fw.fresh_reg("bopt.s");
        self.fw.emit_alloca(&slot, "ptr");
        let flag = self.fw.fresh_reg("bflag");
        self.fw
            .emit(&format!("{flag} = extractvalue {agg_name} {}, 0", val.repr));
        let l_some = self.fw.fresh_label("bopt.some");
        let l_none = self.fw.fresh_label("bopt.none");
        let l_end = self.fw.fresh_label("bopt.end");
        self.fw
            .emit_term(&format!("br i1 {flag}, label %{l_some}, label %{l_none}"));
        self.fw.start_block(&l_none);
        let z = self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            nullary_tag,
            &[],
        );
        self.fw.emit(&format!("store ptr {}, ptr {slot}", z.repr));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_some);
        let payload = self.fw.fresh_reg("bpay");
        self.fw.emit(&format!(
            "{payload} = extractvalue {agg_name} {}, 1",
            val.repr
        ));
        let bpay = self.emit_box_boundary_field(LlvmVal::new(payload_ty, payload), inner_ty);
        let obj = self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            payload_tag,
            &[bpay],
        );
        self.fw.emit(&format!("store ptr {}, ptr {slot}", obj.repr));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let out = self.fw.fresh_reg("bopt.r");
        self.fw.emit(&format!("{out} = load ptr, ptr {slot}"));
        Some(LlvmVal::new(LlvmType::Ptr, out))
    }

    pub(super) fn try_unbox_option_boundary(
        &mut self,
        val: &LlvmVal,
        ty: &TypeRef,
        target: LlvmType,
        depth: u8,
    ) -> Option<LlvmVal> {
        if depth > 6 || val.ty != LlvmType::Ptr {
            return None;
        }
        let LlvmType::Agg(agg_id) = target else {
            return None;
        };
        let AggKind::OptionTag {
            nullary_tag,
            payload_tag,
            payload_ty,
        } = self.catalog.get(agg_id).kind
        else {
            return None;
        };
        let norm = normalize_type_app(ty);
        let IrType::Named { args, .. } = &*norm else {
            return None;
        };
        let inner_ty = args.first()?;
        if !self.type_needs_boundary_adapt(inner_ty, depth + 1) {
            return None;
        }
        let agg_name = target.ir_name();
        let slot = self.fw.fresh_reg("uopt.s");
        self.fw.emit_alloca(&slot, &agg_name);
        let tag = self.rt.emit_load_ctor_tag(&mut self.fw, val);
        let is_some = self.fw.fresh_reg("uopt.is");
        self.fw.emit(&format!(
            "{is_some} = icmp eq i32 {}, {payload_tag}",
            tag.repr
        ));
        let l_some = self.fw.fresh_label("uopt.some");
        let l_none = self.fw.fresh_label("uopt.none");
        let l_end = self.fw.fresh_label("uopt.end");
        self.fw.emit_term(&format!(
            "br i1 {is_some}, label %{l_some}, label %{l_none}"
        ));
        self.fw.start_block(&l_none);
        let none_v = emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, nullary_tag, &[]);
        self.fw
            .emit(&format!("store {agg_name} {}, ptr {slot}", none_v.repr));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_some);
        let raw =
            self.rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, val, &[LlvmType::Ptr], 0);
        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
        let unboxed = self.emit_unbox_boundary_field(raw, inner_ty);
        let coerced = if unboxed.ty == payload_ty {
            unboxed
        } else if unboxed.ty == LlvmType::Ptr {
            emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &unboxed,
                payload_ty,
                true,
            )
        } else {
            self.coerce(unboxed, payload_ty)
        };
        let some_v =
            emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, payload_tag, &[coerced]);
        self.fw
            .emit(&format!("store {agg_name} {}, ptr {slot}", some_v.repr));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
        let out = self.fw.fresh_reg("uopt.r");
        self.fw
            .emit(&format!("{out} = load {agg_name}, ptr {slot}"));
        Some(LlvmVal::new(target, out))
    }

    fn single_ctor_heap_info(&self, ty: &TypeRef) -> Option<(u32, Vec<LlvmType>)> {
        let norm = normalize_type_app(ty);
        let IrType::Named { module, name, args } = &*norm else {
            return None;
        };
        let decl = self
            .catalog
            .index
            .find_type_decl(self.program, module, name)?;
        if let Some(alias) = &decl.alias {
            let subst = build_subst(&decl.params, args);
            let inst = subst_full(alias, &subst);
            return self.single_ctor_heap_info(&inst);
        }
        if decl.constructors.len() != 1 {
            return None;
        }
        let info = self.registry.lookup(module, &decl.constructors[0].name)?;
        Some((info.tag, info.field_types.clone()))
    }

    pub(super) fn try_box_single_ctor_adt(
        &mut self,
        val: &LlvmVal,
        ty: &TypeRef,
        depth: u8,
    ) -> Option<LlvmVal> {
        if depth > 6 {
            return None;
        }
        let fields = self.resolve_single_ctor_fields(ty)?;
        if !fields
            .iter()
            .any(|f| self.type_needs_boundary_adapt(f, depth + 1))
        {
            return None;
        }
        let heap_info = self.single_ctor_heap_info(ty);
        let ctor_tag = heap_info.as_ref().map_or(0, |(t, _)| *t);
        let mut boxed_fields = Vec::with_capacity(fields.len());
        match val.ty {
            LlvmType::Agg(agg_id) if matches!(self.catalog.get(agg_id).kind, AggKind::Product) => {
                for (i, fty) in fields.iter().enumerate() {
                    let raw =
                        emit_extract_unboxed_field(self.catalog, &mut self.fw, val, agg_id, 0, i);
                    boxed_fields.push(self.emit_box_boundary_field(raw, fty));
                }
            }
            LlvmType::Ptr if self.is_fallback_abi() => return None,
            LlvmType::Ptr => {
                // Heap-boxed `Agg` and polymorphic `TAG_ADT` values store `info.field_types`
                // (uniformly boxed `Ptr`s for all polymorphic ADTs such as `MapTrie`/`SetTrie`).
                let is_boxed_agg = self.catalog.resolve_type(self.program, ty).is_agg();
                if is_boxed_agg
                    && !fields.iter().any(|f| {
                        self.type_needs_adapt_vis(f, depth + 1, true, &mut BTreeSet::new())
                    })
                {
                    return None;
                }
                let ftys: Vec<LlvmType> = if is_boxed_agg {
                    vec![LlvmType::Ptr; fields.len()]
                } else {
                    heap_info.map_or_else(|| vec![LlvmType::Ptr; fields.len()], |(_, fs)| fs)
                };
                for (i, fty) in fields.iter().enumerate() {
                    let raw = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        val,
                        &ftys,
                        i,
                    );
                    if self.catalog.is_managed(raw.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
                    }
                    boxed_fields.push(self.emit_box_boundary_field(raw, fty));
                }
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
            }
            _ => return None,
        }
        Some(self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            ctor_tag,
            &boxed_fields,
        ))
    }

    pub(super) fn try_unbox_single_ctor_adt(
        &mut self,
        val: &LlvmVal,
        ty: &TypeRef,
        target: LlvmType,
        depth: u8,
    ) -> Option<LlvmVal> {
        if depth > 6 || val.ty != LlvmType::Ptr {
            return None;
        }
        let fields = self.resolve_single_ctor_fields(ty)?;
        if !fields
            .iter()
            .any(|f| self.type_needs_boundary_adapt(f, depth + 1))
        {
            return None;
        }
        let ptr_tys = vec![LlvmType::Ptr; fields.len()];
        if let LlvmType::Agg(agg_id) = target {
            let expected = self.catalog.get(agg_id).fields.clone();
            let mut unboxed_fields = Vec::with_capacity(fields.len());
            for (i, (fty, exp_ty)) in fields.iter().zip(expected).enumerate() {
                let raw =
                    self.rt
                        .emit_load_aggregate_field(&mut self.fw, self.catalog, val, &ptr_tys, i);
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
                let field_val = self.emit_unbox_boundary_field(raw, fty);
                unboxed_fields.push(self.coerce(field_val, exp_ty));
            }
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
            return Some(emit_construct_unboxed(
                self.catalog,
                &mut self.fw,
                agg_id,
                0,
                &unboxed_fields,
            ));
        }
        let (ctor_tag, heap_tys) = self
            .single_ctor_heap_info(ty)
            .unwrap_or_else(|| (0, vec![LlvmType::Ptr; fields.len()]));
        let mut unboxed_fields = Vec::with_capacity(fields.len());
        for (i, (fty, &slot_ty)) in fields.iter().zip(&heap_tys).enumerate() {
            let raw =
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, val, &ptr_tys, i);
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
            let field_val =
                if slot_ty == LlvmType::Ptr && !self.type_needs_boundary_adapt(fty, depth + 1) {
                    raw
                } else {
                    let u = self.emit_unbox_boundary_field(raw, fty);
                    self.coerce(u, slot_ty)
                };
            unboxed_fields.push(field_val);
        }
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
        Some(self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            ctor_tag,
            &unboxed_fields,
        ))
    }
}
