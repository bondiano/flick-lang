//! Boundary boxing and unboxing for multi-constructor unboxed ADTs (e.g. `Result`,
//! `Either`) and small unboxed records whose fields contain types requiring boundary
//! adaptation (large `> 4`-field records/tuples, function fields, nested ADTs).

use flick_ir::{IrType, TypeRef};

use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::record_dict::resolve_record_shape;
use super::runtime_calls::TAG_ADT;
use super::types::LlvmType;
use super::unboxed::{AggKind, emit_construct_unboxed, emit_extract_unboxed_field};
use super::unboxed_box::emit_static_nullary_adt;
use super::unboxed_util::{build_subst, normalize_type_app, subst_full};

impl FnLower<'_> {
    /// Resolves `(ctor_tag, substituted_field_types)` for every constructor of a
    /// named nominal ADT (following type aliases).
    pub(super) fn resolve_multi_ctor_fields(
        &self,
        ty: &TypeRef,
    ) -> Option<Vec<(u32, Vec<TypeRef>)>> {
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
            return self.resolve_multi_ctor_fields(&inst);
        }
        if decl.constructors.len() < 2 {
            return None;
        }
        let subst = build_subst(&decl.params, args);
        let mut out = Vec::with_capacity(decl.constructors.len());
        for ctor in &decl.constructors {
            let tag = self.registry.lookup(module, &ctor.name)?.tag;
            let fields = ctor.fields.iter().map(|f| subst_full(f, &subst)).collect();
            out.push((tag, fields));
        }
        Some(out)
    }

    /// Boxes a `<= 4`-field unboxed record `Agg(Product)` into a `FLICK_TAG_DICT`
    /// while recursively adapting any nested fields that require boundary conversion.
    pub(super) fn try_box_record_boundary(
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
        let layout = self.catalog.get(agg_id);
        if !matches!(layout.kind, AggKind::Product) || layout.record_labels.is_none() {
            return None;
        }
        let (fields, false) = resolve_record_shape(self.program, &self.catalog.index, Some(ty))?
        else {
            return None;
        };
        if fields.len() != layout.fields.len()
            || !fields
                .iter()
                .any(|(_, fty)| self.type_needs_boundary_adapt(fty, depth + 1))
        {
            return None;
        }
        let mut pairs = Vec::with_capacity(fields.len());
        for (idx, (label, fty)) in fields.iter().enumerate() {
            let raw = emit_extract_unboxed_field(self.catalog, &mut self.fw, val, agg_id, 0, idx);
            let adapted = self.emit_box_boundary_field(raw, fty);
            pairs.push((label.clone(), adapted));
        }
        Some(self.emit_record_dict(&pairs))
    }

    /// Unboxes a `FLICK_TAG_DICT` into a `<= 4`-field unboxed record `Agg(Product)`
    /// while recursively unboxing any nested fields that require boundary adaptation.
    pub(super) fn try_unbox_record_boundary(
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
        let layout = self.catalog.get(agg_id);
        if !matches!(layout.kind, AggKind::Product) || layout.record_labels.is_none() {
            return None;
        }
        let expected = layout.fields.clone();
        let (fields, false) = resolve_record_shape(self.program, &self.catalog.index, Some(ty))?
        else {
            return None;
        };
        if fields.len() != expected.len()
            || !fields
                .iter()
                .any(|(_, fty)| self.type_needs_boundary_adapt(fty, depth + 1))
        {
            return None;
        }
        let mut unboxed = Vec::with_capacity(fields.len());
        for (idx, ((label, fty), exp_ty)) in fields.iter().zip(expected).enumerate() {
            let raw = self.emit_dict_record_get(val, label, idx, LlvmType::Ptr);
            let fv = self.emit_unbox_boundary_field(raw, fty);
            unboxed.push(self.coerce(fv, exp_ty));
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

    /// Boxes a multi-constructor `AggKind::TaggedUniform` ADT (e.g. `Result e a`)
    /// when any constructor field needs boundary adaptation (large records/tuples/closures).
    pub(super) fn try_box_multi_ctor_adt(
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
        if !matches!(self.catalog.get(agg_id).kind, AggKind::TaggedUniform { .. }) {
            return None;
        }
        let ctors = self.resolve_multi_ctor_fields(ty)?;
        if !ctors.iter().any(|(_, fs)| {
            fs.iter()
                .any(|f| self.type_needs_boundary_adapt(f, depth + 1))
        }) {
            return None;
        }
        let agg_name = val.ty.ir_name();
        let field_tys = self.catalog.get(agg_id).fields.clone();
        let slot = self.fw.fresh_reg("bmadt.s");
        self.fw.emit_alloca(&slot, "ptr");
        self.fw.emit(&format!("store ptr null, ptr {slot}"));
        let tag_reg = self.fw.fresh_reg("bmtag");
        self.fw.emit(&format!(
            "{tag_reg} = extractvalue {agg_name} {}, 0",
            val.repr
        ));
        let l_end = self.fw.fresh_label("bmadt.end");
        for (ctor_tag, frefs) in &ctors {
            let cmp = self.fw.fresh_reg("bmadt.c");
            let l_hit = self.fw.fresh_label("bmadt.hit");
            let l_nxt = self.fw.fresh_label("bmadt.nxt");
            self.fw
                .emit(&format!("{cmp} = icmp eq i32 {tag_reg}, {ctor_tag}"));
            self.fw
                .emit_term(&format!("br i1 {cmp}, label %{l_hit}, label %{l_nxt}"));
            self.fw.start_block(&l_hit);
            let obj = if frefs.is_empty() {
                emit_static_nullary_adt(self.mw, self.rt, *ctor_tag)
            } else {
                let mut boxed = Vec::with_capacity(frefs.len());
                for (idx, fref) in frefs.iter().enumerate() {
                    let fty = field_tys[idx + 1];
                    let reg = self.fw.fresh_reg("bmfld");
                    self.fw.emit(&format!(
                        "{reg} = extractvalue {agg_name} {}, {}",
                        val.repr,
                        idx + 1
                    ));
                    boxed.push(self.emit_box_boundary_field(LlvmVal::new(fty, reg), fref));
                }
                self.rt.emit_heap_aggregate(
                    self.mw,
                    &mut self.fw,
                    self.catalog,
                    TAG_ADT,
                    *ctor_tag,
                    &boxed,
                )
            };
            self.fw.emit(&format!("store ptr {}, ptr {slot}", obj.repr));
            self.fw.emit_term(&format!("br label %{l_end}"));
            self.fw.start_block(&l_nxt);
        }
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let out = self.fw.fresh_reg("bmadt.r");
        self.fw.emit(&format!("{out} = load ptr, ptr {slot}"));
        Some(LlvmVal::new(LlvmType::Ptr, out))
    }

    /// Unboxes a boxed `TAG_ADT` `Ptr` into a multi-constructor `AggKind::TaggedUniform`
    /// when any constructor field requires boundary adaptation.
    pub(super) fn try_unbox_multi_ctor_adt(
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
        if !matches!(self.catalog.get(agg_id).kind, AggKind::TaggedUniform { .. }) {
            return None;
        }
        let ctors = self.resolve_multi_ctor_fields(ty)?;
        if !ctors.iter().any(|(_, fs)| {
            fs.iter()
                .any(|f| self.type_needs_boundary_adapt(f, depth + 1))
        }) {
            return None;
        }
        let agg_name = target.ir_name();
        let field_tys = self.catalog.get(agg_id).fields.clone();
        let tag_reg = self.rt.emit_load_ctor_tag(&mut self.fw, val).repr;
        let slot = self.fw.fresh_reg("umadt.s");
        self.fw.emit_alloca(&slot, &agg_name);
        let init = self.fw.fresh_reg("umadt.z");
        self.fw.emit(&format!(
            "{init} = insertvalue {agg_name} zeroinitializer, i32 {tag_reg}, 0"
        ));
        self.fw
            .emit(&format!("store {agg_name} {init}, ptr {slot}"));
        let l_end = self.fw.fresh_label("umadt.end");
        for (ctor_tag, frefs) in &ctors {
            if frefs.is_empty() {
                continue;
            }
            let cmp = self.fw.fresh_reg("umadt.c");
            let l_hit = self.fw.fresh_label("umadt.hit");
            let l_nxt = self.fw.fresh_label("umadt.nxt");
            self.fw
                .emit(&format!("{cmp} = icmp eq i32 {tag_reg}, {ctor_tag}"));
            self.fw
                .emit_term(&format!("br i1 {cmp}, label %{l_hit}, label %{l_nxt}"));
            self.fw.start_block(&l_hit);
            let ptr_tys = vec![LlvmType::Ptr; frefs.len()];
            let mut cur = init.clone();
            for (idx, fref) in frefs.iter().enumerate() {
                let raw = self.rt.emit_load_aggregate_field(
                    &mut self.fw,
                    self.catalog,
                    val,
                    &ptr_tys,
                    idx,
                );
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
                let fv = self.emit_unbox_boundary_field(raw, fref);
                let coerced = self.coerce(fv, field_tys[idx + 1]);
                let next = self.fw.fresh_reg("umadt.i");
                self.fw.emit(&format!(
                    "{next} = insertvalue {agg_name} {cur}, {} {}, {}",
                    coerced.ty.ir_name(),
                    coerced.repr,
                    idx + 1
                ));
                cur = next;
            }
            self.fw.emit(&format!("store {agg_name} {cur}, ptr {slot}"));
            self.fw.emit_term(&format!("br label %{l_end}"));
            self.fw.start_block(&l_nxt);
        }
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let out = self.fw.fresh_reg("umadt.r");
        self.fw
            .emit(&format!("{out} = load {agg_name}, ptr {slot}"));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
        Some(LlvmVal::new(target, out))
    }

    pub(super) fn emit_is_all_ptr_adt(&mut self, val: &LlvmVal) -> String {
        let fp = self.fw.fresh_reg("ap.fp");
        let fv = self.fw.fresh_reg("ap.fv");
        let bit = self.fw.fresh_reg("ap.bit");
        let cmp = self.fw.fresh_reg("ap.is");
        self.fw.emit(&format!(
            "{fp} = getelementptr inbounds %flick_header, ptr {}, i32 0, i32 2",
            val.repr
        ));
        self.fw.emit(&format!("{fv} = load i16, ptr {fp}"));
        self.fw.emit(&format!("{bit} = and i16 {fv}, 64"));
        self.fw.emit(&format!("{cmp} = icmp ne i16 {bit}, 0"));
        cmp
    }
}
