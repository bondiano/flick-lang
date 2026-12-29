//! ADT constructor build/extract bridges and `Chunk` pack/unpack bridges
//! for the runtime `Schema` / `Codec` engine.

use std::mem;

use flick_ir::{Constructor, TypeRef};

use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_ADT;
use super::types::LlvmType;
use super::unboxed::{
    emit_box_value, emit_construct_unboxed, emit_extract_unboxed_field, emit_test_unboxed_tag,
    emit_unbox_value,
};

fn sanitize_sym(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "emits paired build_fn and extract_fn bridges matching exact ADT layout"
    )]
    pub(super) fn emit_ctor_schema_bridges(
        &mut self,
        ctor: &Constructor,
        tag: u32,
        is_enum: bool,
    ) -> (String, String) {
        let base = format!(
            "__flick_sc_{}_{}_{tag}",
            sanitize_sym(&ctor.module),
            sanitize_sym(&ctor.name)
        );
        let build_sym = format!("{base}_bld");
        let ext_sym = format!("{base}_ext");
        if !self.mw.emitted_helpers.insert(base) {
            return (build_sym, ext_sym);
        }
        let adt_ty = self.catalog.resolve_ctor_type(self.program, ctor, None);
        let field_refs = self.resolve_ctor_field_refs(ctor);
        let arity = field_refs.len();
        let heap_ftys: Vec<LlvmType> = self
            .registry
            .lookup(&ctor.module, &ctor.name)
            .map_or_else(|| vec![LlvmType::Ptr; arity], |i| i.field_types.clone());

        // 1. build_fn(ptr %args) -> ptr
        let saved_fw = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let mut vals = Vec::with_capacity(arity);
        let agg_expected = if let LlvmType::Agg(agg_id) = adt_ty {
            self.unboxed_ctor_expected_fields(agg_id, tag)
        } else {
            Vec::new()
        };
        for (i, fref) in field_refs.iter().enumerate() {
            let gep = self.fw.fresh_reg("sb.g");
            let raw = self.fw.fresh_reg("sb.r");
            self.fw.emit(&format!(
                "{gep} = getelementptr inbounds ptr, ptr %args, i32 {i}"
            ));
            self.fw.emit(&format!("{raw} = load ptr, ptr {gep}"));
            let want_ty = agg_expected
                .get(i)
                .copied()
                .or_else(|| heap_ftys.get(i).copied())
                .unwrap_or(LlvmType::Ptr);
            let v = if let Some(fr) = fref {
                let u = self.emit_unbox_large_agg_if_needed(LlvmVal::new(LlvmType::Ptr, raw), fr);
                self.coerce(u, want_ty)
            } else if want_ty == LlvmType::Ptr {
                LlvmVal::new(LlvmType::Ptr, raw)
            } else {
                emit_unbox_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &LlvmVal::new(LlvmType::Ptr, raw),
                    want_ty,
                    true,
                )
            };
            vals.push(v);
        }
        let built = if is_enum {
            emit_box_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &LlvmVal::new(LlvmType::I32, tag.to_string()),
            )
        } else if let LlvmType::Agg(agg_id) = adt_ty {
            let u = emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, tag, &vals);
            emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, &u)
        } else {
            self.rt
                .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, tag, &vals)
        };
        self.fw.emit_term(&format!("ret ptr {}", built.repr));
        let b_buf = mem::replace(&mut self.fw, saved_fw).into_body();
        self.mw.push_function(&format!(
            "define internal ptr @{build_sym}(ptr %args) {{\n{b_buf}}}"
        ));

        // 2. extract_fn(ptr %val, ptr %out) -> i1
        let saved_fw2 = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let val_p = LlvmVal::new(LlvmType::Ptr, "%val");
        let l_hit = self.fw.fresh_label("se.hit");
        let l_no = self.fw.fresh_label("se.no");
        if is_enum {
            let raw_t = emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &val_p,
                LlvmType::I32,
                false,
            );
            let cmp = self.fw.fresh_reg("se.c");
            self.fw
                .emit(&format!("{cmp} = icmp eq i32 {}, {tag}", raw_t.repr));
            self.fw
                .emit_term(&format!("br i1 {cmp}, label %{l_hit}, label %{l_no}"));
            self.fw.start_block(&l_hit);
            self.fw.emit_term("ret i1 true");
        } else if let LlvmType::Agg(agg_id) = adt_ty {
            let unb = emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &val_p,
                adt_ty,
                false,
            );
            let is_t = emit_test_unboxed_tag(self.catalog, &mut self.fw, &unb, agg_id, tag);
            self.fw.emit_term(&format!(
                "br i1 {}, label %{l_hit}, label %{l_no}",
                is_t.repr
            ));
            self.fw.start_block(&l_hit);
            for (i, fref) in field_refs.iter().enumerate() {
                let fv =
                    emit_extract_unboxed_field(self.catalog, &mut self.fw, &unb, agg_id, tag, i);
                let bf = self.emit_box_large_agg_if_needed(fv, fref.as_ref());
                let gep = self.fw.fresh_reg("se.g");
                self.fw.emit(&format!(
                    "{gep} = getelementptr inbounds ptr, ptr %out, i32 {i}"
                ));
                self.fw.emit(&format!("store ptr {}, ptr {gep}", bf.repr));
            }
            self.fw.emit_term("ret i1 true");
        } else {
            let t = self.rt.emit_load_ctor_tag(&mut self.fw, &val_p);
            let cmp = self.fw.fresh_reg("se.c");
            self.fw
                .emit(&format!("{cmp} = icmp eq i32 {}, {tag}", t.repr));
            self.fw
                .emit_term(&format!("br i1 {cmp}, label %{l_hit}, label %{l_no}"));
            self.fw.start_block(&l_hit);
            for (i, fref) in field_refs.iter().enumerate() {
                let fv = self.rt.emit_load_aggregate_field(
                    &mut self.fw,
                    self.catalog,
                    &val_p,
                    &heap_ftys,
                    i,
                );
                if self.catalog.is_managed(fv.ty) {
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &fv);
                }
                let bf = self.emit_box_large_agg_if_needed(fv, fref.as_ref());
                let gep = self.fw.fresh_reg("se.g");
                self.fw.emit(&format!(
                    "{gep} = getelementptr inbounds ptr, ptr %out, i32 {i}"
                ));
                self.fw.emit(&format!("store ptr {}, ptr {gep}", bf.repr));
            }
            self.fw.emit_term("ret i1 true");
        }
        self.fw.start_block(&l_no);
        self.fw.emit_term("ret i1 false");
        let e_buf = mem::replace(&mut self.fw, saved_fw2).into_body();
        self.mw.push_function(&format!(
            "define internal i1 @{ext_sym}(ptr %val, ptr %out) {{\n{e_buf}}}"
        ));
        (build_sym, ext_sym)
    }

    fn resolve_ctor_field_refs(&self, ctor: &Constructor) -> Vec<Option<TypeRef>> {
        if !ctor.fields.is_empty() {
            return ctor.fields.iter().cloned().map(Some).collect();
        }
        let Some(decl) = self
            .catalog
            .index
            .find_type_decl(self.program, &ctor.module, &ctor.ty)
        else {
            return Vec::new();
        };
        let Some(cdecl) = decl.constructors.iter().find(|c| c.name == ctor.name) else {
            return Vec::new();
        };
        let subst = super::unboxed_util::build_subst(&decl.params, &ctor.type_args);
        cdecl
            .fields
            .iter()
            .map(|f| Some(super::unboxed_util::subst_full(f, &subst)))
            .collect()
    }

    #[expect(
        clippy::too_many_lines,
        reason = "emits ChunkTree <-> List pack/unpack helpers"
    )]
    pub(super) fn emit_chunk_pack_fns(&mut self, elem_ref: Option<&TypeRef>) -> (String, String) {
        let to_sym = "__flick_chunk_to_list".to_owned();
        if self.mw.emitted_helpers.insert(to_sym.clone()) {
            self.rt.require_array(self.mw);
            let branch_ftys = self.registry.lookup("Chunk.Tree", "Branch").map_or_else(
                || {
                    vec![
                        LlvmType::I32,
                        LlvmType::I32,
                        LlvmType::I32,
                        LlvmType::Ptr,
                        LlvmType::Ptr,
                    ]
                },
                |i| i.field_types.clone(),
            );
            let node_sym = "__flick_chunk_node_to_list";
            let saved_fw = mem::take(&mut self.fw);
            self.fw.start_block("entry");
            let nd = LlvmVal::new(LlvmType::Ptr, "%nd");
            let t = self.rt.emit_load_ctor_tag(&mut self.fw, &nd);
            let is_leaf = self.fw.fresh_reg("ck.il");
            self.fw
                .emit(&format!("{is_leaf} = icmp eq i32 {}, 0", t.repr));
            let l_leaf = self.fw.fresh_label("ck.leaf");
            let l_br = self.fw.fresh_label("ck.br");
            self.fw
                .emit_term(&format!("br i1 {is_leaf}, label %{l_leaf}, label %{l_br}"));
            self.fw.start_block(&l_leaf);
            let xs = self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                &nd,
                &[LlvmType::Ptr],
                0,
            );
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
            self.fw.emit_term(&format!("ret ptr {}", xs.repr));
            self.fw.start_block(&l_br);
            let ln =
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, &nd, &branch_ftys, 3);
            let rn =
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, &nd, &branch_ftys, 4);
            let ll = self.fw.fresh_reg("ck.ll");
            let rl = self.fw.fresh_reg("ck.rl");
            let cat = self.fw.fresh_reg("ck.cat");
            self.fw
                .emit(&format!("{ll} = call ptr @{node_sym}(ptr {})", ln.repr));
            self.fw
                .emit(&format!("{rl} = call ptr @{node_sym}(ptr {})", rn.repr));
            self.fw.emit(&format!(
                "{cat} = call ptr @flick_array_concat(ptr {ll}, ptr {rl})"
            ));
            emit_release_val(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &LlvmVal::new(LlvmType::Ptr, ll),
            );
            emit_release_val(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &LlvmVal::new(LlvmType::Ptr, rl),
            );
            self.fw.emit_term(&format!("ret ptr {cat}"));
            let n_buf = mem::replace(&mut self.fw, saved_fw).into_body();
            self.mw.push_function(&format!(
                "define internal ptr @{node_sym}(ptr %nd) {{\n{n_buf}}}"
            ));

            let saved2 = mem::take(&mut self.fw);
            self.fw.start_block("entry");
            let ch = LlvmVal::new(LlvmType::Ptr, "%ch");
            let inner = self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                &ch,
                &[LlvmType::Ptr],
                0,
            );
            let res = self.fw.fresh_reg("ck.out");
            self.fw
                .emit(&format!("{res} = call ptr @{node_sym}(ptr {})", inner.repr));
            self.fw.emit_term(&format!("ret ptr {res}"));
            let t_buf = mem::replace(&mut self.fw, saved2).into_body();
            self.mw.push_function(&format!(
                "define internal ptr @{to_sym}(ptr %ch) {{\n{t_buf}}}"
            ));
        }
        let from_sym = self.fresh_tramp_name("ck_from", "<schema:ck_from>");
        let saved3 = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let raw_xs = LlvmVal::new(LlvmType::Ptr, "%xs");
        let xs = if let Some(er) = elem_ref {
            self.emit_unbox_list_if_needed(raw_xs, er)
        } else {
            raw_xs
        };
        let leaf =
            self.rt
                .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, 0, &[xs]);
        let chunk =
            self.rt
                .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, 0, &[leaf]);
        self.fw.emit_term(&format!("ret ptr {}", chunk.repr));
        let f_buf = mem::replace(&mut self.fw, saved3).into_body();
        self.mw.push_function(&format!(
            "define internal ptr @{from_sym}(ptr %xs) {{\n{f_buf}}}"
        ));
        (from_sym, to_sym)
    }
}
