//! Typed HAMT key hash and equality comparator emission for composite (`Agg`)
//! and `BigInt` `HashMap` / `HashSet` keys on `flick/native`.

use flick_ir::TypeRef;

use super::expr::FnLower;
use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::RuntimeEmitter;
use super::types::{AggId, LlvmType};
use super::unboxed::{AggKind, UnboxedCatalog, emit_unbox_value, emit_unboxed_eq};

impl FnLower<'_> {
    /// Emits and caches typed `@__flick_hkey_hash_*` and `@__flick_hkey_eq_*`
    /// C-ABI callback functions for HAMT keys that are unboxed aggregates (`Agg`)
    /// or `BigInt` pointers (scalars and UTF-16 strings use the default fast path).
    pub(super) fn maybe_emit_hamt_key_fns(
        &mut self,
        key_ty: LlvmType,
        key_ir: Option<&TypeRef>,
    ) -> Option<(String, String)> {
        if let LlvmType::Agg(agg_id) = key_ty {
            return Some(self.ensure_agg_hamt_key_fns(agg_id));
        }
        if key_ty == LlvmType::Ptr && self.is_bigint_type(key_ir) {
            return Some(self.ensure_bigint_hamt_key_fns());
        }
        None
    }

    fn ensure_bigint_hamt_key_fns(&mut self) -> (String, String) {
        self.rt.require_bigint(self.mw);
        let hname = "__flick_hkey_hash_bi".to_owned();
        let ename = "__flick_hkey_eq_bi".to_owned();
        if self.mw.utf8_pool.contains_key(b"__hkey_bi".as_slice()) {
            return (hname, ename);
        }
        self.mw
            .utf8_pool
            .insert(b"__hkey_bi".to_vec(), hname.clone());
        self.mw.push_function(&format!(
            "define internal i32 @{hname}(i64 %bits) nounwind {{\nentry:\n  %p = inttoptr i64 %bits to ptr\n  %h = call i32 @flick_bigint_hash(ptr %p)\n  ret i32 %h\n}}"
        ));
        self.mw.push_function(&format!(
            "define internal i1 @{ename}(i64 %a, i64 %b) nounwind {{\nentry:\n  %pa = inttoptr i64 %a to ptr\n  %pb = inttoptr i64 %b to ptr\n  %eq = call i1 @flick_bigint_eq(ptr %pa, ptr %pb)\n  ret i1 %eq\n}}"
        ));
        (hname, ename)
    }

    fn ensure_agg_hamt_key_fns(&mut self, agg_id: AggId) -> (String, String) {
        let hname = format!("__flick_hkey_hash_agg_{}", agg_id.0);
        let ename = format!("__flick_hkey_eq_agg_{}", agg_id.0);
        let marker = format!("__hkey_agg_{}", agg_id.0);
        if self.mw.utf8_pool.contains_key(marker.as_bytes()) {
            return (hname, ename);
        }
        self.mw.utf8_pool.insert(marker.into_bytes(), hname.clone());

        let mut hfw = FuncWriter::new();
        hfw.start_block("entry");
        let p = hfw.fresh_reg("kp");
        hfw.emit(&format!("{p} = inttoptr i64 %bits to ptr"));
        let pval = LlvmVal::new(LlvmType::Ptr, p);
        let agg = emit_unbox_value(
            self.catalog,
            self.mw,
            self.rt,
            &mut hfw,
            &pval,
            LlvmType::Agg(agg_id),
            false,
        );
        let h = emit_agg_structural_hash(self.catalog, self.mw, self.rt, &mut hfw, &agg, agg_id);
        emit_release_val(self.catalog, self.mw, self.rt, &mut hfw, &agg);
        hfw.emit_term(&format!("ret i32 {}", h.repr));
        self.mw.push_function(&format!(
            "define internal i32 @{hname}(i64 %bits) nounwind {{\n{}}}",
            hfw.buf
        ));

        let mut efw = FuncWriter::new();
        efw.start_block("entry");
        let pa = efw.fresh_reg("ka");
        let pb = efw.fresh_reg("kb");
        efw.emit(&format!("{pa} = inttoptr i64 %a to ptr"));
        efw.emit(&format!("{pb} = inttoptr i64 %b to ptr"));
        let va = emit_unbox_value(
            self.catalog,
            self.mw,
            self.rt,
            &mut efw,
            &LlvmVal::new(LlvmType::Ptr, pa),
            LlvmType::Agg(agg_id),
            false,
        );
        let vb = emit_unbox_value(
            self.catalog,
            self.mw,
            self.rt,
            &mut efw,
            &LlvmVal::new(LlvmType::Ptr, pb),
            LlvmType::Agg(agg_id),
            false,
        );
        let eq = emit_unboxed_eq(self.catalog, self.mw, self.rt, &mut efw, &va, &vb, false);
        emit_release_val(self.catalog, self.mw, self.rt, &mut efw, &vb);
        emit_release_val(self.catalog, self.mw, self.rt, &mut efw, &va);
        efw.emit_term(&format!("ret i1 {}", eq.repr));
        self.mw.push_function(&format!(
            "define internal i1 @{ename}(i64 %a, i64 %b) nounwind {{\n{}}}",
            efw.buf
        ));
        (hname, ename)
    }
}

fn emit_agg_structural_hash(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    agg: &LlvmVal,
    agg_id: AggId,
) -> LlvmVal {
    let layout = catalog.get(agg_id).clone();
    let mut h = LlvmVal::new(LlvmType::I32, "11");
    for (idx, &fty) in layout.fields.iter().enumerate() {
        let ext = fw.fresh_reg("ah.f");
        fw.emit(&format!(
            "{ext} = extractvalue {} {}, {idx}",
            agg.ty.ir_name(),
            agg.repr
        ));
        let fh = emit_val_hash_i32(catalog, mw, rt, fw, &LlvmVal::new(fty, ext));
        let mul = fw.fresh_reg("ah.m");
        let add = fw.fresh_reg("ah.a");
        fw.emit(&format!("{mul} = mul i32 {}, 31", h.repr));
        fw.emit(&format!("{add} = add i32 {mul}, {}", fh.repr));
        h = LlvmVal::new(LlvmType::I32, add);
    }
    let _ = matches!(layout.kind, AggKind::Product);
    h
}

fn emit_val_hash_i32(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    val: &LlvmVal,
) -> LlvmVal {
    match val.ty {
        LlvmType::I32 => val.clone(),
        LlvmType::I1 | LlvmType::I8 | LlvmType::I16 => {
            let r = fw.fresh_reg("vh.z");
            fw.emit(&format!(
                "{r} = zext {} {} to i32",
                val.ty.ir_name(),
                val.repr
            ));
            LlvmVal::new(LlvmType::I32, r)
        }
        LlvmType::I64 => {
            let hi = fw.fresh_reg("vh.hi");
            let x = fw.fresh_reg("vh.x");
            let t = fw.fresh_reg("vh.t");
            fw.emit(&format!("{hi} = lshr i64 {}, 32", val.repr));
            fw.emit(&format!("{x} = xor i64 {}, {hi}", val.repr));
            fw.emit(&format!("{t} = trunc i64 {x} to i32"));
            LlvmVal::new(LlvmType::I32, t)
        }
        LlvmType::F32 => {
            let r = fw.fresh_reg("vh.f32");
            fw.emit(&format!("{r} = bitcast float {} to i32", val.repr));
            LlvmVal::new(LlvmType::I32, r)
        }
        LlvmType::F64 => {
            let b = fw.fresh_reg("vh.f64");
            let hi = fw.fresh_reg("vh.hi");
            let x = fw.fresh_reg("vh.x");
            let t = fw.fresh_reg("vh.t");
            fw.emit(&format!("{b} = bitcast double {} to i64", val.repr));
            fw.emit(&format!("{hi} = lshr i64 {b}, 32"));
            fw.emit(&format!("{x} = xor i64 {b}, {hi}"));
            fw.emit(&format!("{t} = trunc i64 {x} to i32"));
            LlvmVal::new(LlvmType::I32, t)
        }
        LlvmType::Agg(sub_id) => emit_agg_structural_hash(catalog, mw, rt, fw, val, sub_id),
        LlvmType::Ptr => {
            rt.require_utf16(mw);
            mw.declare_extern(
                "flick_utf16_hash",
                "declare i64 @flick_utf16_hash(ptr nocapture readonly) nounwind willreturn",
            );
            let is_null = fw.fresh_reg("vh.nl");
            let lbl_nn = fw.fresh_label("vh.nn");
            let lbl_str = fw.fresh_label("vh.str");
            let lbl_raw = fw.fresh_label("vh.raw");
            let lbl_end = fw.fresh_label("vh.end");
            fw.emit(&format!("{is_null} = icmp eq ptr {}, null", val.repr));
            fw.emit_term(&format!(
                "br i1 {is_null}, label %{lbl_end}, label %{lbl_nn}"
            ));
            let nl_blk = fw.current_block.clone();
            fw.start_block(&lbl_nn);
            let tag_ptr = fw.fresh_reg("vh.tp");
            let tag = fw.fresh_reg("vh.tg");
            let is_str = fw.fresh_reg("vh.is");
            fw.emit(&format!(
                "{tag_ptr} = getelementptr inbounds %flick_header, ptr {}, i32 0, i32 1",
                val.repr
            ));
            fw.emit(&format!("{tag} = load i16, ptr {tag_ptr}"));
            fw.emit(&format!("{is_str} = icmp eq i16 {tag}, 2"));
            fw.emit_term(&format!(
                "br i1 {is_str}, label %{lbl_str}, label %{lbl_raw}"
            ));
            fw.start_block(&lbl_str);
            let sh64 = fw.fresh_reg("vh.sh64");
            let sh32 = fw.fresh_reg("vh.sh32");
            fw.emit(&format!(
                "{sh64} = call i64 @flick_utf16_hash(ptr {})",
                val.repr
            ));
            fw.emit(&format!("{sh32} = trunc i64 {sh64} to i32"));
            let str_blk = fw.current_block.clone();
            fw.emit_term(&format!("br label %{lbl_end}"));
            fw.start_block(&lbl_raw);
            let p64 = fw.fresh_reg("vh.p64");
            let p32 = fw.fresh_reg("vh.p32");
            fw.emit(&format!("{p64} = ptrtoint ptr {} to i64", val.repr));
            fw.emit(&format!("{p32} = trunc i64 {p64} to i32"));
            let raw_blk = fw.current_block.clone();
            fw.emit_term(&format!("br label %{lbl_end}"));
            fw.start_block(&lbl_end);
            let res = fw.fresh_reg("vh.res");
            fw.emit(&format!(
                "{res} = phi i32 [ 0, %{nl_blk} ], [ {sh32}, %{str_blk} ], [ {p32}, %{raw_blk} ]"
            ));
            LlvmVal::new(LlvmType::I32, res)
        }
    }
}
