//! Bulk & traversal `HashMap` kernel lowering (`reduce`, `from_list`,
//! `insert_many`, `remove_many`) over C99 CHAMP HAMT transients (`#2563`).

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::collections::{collection_elem_layout, collection_item_type};
use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::LlvmType;
use super::unboxed::emit_extract_unboxed_field;

impl FnLower<'_> {
    /// Lowers `flick:HashMap` bulk and traversal operations (`flickReduce`,
    /// `flickFromList`, `flickSetMany`, `flickRemoveMany`).
    pub(super) fn try_lower_hamt_ext_foreign(
        &mut self,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> Option<LlvmVal> {
        match fname {
            "flickReduce" if evaled.len() == 3 => {
                Some(self.lower_hamt_reduce(evaled, raw_args, ret_ty))
            }
            "flickFromList" if evaled.len() == 2 => {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                self.rt.require_collections(self.mw);
                let emp = self.fw.fresh_reg("hm.fle");
                self.fw
                    .emit(&format!("{emp} = call ptr @flick_hamt_empty_raw(i32 0)"));
                let base = LlvmVal::new(LlvmType::Ptr, emp);
                Some(self.lower_hamt_insert_many_loop(&evaled[1], raw_args[1], &base, ret_ty))
            }
            "flickSetMany" if evaled.len() == 2 => {
                Some(self.lower_hamt_insert_many_loop(&evaled[0], raw_args[0], &evaled[1], ret_ty))
            }
            "flickRemoveMany" if evaled.len() == 2 => {
                Some(self.lower_hamt_remove_many_loop(&evaled[0], raw_args[0], &evaled[1], ret_ty))
            }
            _ => None,
        }
    }

    fn lower_hamt_reduce(
        &mut self,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_collections(self.mw);
        self.mw.declare_extern(
            "flick_hamt_reduce_raw",
            "declare i64 @flick_hamt_reduce_raw(ptr nocapture readonly, i64, ptr, ptr) nounwind",
        );
        let acc_ty = ret_ty.map_or(evaled[0].ty, |t| self.catalog.resolve_type(self.program, t));
        let (key_ty, val_ty) = match raw_args[2].ty.as_deref() {
            Some(IrType::Named { args, .. }) if args.len() == 3 => (
                self.catalog.resolve_type(self.program, &args[1]),
                self.catalog.resolve_type(self.program, &args[2]),
            ),
            _ => (LlvmType::Ptr, LlvmType::Ptr),
        };
        let [p0, p1, p2, cl_ret] =
            self.resolve_closure_sig_3(raw_args[1], [acc_ty, val_ty, key_ty, acc_ty]);

        let tramp_id = self.mw.source_map.len();
        let tramp_name = format!("__flick_hred_{tramp_id}");
        self.mw.source_map.push(super::ir_writer::SourceMapEntry {
            symbol: tramp_name.clone(),
            file: "<hamt:reduce>".into(),
            line: 0,
            column: 0,
        });
        let mut tfw = FuncWriter::new();
        tfw.start_block("entry");
        let env_val = LlvmVal::new(LlvmType::Ptr, "%env");
        let acc_v = self.unpack_bits_in_fw(&mut tfw, "%acc_b", acc_ty);
        let val_v = self.unpack_bits_in_fw(&mut tfw, "%val_b", val_ty);
        let key_v = self.unpack_bits_in_fw(&mut tfw, "%key_b", key_ty);
        let a0 = self.coerce_in_fw(&mut tfw, acc_v, p0);
        let a1 = self.coerce_in_fw(&mut tfw, val_v, p1);
        let a2 = self.coerce_in_fw(&mut tfw, key_v, p2);
        let entry_ptr = self.rt.emit_load_aggregate_field(
            &mut tfw,
            self.catalog,
            &env_val,
            &[LlvmType::Ptr],
            0,
        );
        let next_reg = tfw.fresh_reg("hr.n");
        tfw.emit(&format!(
            "{next_reg} = call {} {}(ptr %env, {} {}, {} {}, {} {})",
            cl_ret.ir_name(),
            entry_ptr.repr,
            a0.ty.ir_name(),
            a0.repr,
            a1.ty.ir_name(),
            a1.repr,
            a2.ty.ir_name(),
            a2.repr
        ));
        let next_acc = self.coerce_in_fw(&mut tfw, LlvmVal::new(cl_ret, next_reg), acc_ty);
        let next_bits = self.pack_bits_in_fw(&mut tfw, &next_acc);
        tfw.emit_term(&format!("ret i64 {next_bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{tramp_name}(ptr %env, i64 %acc_b, i64 %val_b, i64 %key_b) nounwind {{\n{}}}",
            tfw.buf
        ));

        let init_c = self.coerce(evaled[0].clone(), acc_ty);
        let (_, init_bits, _) = self.pack_coll_val(&init_c);
        let out_bits = self.fw.fresh_reg("hm.red");
        self.fw.emit(&format!(
            "{out_bits} = call i64 @flick_hamt_reduce_raw(ptr {}, i64 {init_bits}, ptr @{tramp_name}, ptr {})",
            evaled[2].repr, evaled[1].repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
        self.unpack_coll_val(&out_bits, acc_ty)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "transient batch HAMT insert loop over List (k, v) with unboxed/boxed pair support"
    )]
    fn lower_hamt_insert_many_loop(
        &mut self,
        entries: &LlvmVal,
        entries_expr: &SpecExpr,
        base_map: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_collections(self.mw);
        self.rt.require_array(self.mw);
        let (key_ref, val_ref) = match ret_ty.map(|t| &**t) {
            Some(IrType::Named { args, .. }) if args.len() == 3 => (Some(&args[1]), Some(&args[2])),
            _ => (None, None),
        };
        let key_ty = key_ref.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let val_ty = val_ref.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let pair_ref = collection_item_type(entries_expr.ty.as_ref());
        let pair_ty = pair_ref.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let (storage_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            pair_ref,
            self.rt.profile.pointer_bits,
        );
        let custom_key = self.maybe_emit_hamt_key_fns(key_ty, key_ref);
        if custom_key.is_some() {
            self.mw.declare_extern(
                "flick_hamt_insert_transient_raw_fn",
                "declare i32 @flick_hamt_insert_transient_raw_fn(ptr, i32, i64, i32, i64, ptr, ptr) nounwind",
            );
        }

        let tr = self.fw.fresh_reg("hm.imtr");
        self.fw.emit(&format!(
            "{tr} = call ptr @flick_hamt_begin_transient(ptr {})",
            base_map.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, base_map);

        let len = self.fw.fresh_reg("hm.imlen");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            entries.repr
        ));
        let i_slot = self.fw.fresh_reg("hm.imip");
        self.fw.emit_alloca(&i_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {i_slot}"));
        let l_cond = self.fw.fresh_label("hm.imc");
        let l_body = self.fw.fresh_label("hm.imb");
        let l_done = self.fw.fresh_label("hm.imd");
        self.fw.emit_term(&format!("br label %{l_cond}"));

        self.fw.start_block(&l_cond);
        let i = self.fw.fresh_reg("hm.imi");
        let lt = self.fw.fresh_reg("hm.imlt");
        self.fw.emit(&format!("{i} = load i32, ptr {i_slot}"));
        self.fw.emit(&format!("{lt} = icmp slt i32 {i}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {lt}, label %{l_body}, label %{l_done}"));

        self.fw.start_block(&l_body);
        let iv = LlvmVal::new(LlvmType::I32, i.clone());
        let pair = self.load_elem_unboxed(entries, &iv, storage_ty, pair_ty, elem_size, elem_kind);
        let (k_val, v_val) = if let LlvmType::Agg(agg_id) = pair_ty {
            let k = emit_extract_unboxed_field(self.catalog, &mut self.fw, &pair, agg_id, 0, 0);
            let v = emit_extract_unboxed_field(self.catalog, &mut self.fw, &pair, agg_id, 0, 1);
            (self.coerce(k, key_ty), self.coerce(v, val_ty))
        } else {
            let ftypes = [key_ty, val_ty];
            let k =
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, &pair, &ftypes, 0);
            let v =
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, &pair, &ftypes, 1);
            if self.catalog.is_managed(k.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &k);
            }
            if self.catalog.is_managed(v.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
            }
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &pair);
            (k, v)
        };
        let (kk, kb, kr) = self.pack_coll_val(&k_val);
        let (vk, vb, vr) = self.pack_coll_val(&v_val);
        let ok = self.fw.fresh_reg("hm.imok");
        if let Some((ref hfn, ref efn)) = custom_key {
            self.fw.emit(&format!(
                "{ok} = call i32 @flick_hamt_insert_transient_raw_fn(ptr {tr}, i32 {kk}, i64 {kb}, i32 {vk}, i64 {vb}, ptr @{hfn}, ptr @{efn})"
            ));
        } else {
            self.fw.emit(&format!(
                "{ok} = call i32 @flick_hamt_insert_transient_raw(ptr {tr}, i32 {kk}, i64 {kb}, i32 {vk}, i64 {vb})"
            ));
        }
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &kr);
        let ni = self.fw.fresh_reg("hm.imni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {i_slot}"));
        self.fw.emit_term(&format!("br label %{l_cond}"));

        self.fw.start_block(&l_done);
        let res = self.fw.fresh_reg("hm.imres");
        self.fw
            .emit(&format!("{res} = call ptr @flick_hamt_freeze(ptr {tr})"));
        let tr_val = LlvmVal::new(LlvmType::Ptr, tr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &tr_val);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, entries);
        LlvmVal::new(LlvmType::Ptr, res)
    }

    fn lower_hamt_remove_many_loop(
        &mut self,
        keys: &LlvmVal,
        keys_expr: &SpecExpr,
        base_map: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_collections(self.mw);
        self.rt.require_array(self.mw);
        let key_ref = match ret_ty.map(|t| &**t) {
            Some(IrType::Named { args, .. }) if args.len() == 3 => Some(&args[1]),
            _ => collection_item_type(keys_expr.ty.as_ref()),
        };
        let key_ty = key_ref.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let (storage_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            key_ref,
            self.rt.profile.pointer_bits,
        );
        let custom_key = self.maybe_emit_hamt_key_fns(key_ty, key_ref);
        if custom_key.is_some() {
            self.mw.declare_extern(
                "flick_hamt_remove_transient_raw_fn",
                "declare i32 @flick_hamt_remove_transient_raw_fn(ptr, i32, i64, ptr, ptr) nounwind",
            );
        }
        let tr = self.fw.fresh_reg("hm.rmtr");
        self.fw.emit(&format!(
            "{tr} = call ptr @flick_hamt_begin_transient(ptr {})",
            base_map.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, base_map);
        let len = self.fw.fresh_reg("hm.rmlen");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            keys.repr
        ));
        let i_slot = self.fw.fresh_reg("hm.rmip");
        self.fw.emit_alloca(&i_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {i_slot}"));
        let l_cond = self.fw.fresh_label("hm.rmc");
        let l_body = self.fw.fresh_label("hm.rmb");
        let l_done = self.fw.fresh_label("hm.rmd");
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_cond);
        let i = self.fw.fresh_reg("hm.rmi");
        let lt = self.fw.fresh_reg("hm.rmlt");
        self.fw.emit(&format!("{i} = load i32, ptr {i_slot}"));
        self.fw.emit(&format!("{lt} = icmp slt i32 {i}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {lt}, label %{l_body}, label %{l_done}"));
        self.fw.start_block(&l_body);
        let iv = LlvmVal::new(LlvmType::I32, i.clone());
        let k_val = self.load_elem_unboxed(keys, &iv, storage_ty, key_ty, elem_size, elem_kind);
        let (kk, kb, kr) = self.pack_coll_val(&k_val);
        let ok = self.fw.fresh_reg("hm.rmok");
        if let Some((ref hfn, ref efn)) = custom_key {
            self.fw.emit(&format!(
                "{ok} = call i32 @flick_hamt_remove_transient_raw_fn(ptr {tr}, i32 {kk}, i64 {kb}, ptr @{hfn}, ptr @{efn})"
            ));
        } else {
            self.fw.emit(&format!(
                "{ok} = call i32 @flick_hamt_remove_transient_raw(ptr {tr}, i32 {kk}, i64 {kb})"
            ));
        }
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &kr);
        let ni = self.fw.fresh_reg("hm.rmni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {i_slot}"));
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_done);
        let res = self.fw.fresh_reg("hm.rmres");
        self.fw
            .emit(&format!("{res} = call ptr @flick_hamt_freeze(ptr {tr})"));
        let tr_val = LlvmVal::new(LlvmType::Ptr, tr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &tr_val);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, keys);
        LlvmVal::new(LlvmType::Ptr, res)
    }
}
