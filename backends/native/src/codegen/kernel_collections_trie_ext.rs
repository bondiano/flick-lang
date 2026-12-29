//! Extended `Trie` (`keys_with_prefix`, `longest_prefix_of`, `remove_many`,
//! `modify`, `reduce`, `map`, `filter`) kernel lowering for `flick/native` (`#2563`).

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::closure::lower_closure_call;
use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::kernel_collections_bits::{callback_uses_second_param, val_kind_of};
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::LlvmType;

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches extended Trie and HashRing native C99 kernels"
    )]
    pub(super) fn try_lower_trie_or_ring_ext_foreign(
        &mut self,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> Option<LlvmVal> {
        match fname {
            "trieIsEmpty" if evaled.len() == 1 => {
                self.rt.require_collections(self.mw);
                let sz = self.fw.fresh_reg("tr.sz");
                let eq = self.fw.fresh_reg("tr.ie");
                self.fw.emit(&format!(
                    "{sz} = call i32 @flick_trie_size_raw(ptr {})",
                    evaled[0].repr
                ));
                self.fw.emit(&format!("{eq} = icmp eq i32 {sz}, 0"));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::I1, eq))
            }
            "trieKeysWithPrefix" if evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                self.mw.declare_extern(
                    "flick_trie_keys_with_prefix",
                    "declare noalias ptr @flick_trie_keys_with_prefix(ptr nocapture readonly, ptr nocapture readonly) nounwind",
                );
                let out = self.fw.fresh_reg("tr.kwp");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_trie_keys_with_prefix(ptr {}, ptr {})",
                    evaled[1].repr, evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "trieLongestPrefixOf" if evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                self.mw.declare_extern(
                    "flick_trie_longest_prefix_of_raw",
                    "declare i32 @flick_trie_longest_prefix_of_raw(ptr nocapture readonly, ptr nocapture readonly, ptr, ptr) nounwind",
                );
                let pair_ref = ret_ty.and_then(|t| match &**t {
                    IrType::Named { args, .. } => args.first(),
                    _ => None,
                });
                let val_ty = pair_ref.map_or(LlvmType::Ptr, |p| match &**p {
                    IrType::Tuple(es) if es.len() == 2 => {
                        self.catalog.resolve_type(self.program, &es[1])
                    }
                    _ => LlvmType::Ptr,
                });
                let k_slot = self.fw.fresh_reg("tr.lp.k");
                let v_slot = self.fw.fresh_reg("tr.lp.v");
                self.fw.emit_alloca(&k_slot, "ptr");
                self.fw.emit_alloca(&v_slot, "i64");
                let found = self.fw.fresh_reg("tr.lp.f");
                self.fw.emit(&format!(
                    "{found} = call i32 @flick_trie_longest_prefix_of_raw(ptr {}, ptr {}, ptr {k_slot}, ptr {v_slot})",
                    evaled[1].repr, evaled[0].repr
                ));
                let cond = self.fw.fresh_reg("tr.lp.c");
                self.fw.emit(&format!("{cond} = icmp ne i32 {found}, 0"));
                let out = self.emit_cond_option(&cond, ret_ty, |this| {
                    let kp = this.fw.fresh_reg("tr.lp.kp");
                    let vb = this.fw.fresh_reg("tr.lp.vb");
                    this.fw.emit(&format!("{kp} = load ptr, ptr {k_slot}"));
                    this.fw.emit(&format!("{vb} = load i64, ptr {v_slot}"));
                    let vv = this.unpack_coll_val(&vb, val_ty);
                    this.emit_pair(LlvmVal::new(LlvmType::Ptr, kp), vv, pair_ref)
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(out)
            }
            "trieRemoveMany" if evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                self.mw.declare_extern(
                    "flick_trie_remove_many",
                    "declare noalias ptr @flick_trie_remove_many(ptr nocapture readonly, ptr nocapture readonly) nounwind",
                );
                let out = self.fw.fresh_reg("tr.rmm");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_trie_remove_many(ptr {}, ptr {})",
                    evaled[1].repr, evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "trieModify" if evaled.len() == 3 => {
                self.rt.require_collections(self.mw);
                let val_ty = self.modify_value_type(raw_args[1].ty.as_ref());
                let slot = self.fw.fresh_reg("tr.ms");
                self.fw.emit_alloca(&slot, "i64");
                let found = self.fw.fresh_reg("tr.mf");
                self.fw.emit(&format!(
                    "{found} = call i32 @flick_trie_get_raw(ptr {}, ptr {}, ptr {slot})",
                    evaled[2].repr, evaled[0].repr
                ));
                let cond = self.fw.fresh_reg("tr.mc");
                self.fw.emit(&format!("{cond} = icmp ne i32 {found}, 0"));
                let lbl_hit = self.fw.fresh_label("tr.mhit");
                let lbl_miss = self.fw.fresh_label("tr.mmiss");
                let lbl_join = self.fw.fresh_label("tr.mjoin");
                self.fw.emit_term(&format!(
                    "br i1 {cond}, label %{lbl_hit}, label %{lbl_miss}"
                ));
                self.fw.start_block(&lbl_hit);
                let old_bits = self.fw.fresh_reg("tr.mob");
                self.fw.emit(&format!("{old_bits} = load i64, ptr {slot}"));
                let old_v = self.unpack_coll_val(&old_bits, val_ty);
                let new_v = lower_closure_call(self, &evaled[1], &[old_v], val_ty);
                let (vk, vb, vr) = self.pack_coll_val(&new_v);
                let upd = self.fw.fresh_reg("tr.mupd");
                self.fw.emit(&format!(
                    "{upd} = call ptr @flick_trie_insert_raw(ptr {}, ptr {}, i32 {vk}, i64 {vb})",
                    evaled[2].repr, evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vr);
                let hit_blk = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{lbl_join}"));
                self.fw.start_block(&lbl_miss);
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                let miss_blk = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{lbl_join}"));
                self.fw.start_block(&lbl_join);
                let res = self.fw.fresh_reg("tr.mres");
                self.fw.emit(&format!(
                    "{res} = phi ptr [ {upd}, %{hit_blk} ], [ {}, %{miss_blk} ]",
                    evaled[2].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                Some(LlvmVal::new(LlvmType::Ptr, res))
            }
            "trieReduce" if evaled.len() == 3 => {
                Some(self.lower_trie_reduce(evaled, raw_args, ret_ty))
            }
            "trieMap" if evaled.len() == 2 => Some(self.lower_trie_map(evaled, raw_args, ret_ty)),
            "trieFilter" if evaled.len() == 2 => Some(self.lower_trie_filter(evaled, raw_args)),
            "hashRingGetShards" if evaled.len() == 2 => {
                Some(self.lower_hashring_get_shards(evaled, raw_args, ret_ty))
            }
            _ => None,
        }
    }

    pub(super) fn trie_value_type(&mut self, trie_ty: Option<&TypeRef>) -> LlvmType {
        match trie_ty.map(|t| &**t) {
            Some(IrType::Named { args, .. }) if !args.is_empty() => {
                self.catalog.resolve_type(self.program, &args[0])
            }
            _ => LlvmType::Ptr,
        }
    }

    fn lower_trie_reduce(
        &mut self,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_collections(self.mw);
        self.mw.declare_extern(
            "flick_trie_reduce_raw",
            "declare i64 @flick_trie_reduce_raw(ptr nocapture readonly, i64, ptr, ptr) nounwind",
        );
        let acc_ty = ret_ty.map_or(evaled[0].ty, |t| self.catalog.resolve_type(self.program, t));
        let val_ty = self.trie_value_type(raw_args[2].ty.as_ref());
        let [p0, p1, p2, cl_ret] =
            self.resolve_closure_sig_3(raw_args[1], [acc_ty, val_ty, LlvmType::Ptr, acc_ty]);
        let tramp_id = self.mw.source_map.len();
        let tramp_name = format!("__flick_tred_{tramp_id}");
        self.mw.source_map.push(super::ir_writer::SourceMapEntry {
            symbol: tramp_name.clone(),
            file: "<trie:reduce>".into(),
            line: 0,
            column: 0,
        });
        let mut tfw = FuncWriter::new();
        tfw.start_block("entry");
        let env_val = LlvmVal::new(LlvmType::Ptr, "%env");
        let acc_v = self.unpack_bits_in_fw(&mut tfw, "%acc_b", acc_ty);
        let val_v = self.unpack_bits_in_fw(&mut tfw, "%val_b", val_ty);
        let a0 = self.coerce_in_fw(&mut tfw, acc_v, p0);
        let a1 = self.coerce_in_fw(&mut tfw, val_v, p1);
        let a2 = self.coerce_in_fw(&mut tfw, LlvmVal::new(LlvmType::Ptr, "%key_p"), p2);
        let entry_ptr = self.rt.emit_load_aggregate_field(
            &mut tfw,
            self.catalog,
            &env_val,
            &[LlvmType::Ptr],
            0,
        );
        let next_reg = tfw.fresh_reg("tr.rn");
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
            "define internal i64 @{tramp_name}(ptr %env, i64 %acc_b, i64 %val_b, ptr %key_p) nounwind {{\n{}}}",
            tfw.buf
        ));
        let init_c = self.coerce(evaled[0].clone(), acc_ty);
        let (_, init_bits, _) = self.pack_coll_val(&init_c);
        let out_bits = self.fw.fresh_reg("tr.red");
        self.fw.emit(&format!(
            "{out_bits} = call i64 @flick_trie_reduce_raw(ptr {}, i64 {init_bits}, ptr @{tramp_name}, ptr {})",
            evaled[2].repr, evaled[1].repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
        self.unpack_coll_val(&out_bits, acc_ty)
    }

    fn lower_trie_map(
        &mut self,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_collections(self.mw);
        self.mw.declare_extern(
            "flick_trie_map_raw_ex",
            "declare noalias ptr @flick_trie_map_raw_ex(ptr nocapture readonly, i32, i32, ptr, ptr) nounwind",
        );
        let pass_key = u32::from(callback_uses_second_param(raw_args[0]));
        let in_val_ty = self.trie_value_type(raw_args[1].ty.as_ref());
        let out_val_ty = self.trie_value_type(ret_ty);
        let out_kind = val_kind_of(out_val_ty);
        let [p0, p1, cl_ret] =
            self.resolve_closure_sig_2(raw_args[0], [in_val_ty, LlvmType::Ptr, out_val_ty]);
        let tramp_id = self.mw.source_map.len();
        let tramp_name = format!("__flick_tmap_{tramp_id}");
        self.mw.source_map.push(super::ir_writer::SourceMapEntry {
            symbol: tramp_name.clone(),
            file: "<trie:map>".into(),
            line: 0,
            column: 0,
        });
        let mut tfw = FuncWriter::new();
        tfw.start_block("entry");
        let env_val = LlvmVal::new(LlvmType::Ptr, "%env");
        let val_v = self.unpack_bits_in_fw(&mut tfw, "%val_b", in_val_ty);
        let a0 = self.coerce_in_fw(&mut tfw, val_v, p0);
        let a1 = self.coerce_in_fw(&mut tfw, LlvmVal::new(LlvmType::Ptr, "%key_p"), p1);
        let entry_ptr = self.rt.emit_load_aggregate_field(
            &mut tfw,
            self.catalog,
            &env_val,
            &[LlvmType::Ptr],
            0,
        );
        let mapped_reg = tfw.fresh_reg("tr.mn");
        tfw.emit(&format!(
            "{mapped_reg} = call {} {}(ptr %env, {} {}, {} {})",
            cl_ret.ir_name(),
            entry_ptr.repr,
            a0.ty.ir_name(),
            a0.repr,
            a1.ty.ir_name(),
            a1.repr
        ));
        let mapped = self.coerce_in_fw(&mut tfw, LlvmVal::new(cl_ret, mapped_reg), out_val_ty);
        let mapped_bits = self.pack_bits_in_fw(&mut tfw, &mapped);
        tfw.emit_term(&format!("ret i64 {mapped_bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{tramp_name}(ptr %env, i64 %val_b, ptr %key_p) nounwind {{\n{}}}",
            tfw.buf
        ));
        let out = self.fw.fresh_reg("tr.map");
        self.fw.emit(&format!(
            "{out} = call ptr @flick_trie_map_raw_ex(ptr {}, i32 {out_kind}, i32 {pass_key}, ptr @{tramp_name}, ptr {})",
            evaled[1].repr, evaled[0].repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
        LlvmVal::new(LlvmType::Ptr, out)
    }

    fn lower_trie_filter(&mut self, evaled: &[LlvmVal], raw_args: &[&SpecExpr]) -> LlvmVal {
        self.rt.require_collections(self.mw);
        self.mw.declare_extern(
            "flick_trie_filter_owned_raw",
            "declare ptr @flick_trie_filter_owned_raw(ptr, i32, ptr, ptr) nounwind",
        );
        let pass_key = u32::from(callback_uses_second_param(raw_args[0]));
        let in_val_ty = self.trie_value_type(raw_args[1].ty.as_ref());
        let [p0, p1, cl_ret] =
            self.resolve_closure_sig_2(raw_args[0], [in_val_ty, LlvmType::Ptr, LlvmType::I1]);
        let tramp_id = self.mw.source_map.len();
        let tramp_name = format!("__flick_tflt_{tramp_id}");
        self.mw.source_map.push(super::ir_writer::SourceMapEntry {
            symbol: tramp_name.clone(),
            file: "<trie:filter>".into(),
            line: 0,
            column: 0,
        });
        let mut tfw = FuncWriter::new();
        tfw.start_block("entry");
        let env_val = LlvmVal::new(LlvmType::Ptr, "%env");
        let val_v = self.unpack_bits_in_fw(&mut tfw, "%val_b", in_val_ty);
        let a0 = self.coerce_in_fw(&mut tfw, val_v, p0);
        let a1 = self.coerce_in_fw(&mut tfw, LlvmVal::new(LlvmType::Ptr, "%key_p"), p1);
        let entry_ptr = self.rt.emit_load_aggregate_field(
            &mut tfw,
            self.catalog,
            &env_val,
            &[LlvmType::Ptr],
            0,
        );
        let pred_reg = tfw.fresh_reg("tr.fn");
        tfw.emit(&format!(
            "{pred_reg} = call {} {}(ptr %env, {} {}, {} {})",
            cl_ret.ir_name(),
            entry_ptr.repr,
            a0.ty.ir_name(),
            a0.repr,
            a1.ty.ir_name(),
            a1.repr
        ));
        let pred_b = self.coerce_in_fw(&mut tfw, LlvmVal::new(cl_ret, pred_reg), LlvmType::I1);
        let keep_i32 = tfw.fresh_reg("tr.fk");
        tfw.emit(&format!("{keep_i32} = zext i1 {} to i32", pred_b.repr));
        tfw.emit_term(&format!("ret i32 {keep_i32}"));
        self.mw.push_function(&format!(
            "define internal i32 @{tramp_name}(ptr %env, i64 %val_b, ptr %key_p) nounwind {{\n{}}}",
            tfw.buf
        ));
        let out = self.fw.fresh_reg("tr.flt");
        self.fw.emit(&format!(
            "{out} = call ptr @flick_trie_filter_owned_raw(ptr {}, i32 {pass_key}, ptr @{tramp_name}, ptr {})",
            evaled[1].repr, evaled[0].repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
        LlvmVal::new(LlvmType::Ptr, out)
    }
}
