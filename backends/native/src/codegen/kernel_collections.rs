//! Persistent `HashMap`/`HashSet` kernel lowering and portable scalar-ABI
//! value packing/unpacking for `flick/native` (`#2563`).

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::closure::lower_closure_call;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::LlvmType;

impl FnLower<'_> {
    /// Lowers persistent `"flick:rt"`, `"flick:HashMap"`, and `"flick:HashSet"`
    /// collection kernel intrinsics backed by the freestanding C99 runtime.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches persistent HashMap and HashSet kernel intrinsics"
    )]
    pub(super) fn try_lower_persistent_collections_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> Option<LlvmVal> {
        let is_rt = fmod == "flick:rt";
        let is_map = fmod == "flick:HashMap";
        let is_set = fmod == "flick:HashSet";
        if !is_rt && !is_map && !is_set {
            return None;
        }
        if is_rt
            && let Some(val) = self.try_lower_trie_or_ring_foreign(fname, evaled, raw_args, ret_ty)
        {
            return Some(val);
        }
        if is_map
            && let Some(val) = self.try_lower_hamt_ext_foreign(fname, evaled, raw_args, ret_ty)
        {
            return Some(val);
        }
        match fname {
            "hashMapEmpty" | "hashSetEmpty" if is_rt && evaled.len() <= 1 => {
                self.rt.require_collections(self.mw);
                if let Some(a0) = evaled.first() {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, a0);
                }
                let is_set = i32::from(fname == "hashSetEmpty");
                let out = self.fw.fresh_reg("hm.emp");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_hamt_empty_raw(i32 {is_set})"
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "hashMapSize" | "hashSetSize" if is_rt && evaled.len() == 1 => {
                self.rt.require_collections(self.mw);
                let out = self.fw.fresh_reg("hm.sz");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_hamt_size_raw(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::I32, out))
            }
            "flickIsEmpty" if (is_map || is_set) && evaled.len() == 1 => {
                self.rt.require_collections(self.mw);
                let sz = self.fw.fresh_reg("hm.sz");
                let b = self.fw.fresh_reg("hm.isemp");
                self.fw.emit(&format!(
                    "{sz} = call i32 @flick_hamt_size_raw(ptr {})",
                    evaled[0].repr
                ));
                self.fw.emit(&format!("{b} = icmp eq i32 {sz}, 0"));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::I1, b))
            }
            "hashMapInsert" if is_rt && evaled.len() == 3 => {
                self.rt.require_collections(self.mw);
                let (kk, kb, kr) = self.pack_coll_val(&evaled[0]);
                let (vk, vb, vr) = self.pack_coll_val(&evaled[1]);
                let out = self.fw.fresh_reg("hm.ins");
                if let Some((hfn, efn)) =
                    self.maybe_emit_hamt_key_fns(evaled[0].ty, raw_args[0].ty.as_ref())
                {
                    self.mw.declare_extern(
                        "flick_hamt_insert_raw_fn",
                        "declare noalias ptr @flick_hamt_insert_raw_fn(ptr, i32, i64, i32, i64, ptr, ptr) nounwind",
                    );
                    self.fw.emit(&format!(
                        "{out} = call ptr @flick_hamt_insert_raw_fn(ptr {}, i32 {kk}, i64 {kb}, i32 {vk}, i64 {vb}, ptr @{hfn}, ptr @{efn})",
                        evaled[2].repr
                    ));
                } else {
                    self.fw.emit(&format!(
                        "{out} = call ptr @flick_hamt_insert_raw(ptr {}, i32 {kk}, i64 {kb}, i32 {vk}, i64 {vb})",
                        evaled[2].repr
                    ));
                }
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &kr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "hashSetInsert" if is_rt && evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                let (kk, kb, kr) = self.pack_coll_val(&evaled[0]);
                let out = self.fw.fresh_reg("hs.ins");
                if let Some((hfn, efn)) =
                    self.maybe_emit_hamt_key_fns(evaled[0].ty, raw_args[0].ty.as_ref())
                {
                    self.mw.declare_extern(
                        "flick_hamt_insert_raw_fn",
                        "declare noalias ptr @flick_hamt_insert_raw_fn(ptr, i32, i64, i32, i64, ptr, ptr) nounwind",
                    );
                    self.fw.emit(&format!(
                        "{out} = call ptr @flick_hamt_insert_raw_fn(ptr {}, i32 {kk}, i64 {kb}, i32 0, i64 0, ptr @{hfn}, ptr @{efn})",
                        evaled[1].repr
                    ));
                } else {
                    self.fw.emit(&format!(
                        "{out} = call ptr @flick_hamt_insert_raw(ptr {}, i32 {kk}, i64 {kb}, i32 0, i64 0)",
                        evaled[1].repr
                    ));
                }
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &kr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "hashMapRemove" | "hashSetRemove" if is_rt && evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                let (kk, kb, kr) = self.pack_coll_val(&evaled[0]);
                let out = self.fw.fresh_reg("hm.rm");
                if let Some((hfn, efn)) =
                    self.maybe_emit_hamt_key_fns(evaled[0].ty, raw_args[0].ty.as_ref())
                {
                    self.mw.declare_extern(
                        "flick_hamt_remove_raw_fn",
                        "declare noalias ptr @flick_hamt_remove_raw_fn(ptr, i32, i64, ptr, ptr) nounwind",
                    );
                    self.fw.emit(&format!(
                        "{out} = call ptr @flick_hamt_remove_raw_fn(ptr {}, i32 {kk}, i64 {kb}, ptr @{hfn}, ptr @{efn})",
                        evaled[1].repr
                    ));
                } else {
                    self.fw.emit(&format!(
                        "{out} = call ptr @flick_hamt_remove_raw(ptr {}, i32 {kk}, i64 {kb})",
                        evaled[1].repr
                    ));
                }
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &kr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "hashMapGet" if is_rt && evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                let payload_ty = self.option_payload_type(ret_ty);
                let (kk, kb, kr) = self.pack_coll_val(&evaled[0]);
                let slot = self.fw.fresh_reg("hm.gs");
                self.fw.emit_alloca(&slot, "i64");
                let found = self.fw.fresh_reg("hm.gf");
                if let Some((hfn, efn)) =
                    self.maybe_emit_hamt_key_fns(evaled[0].ty, raw_args[0].ty.as_ref())
                {
                    self.mw.declare_extern(
                        "flick_hamt_get_raw_fn",
                        "declare i32 @flick_hamt_get_raw_fn(ptr, i32, i64, ptr, ptr, ptr) nounwind",
                    );
                    self.fw.emit(&format!(
                        "{found} = call i32 @flick_hamt_get_raw_fn(ptr {}, i32 {kk}, i64 {kb}, ptr {slot}, ptr @{hfn}, ptr @{efn})",
                        evaled[1].repr
                    ));
                } else {
                    self.fw.emit(&format!(
                        "{found} = call i32 @flick_hamt_get_raw(ptr {}, i32 {kk}, i64 {kb}, ptr {slot})",
                        evaled[1].repr
                    ));
                }
                let cond = self.fw.fresh_reg("hm.gc");
                self.fw.emit(&format!("{cond} = icmp ne i32 {found}, 0"));
                let out = self.emit_cond_option(&cond, ret_ty, |this| {
                    let raw = this.fw.fresh_reg("hm.gv");
                    this.fw.emit(&format!("{raw} = load i64, ptr {slot}"));
                    this.unpack_coll_val(&raw, payload_ty)
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &kr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(out)
            }
            "hashMapHas" | "hashSetHas" | "hashSetMember" | "flickHas" if evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                let (kk, kb, kr) = self.pack_coll_val(&evaled[0]);
                let found = self.fw.fresh_reg("hm.hf");
                if let Some((hfn, efn)) =
                    self.maybe_emit_hamt_key_fns(evaled[0].ty, raw_args[0].ty.as_ref())
                {
                    self.mw.declare_extern(
                        "flick_hamt_has_raw_fn",
                        "declare i32 @flick_hamt_has_raw_fn(ptr, i32, i64, ptr, ptr) nounwind",
                    );
                    self.fw.emit(&format!(
                        "{found} = call i32 @flick_hamt_has_raw_fn(ptr {}, i32 {kk}, i64 {kb}, ptr @{hfn}, ptr @{efn})",
                        evaled[1].repr
                    ));
                } else {
                    self.fw.emit(&format!(
                        "{found} = call i32 @flick_hamt_has_raw(ptr {}, i32 {kk}, i64 {kb})",
                        evaled[1].repr
                    ));
                }
                let b = self.fw.fresh_reg("hm.hb");
                self.fw.emit(&format!("{b} = icmp ne i32 {found}, 0"));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &kr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::new(LlvmType::I1, b))
            }
            "hashMapModify" | "flickModify" if (is_rt || is_map) && evaled.len() == 3 => {
                self.rt.require_collections(self.mw);
                let val_ty = self.modify_value_type(raw_args[1].ty.as_ref());
                let (kk, kb, kr) = self.pack_coll_val(&evaled[0]);
                let custom_key =
                    self.maybe_emit_hamt_key_fns(evaled[0].ty, raw_args[0].ty.as_ref());
                let slot = self.fw.fresh_reg("hm.ms");
                self.fw.emit_alloca(&slot, "i64");
                let found = self.fw.fresh_reg("hm.mf");
                if let Some((ref hfn, ref efn)) = custom_key {
                    self.mw.declare_extern(
                        "flick_hamt_get_raw_fn",
                        "declare i32 @flick_hamt_get_raw_fn(ptr, i32, i64, ptr, ptr, ptr) nounwind",
                    );
                    self.mw.declare_extern(
                        "flick_hamt_insert_raw_fn",
                        "declare noalias ptr @flick_hamt_insert_raw_fn(ptr, i32, i64, i32, i64, ptr, ptr) nounwind",
                    );
                    self.fw.emit(&format!(
                        "{found} = call i32 @flick_hamt_get_raw_fn(ptr {}, i32 {kk}, i64 {kb}, ptr {slot}, ptr @{hfn}, ptr @{efn})",
                        evaled[2].repr
                    ));
                } else {
                    self.fw.emit(&format!(
                        "{found} = call i32 @flick_hamt_get_raw(ptr {}, i32 {kk}, i64 {kb}, ptr {slot})",
                        evaled[2].repr
                    ));
                }
                let cond = self.fw.fresh_reg("hm.mc");
                self.fw.emit(&format!("{cond} = icmp ne i32 {found}, 0"));
                let lbl_hit = self.fw.fresh_label("hm.mhit");
                let lbl_miss = self.fw.fresh_label("hm.mmiss");
                let lbl_join = self.fw.fresh_label("hm.mjoin");
                self.fw.emit_term(&format!(
                    "br i1 {cond}, label %{lbl_hit}, label %{lbl_miss}"
                ));
                self.fw.start_block(&lbl_hit);
                let old_bits = self.fw.fresh_reg("hm.mob");
                self.fw.emit(&format!("{old_bits} = load i64, ptr {slot}"));
                let old_v = self.unpack_coll_val(&old_bits, val_ty);
                let new_v = lower_closure_call(self, &evaled[1], &[old_v], val_ty);
                let (vk, vb, vr) = self.pack_coll_val(&new_v);
                let upd = self.fw.fresh_reg("hm.mupd");
                if let Some((ref hfn, ref efn)) = custom_key {
                    self.fw.emit(&format!(
                        "{upd} = call ptr @flick_hamt_insert_raw_fn(ptr {}, i32 {kk}, i64 {kb}, i32 {vk}, i64 {vb}, ptr @{hfn}, ptr @{efn})",
                        evaled[2].repr
                    ));
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                } else {
                    self.mw.declare_extern(
                        "flick_hamt_replace_owned_raw",
                        "declare ptr @flick_hamt_replace_owned_raw(ptr, i32, i64, i32, i64) nounwind",
                    );
                    self.fw.emit(&format!(
                        "{upd} = call ptr @flick_hamt_replace_owned_raw(ptr {}, i32 {kk}, i64 {kb}, i32 {vk}, i64 {vb})",
                        evaled[2].repr
                    ));
                }
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vr);
                let hit_blk = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{lbl_join}"));
                self.fw.start_block(&lbl_miss);
                let miss_blk = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{lbl_join}"));
                self.fw.start_block(&lbl_join);
                let res = self.fw.fresh_reg("hm.mres");
                self.fw.emit(&format!(
                    "{res} = phi ptr [ {upd}, %{hit_blk} ], [ {}, %{miss_blk} ]",
                    evaled[2].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &kr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::new(LlvmType::Ptr, res))
            }
            _ => None,
        }
    }

    pub(super) fn option_payload_type(&mut self, opt_ty: Option<&TypeRef>) -> LlvmType {
        let Some(ty) = opt_ty else {
            return LlvmType::Ptr;
        };
        if let IrType::Named { args, .. } = &**ty
            && let Some(inner) = args.first()
        {
            return self.catalog.resolve_type(self.program, inner);
        }
        LlvmType::Ptr
    }

    pub(super) fn modify_value_type(&mut self, fn_ty: Option<&TypeRef>) -> LlvmType {
        let Some(ty) = fn_ty else {
            return LlvmType::I32;
        };
        if let IrType::Fun { result, .. } = &**ty {
            return self.catalog.resolve_type(self.program, result);
        }
        LlvmType::I32
    }
}
