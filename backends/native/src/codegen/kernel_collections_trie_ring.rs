//! Persistent `Trie` and `HashRing` kernel lowering for `flick/native` (`#2563`).

use flick_backend_support::specialize::{SpecExpr, ValueRep};
use flick_ir::{IrType, TypeRef};

use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::LlvmType;

impl FnLower<'_> {
    /// Lowers persistent `"flick:rt"` `trie*` and `hashRing*` intrinsics.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches persistent Trie and HashRing kernel intrinsics"
    )]
    pub(super) fn try_lower_trie_or_ring_foreign(
        &mut self,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> Option<LlvmVal> {
        if let Some(val) = self.try_lower_trie_or_ring_ext_foreign(fname, evaled, raw_args, ret_ty)
        {
            return Some(val);
        }
        match fname {
            "trieEmpty" if evaled.len() <= 1 => {
                self.rt.require_collections(self.mw);
                if let Some(a0) = evaled.first() {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, a0);
                }
                let out = self.fw.fresh_reg("tr.emp");
                self.fw
                    .emit(&format!("{out} = call ptr @flick_trie_empty()"));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "trieSize" if evaled.len() == 1 => {
                self.rt.require_collections(self.mw);
                let out = self.fw.fresh_reg("tr.sz");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_trie_size_raw(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::I32, out))
            }
            "trieInsert" if evaled.len() == 3 => {
                self.rt.require_collections(self.mw);
                let (vk, vb, vr) = self.pack_coll_val(&evaled[1]);
                let out = self.fw.fresh_reg("tr.ins");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_trie_insert_raw(ptr {}, ptr {}, i32 {vk}, i64 {vb})",
                    evaled[2].repr, evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "trieRemove" if evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                let out = self.fw.fresh_reg("tr.rm");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_trie_remove(ptr {}, ptr {})",
                    evaled[1].repr, evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "trieGet" if evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                let payload_ty = self.option_payload_type(ret_ty);
                let slot = self.fw.fresh_reg("tr.gs");
                self.fw.emit_alloca(&slot, "i64");
                let found = self.fw.fresh_reg("tr.gf");
                self.fw.emit(&format!(
                    "{found} = call i32 @flick_trie_get_raw(ptr {}, ptr {}, ptr {slot})",
                    evaled[1].repr, evaled[0].repr
                ));
                let cond = self.fw.fresh_reg("tr.gc");
                self.fw.emit(&format!("{cond} = icmp ne i32 {found}, 0"));
                let out = self.emit_cond_option(&cond, ret_ty, |this| {
                    let raw = this.fw.fresh_reg("tr.gv");
                    this.fw.emit(&format!("{raw} = load i64, ptr {slot}"));
                    this.unpack_coll_val(&raw, payload_ty)
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(out)
            }
            "trieHas" if evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                let found = self.fw.fresh_reg("tr.hf");
                self.fw.emit(&format!(
                    "{found} = call i32 @flick_trie_has_raw(ptr {}, ptr {})",
                    evaled[1].repr, evaled[0].repr
                ));
                let b = self.fw.fresh_reg("tr.hb");
                self.fw.emit(&format!("{b} = icmp ne i32 {found}, 0"));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::new(LlvmType::I1, b))
            }

            "hashRingMake" if evaled.len() == 1 || evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                if evaled.len() == 2 {
                    self.mw.declare_extern(
                        "flick_hashring_make_with_key",
                        "declare noalias ptr @flick_hashring_make_with_key(i32, ptr) nounwind",
                    );
                    let base_w = if matches!(raw_args[0].ty.as_deref(), Some(IrType::Record { .. }))
                    {
                        self.extract_opt_scalar_from_opts_record(&evaled[0], LlvmType::I32, "128")
                    } else if evaled[0].ty == LlvmType::I32 {
                        evaled[0].repr.clone()
                    } else {
                        "128".to_owned()
                    };
                    let key_fn = if !self.is_fallback_abi()
                        && !matches!(raw_args[1].rep, ValueRep::Boxed)
                        && let Some(kty) = raw_args[1].ty.as_ref()
                        && self.fun_has_non_ptr_abi(kty)
                    {
                        self.emit_box_service_method(&evaled[1], kty)
                    } else {
                        evaled[1].clone()
                    };
                    let out = self.fw.fresh_reg("hr.mk");
                    self.fw.emit(&format!(
                        "{out} = call ptr @flick_hashring_make_with_key(i32 {base_w}, ptr {})",
                        key_fn.repr
                    ));
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &key_fn);
                    return Some(LlvmVal::new(LlvmType::Ptr, out));
                }
                let base_w = if evaled[0].ty == LlvmType::I32 {
                    evaled[0].repr.clone()
                } else {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                    "128".to_owned()
                };
                let out = self.fw.fresh_reg("hr.mk");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_hashring_make(i32 {base_w})"
                ));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "hashRingSize" if evaled.len() == 1 => {
                self.rt.require_collections(self.mw);
                let out = self.fw.fresh_reg("hr.sz");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_hashring_size_raw(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::I32, out))
            }
            "hashRingAdd" if evaled.len() == 3 || evaled.len() == 4 => {
                self.rt.require_collections(self.mw);
                if evaled.len() == 3
                    && matches!(raw_args[0].ty.as_deref(), Some(IrType::Record { .. }))
                {
                    let weight_repr =
                        self.extract_opt_scalar_from_opts_record(&evaled[0], LlvmType::F64, "1.0");
                    let name_v = self.resolve_hashring_node_key(
                        &evaled[2],
                        &evaled[1],
                        raw_args[1].ty.as_ref(),
                        false,
                    );
                    let (nk, nb, nr) = self.pack_coll_val(&evaled[1]);
                    let out = self.fw.fresh_reg("hr.add");
                    self.fw.emit(&format!(
                        "{out} = call ptr @flick_hashring_add_raw(ptr {}, ptr {}, i32 {nk}, i64 {nb}, double {weight_repr})",
                        evaled[2].repr, name_v.repr
                    ));
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &name_v);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &nr);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                    return Some(LlvmVal::new(LlvmType::Ptr, out));
                }
                let (name_v, node_v, weight_repr, ring_v, rel_first) = if evaled.len() == 4 {
                    (
                        &evaled[0],
                        &evaled[1],
                        evaled[2].repr.clone(),
                        &evaled[3],
                        true,
                    )
                } else if evaled[0].ty == LlvmType::F64 {
                    (
                        &evaled[1],
                        &evaled[1],
                        evaled[0].repr.clone(),
                        &evaled[2],
                        false,
                    )
                } else {
                    (&evaled[0], &evaled[1], "1.0".to_owned(), &evaled[2], true)
                };
                let (nk, nb, nr) = self.pack_coll_val(node_v);
                let out = self.fw.fresh_reg("hr.add");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_hashring_add_raw(ptr {}, ptr {}, i32 {nk}, i64 {nb}, double {weight_repr})",
                    ring_v.repr, name_v.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &nr);
                if rel_first {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                }
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, ring_v);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "hashRingRemove" if evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                let name_v = self.resolve_hashring_node_key(
                    &evaled[1],
                    &evaled[0],
                    raw_args[0].ty.as_ref(),
                    false,
                );
                let out = self.fw.fresh_reg("hr.rm");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_hashring_remove(ptr {}, ptr {})",
                    evaled[1].repr, name_v.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &name_v);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "hashRingHas" if evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                let name_v = self.resolve_hashring_node_key(
                    &evaled[1],
                    &evaled[0],
                    raw_args[0].ty.as_ref(),
                    false,
                );
                let found = self.fw.fresh_reg("hr.hf");
                self.fw.emit(&format!(
                    "{found} = call i32 @flick_hashring_has_raw(ptr {}, ptr {})",
                    evaled[1].repr, name_v.repr
                ));
                let b = self.fw.fresh_reg("hr.hb");
                self.fw.emit(&format!("{b} = icmp ne i32 {found}, 0"));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &name_v);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::new(LlvmType::I1, b))
            }
            "hashRingGet" if evaled.len() == 2 => {
                self.rt.require_collections(self.mw);
                let payload_ty = self.option_payload_type(ret_ty);
                let slot = self.fw.fresh_reg("hr.gs");
                self.fw.emit_alloca(&slot, "i64");
                let found = self.fw.fresh_reg("hr.gf");
                self.fw.emit(&format!(
                    "{found} = call i32 @flick_hashring_get_raw(ptr {}, ptr {}, ptr {slot})",
                    evaled[1].repr, evaled[0].repr
                ));
                let cond = self.fw.fresh_reg("hr.gc");
                self.fw.emit(&format!("{cond} = icmp ne i32 {found}, 0"));
                let out = self.emit_cond_option(&cond, ret_ty, |this| {
                    let raw = this.fw.fresh_reg("hr.gv");
                    this.fw.emit(&format!("{raw} = load i64, ptr {slot}"));
                    this.unpack_coll_val(&raw, payload_ty)
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(out)
            }
            _ => None,
        }
    }
}
