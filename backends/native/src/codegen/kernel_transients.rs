//! Materialized `$transient.*` session foreign-call lowering for `flick/native` (`#2563`).
//!
//! Lowers `BeginSession`, in-session `InsertMut`/`RemoveMut`/`ModifyMut`/`AddMut`,
//! `FreezeSession`, and `AbortSession` markers onto the freestanding C99
//! edit-token runtime with exact Perceus RC ownership.

use flick_backend_support::opt::transient::{CollectionKind, SessionMarker, SessionOp};
use flick_backend_support::specialize::SpecExpr;
use flick_ir::TypeRef;

use super::closure::lower_closure_call;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::LlvmType;

impl FnLower<'_> {
    /// Lowers materialized `$transient.*` session foreign calls produced by
    /// `materialize_specialized_transients`.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches all four transient collection families with uniform RC hygiene"
    )]
    pub(super) fn try_lower_transient_foreign(
        &mut self,
        module: &str,
        name: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        _ret_ty: Option<&TypeRef>,
    ) -> Option<LlvmVal> {
        let marker = SessionMarker::parse(module, name)?;
        self.rt.require_collections(self.mw);
        match (marker.collection, marker.op) {
            (CollectionKind::HashMap | CollectionKind::HashSet, SessionOp::BeginSession)
                if evaled.len() == 1 =>
            {
                let h = self.fw.fresh_reg("hm.tr");
                self.fw.emit(&format!(
                    "{h} = call ptr @flick_hamt_begin_transient(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::Ptr, h))
            }
            (CollectionKind::HashMap, SessionOp::InsertMut) if evaled.len() == 3 => {
                let (kk, kb, kr) = self.pack_coll_val(&evaled[0]);
                let (vk, vb, vr) = self.pack_coll_val(&evaled[1]);
                let ok = self.fw.fresh_reg("hm.ti");
                self.fw.emit(&format!(
                    "{ok} = call i32 @flick_hamt_insert_transient_raw(ptr {}, i32 {kk}, i64 {kb}, i32 {vk}, i64 {vb})",
                    evaled[2].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &kr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                Some(LlvmVal::unit())
            }
            (CollectionKind::HashSet, SessionOp::InsertMut) if evaled.len() == 2 => {
                let (kk, kb, kr) = self.pack_coll_val(&evaled[0]);
                let ok = self.fw.fresh_reg("hs.ti");
                self.fw.emit(&format!(
                    "{ok} = call i32 @flick_hamt_insert_transient_raw(ptr {}, i32 {kk}, i64 {kb}, i32 0, i64 0)",
                    evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &kr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::unit())
            }
            (CollectionKind::HashMap | CollectionKind::HashSet, SessionOp::RemoveMut)
                if evaled.len() == 2 =>
            {
                let (kk, kb, kr) = self.pack_coll_val(&evaled[0]);
                let ok = self.fw.fresh_reg("hm.trm");
                self.fw.emit(&format!(
                    "{ok} = call i32 @flick_hamt_remove_transient_raw(ptr {}, i32 {kk}, i64 {kb})",
                    evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &kr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::unit())
            }
            (CollectionKind::HashMap, SessionOp::ModifyMut) if evaled.len() == 3 => {
                let val_ty = self.modify_value_type(raw_args[1].ty.as_ref());
                let (kk, kb, kr) = self.pack_coll_val(&evaled[0]);
                let slot = self.fw.fresh_reg("hm.tm.s");
                self.fw.emit_alloca(&slot, "i64");
                let found = self.fw.fresh_reg("hm.tm.f");
                self.fw.emit(&format!(
                    "{found} = call i32 @flick_hamt_get_transient_raw(ptr {}, i32 {kk}, i64 {kb}, ptr {slot})",
                    evaled[2].repr
                ));
                let cond = self.fw.fresh_reg("hm.tm.c");
                self.fw.emit(&format!("{cond} = icmp ne i32 {found}, 0"));
                let lbl_hit = self.fw.fresh_label("hm.tm.hit");
                let lbl_done = self.fw.fresh_label("hm.tm.done");
                self.fw.emit_term(&format!(
                    "br i1 {cond}, label %{lbl_hit}, label %{lbl_done}"
                ));
                self.fw.start_block(&lbl_hit);
                let old_bits = self.fw.fresh_reg("hm.tm.ob");
                self.fw.emit(&format!("{old_bits} = load i64, ptr {slot}"));
                let old_v = self.unpack_coll_val(&old_bits, val_ty);
                let new_v = lower_closure_call(self, &evaled[1], &[old_v], val_ty);
                let (vk, vb, vr) = self.pack_coll_val(&new_v);
                let ok = self.fw.fresh_reg("hm.tm.ins");
                self.fw.emit(&format!(
                    "{ok} = call i32 @flick_hamt_insert_transient_raw(ptr {}, i32 {kk}, i64 {kb}, i32 {vk}, i64 {vb})",
                    evaled[2].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vr);
                self.fw.emit_term(&format!("br label %{lbl_done}"));
                self.fw.start_block(&lbl_done);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &kr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                Some(LlvmVal::unit())
            }
            (CollectionKind::HashMap | CollectionKind::HashSet, SessionOp::FreezeSession)
                if evaled.len() == 1 =>
            {
                let res = self.fw.fresh_reg("hm.frz");
                self.fw.emit(&format!(
                    "{res} = call ptr @flick_hamt_freeze(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::Ptr, res))
            }
            (CollectionKind::HashMap | CollectionKind::HashSet, SessionOp::AbortSession)
                if evaled.len() == 1 =>
            {
                self.fw.emit(&format!(
                    "call void @flick_hamt_abort(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::unit())
            }

            (CollectionKind::Trie, SessionOp::BeginSession) if evaled.len() == 1 => {
                let h = self.fw.fresh_reg("tr.tr");
                self.fw.emit(&format!(
                    "{h} = call ptr @flick_trie_begin_transient(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::Ptr, h))
            }
            (CollectionKind::Trie, SessionOp::InsertMut) if evaled.len() == 3 => {
                let (vk, vb, vr) = self.pack_coll_val(&evaled[1]);
                let ok = self.fw.fresh_reg("tr.ti");
                self.fw.emit(&format!(
                    "{ok} = call i32 @flick_trie_insert_transient_raw(ptr {}, ptr {}, i32 {vk}, i64 {vb})",
                    evaled[2].repr, evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                Some(LlvmVal::unit())
            }
            (CollectionKind::Trie, SessionOp::RemoveMut) if evaled.len() == 2 => {
                let ok = self.fw.fresh_reg("tr.trm");
                self.fw.emit(&format!(
                    "{ok} = call i32 @flick_trie_remove_transient_raw(ptr {}, ptr {})",
                    evaled[1].repr, evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::unit())
            }
            (CollectionKind::Trie, SessionOp::ModifyMut) if evaled.len() == 3 => {
                let val_ty = self.modify_value_type(raw_args[1].ty.as_ref());
                let slot = self.fw.fresh_reg("tr.tm.s");
                self.fw.emit_alloca(&slot, "i64");
                let found = self.fw.fresh_reg("tr.tm.f");
                self.fw.emit(&format!(
                    "{found} = call i32 @flick_trie_get_transient_raw(ptr {}, ptr {}, ptr {slot})",
                    evaled[2].repr, evaled[0].repr
                ));
                let cond = self.fw.fresh_reg("tr.tm.c");
                self.fw.emit(&format!("{cond} = icmp ne i32 {found}, 0"));
                let lbl_hit = self.fw.fresh_label("tr.tm.hit");
                let lbl_done = self.fw.fresh_label("tr.tm.done");
                self.fw.emit_term(&format!(
                    "br i1 {cond}, label %{lbl_hit}, label %{lbl_done}"
                ));
                self.fw.start_block(&lbl_hit);
                let old_bits = self.fw.fresh_reg("tr.tm.ob");
                self.fw.emit(&format!("{old_bits} = load i64, ptr {slot}"));
                let old_v = self.unpack_coll_val(&old_bits, val_ty);
                let new_v = lower_closure_call(self, &evaled[1], &[old_v], val_ty);
                let (vk, vb, vr) = self.pack_coll_val(&new_v);
                let ok = self.fw.fresh_reg("tr.tm.ins");
                self.fw.emit(&format!(
                    "{ok} = call i32 @flick_trie_insert_transient_raw(ptr {}, ptr {}, i32 {vk}, i64 {vb})",
                    evaled[2].repr, evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vr);
                self.fw.emit_term(&format!("br label %{lbl_done}"));
                self.fw.start_block(&lbl_done);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                Some(LlvmVal::unit())
            }
            (CollectionKind::Trie, SessionOp::FreezeSession) if evaled.len() == 1 => {
                let res = self.fw.fresh_reg("tr.frz");
                self.fw.emit(&format!(
                    "{res} = call ptr @flick_trie_freeze(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::Ptr, res))
            }
            (CollectionKind::Trie, SessionOp::AbortSession) if evaled.len() == 1 => {
                self.fw.emit(&format!(
                    "call void @flick_trie_abort(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::unit())
            }

            (CollectionKind::HashRing, SessionOp::BeginSession) if evaled.len() == 1 => {
                let h = self.fw.fresh_reg("hr.tr");
                self.fw.emit(&format!(
                    "{h} = call ptr @flick_hashring_begin_transient(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::Ptr, h))
            }
            (CollectionKind::HashRing, SessionOp::AddMut) if evaled.len() == 3 => {
                let (name_v, node_v, weight_repr) = if evaled[0].ty == LlvmType::F64 {
                    (&evaled[1], &evaled[1], evaled[0].repr.clone())
                } else {
                    (&evaled[0], &evaled[1], "1.0".to_owned())
                };
                let (nk, nb, nr) = self.pack_coll_val(node_v);
                let ok = self.fw.fresh_reg("hr.ta");
                self.fw.emit(&format!(
                    "{ok} = call i32 @flick_hashring_add_transient_raw(ptr {}, ptr {}, i32 {nk}, i64 {nb}, double {weight_repr})",
                    evaled[2].repr, name_v.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &nr);
                if evaled[0].ty != LlvmType::F64 {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                }
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                Some(LlvmVal::unit())
            }
            (CollectionKind::HashRing, SessionOp::RemoveMut) if evaled.len() == 2 => {
                let ok = self.fw.fresh_reg("hr.trm");
                self.fw.emit(&format!(
                    "{ok} = call i32 @flick_hashring_remove_transient_raw(ptr {}, ptr {})",
                    evaled[1].repr, evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::unit())
            }
            (CollectionKind::HashRing, SessionOp::FreezeSession) if evaled.len() == 1 => {
                let res = self.fw.fresh_reg("hr.frz");
                self.fw.emit(&format!(
                    "{res} = call ptr @flick_hashring_freeze(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::Ptr, res))
            }
            (CollectionKind::HashRing, SessionOp::AbortSession) if evaled.len() == 1 => {
                self.fw.emit(&format!(
                    "call void @flick_hashring_abort(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::unit())
            }
            _ => None,
        }
    }
}
