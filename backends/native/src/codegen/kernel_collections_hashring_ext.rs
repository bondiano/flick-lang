//! Extended `HashRing` (`get_shards`, options, `key_fn` extraction) kernel
//! lowering for `flick/native` (`#2563`).

use std::slice;

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::closure::lower_closure_call;
use super::collections::{collection_elem_layout, emit_array_element_load, emit_raw_data_store};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_LIST;
use super::types::LlvmType;
use super::unboxed::{emit_extract_unboxed_field, emit_test_unboxed_tag, emit_unbox_value};

impl FnLower<'_> {
    pub(super) fn lower_hashring_get_shards(
        &mut self,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_collections(self.mw);
        self.rt.require_array(self.mw);
        self.mw.declare_extern(
            "flick_hashring_get_shards",
            "declare noalias ptr @flick_hashring_get_shards(ptr nocapture readonly, i32, i32, i32) nounwind",
        );
        let node_ref = match raw_args[1].ty.as_deref() {
            Some(IrType::Named { args, .. }) => args.first(),
            _ => None,
        };
        let (storage_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            node_ref,
            self.rt.profile.pointer_bits,
        );
        let ptr_sz = if self.rt.profile.pointer_bits == 32 {
            4
        } else {
            8
        };
        let (c_size, c_kind) = if elem_kind == 2 {
            (ptr_sz, 1)
        } else {
            (elem_size, elem_kind)
        };
        let arr = self.fw.fresh_reg("hr.sh");
        self.fw.emit(&format!(
            "{arr} = call ptr @flick_hashring_get_shards(ptr {}, i32 {}, i32 {c_size}, i32 {c_kind})",
            evaled[1].repr, evaled[0].repr
        ));
        let ok = self.fw.fresh_reg("hr.shok");
        self.fw.emit(&format!("{ok} = icmp ne ptr {arr}, null"));
        let out = self.emit_cond_option(&ok, ret_ty, |this| {
            let boxed_arr = LlvmVal::new(LlvmType::Ptr, arr.clone());
            if elem_kind != 2 {
                return boxed_arr;
            }
            let len = this.fw.fresh_reg("hr.sln");
            this.fw.emit(&format!(
                "{len} = call i32 @flick_array_len(ptr {})",
                boxed_arr.repr
            ));
            let flat = this.emit_array_new_for_layout(
                &len, &len, storage_ty, elem_size, elem_kind, TAG_LIST, "hr.sf",
            );
            let fdata = this.fw.fresh_reg("hr.sfd");
            this.fw
                .emit(&format!("{fdata} = call ptr @flick_array_data(ptr {flat})"));
            let ip = this.fw.fresh_reg("hr.sip");
            this.fw.emit_alloca(&ip, "i32");
            this.fw.emit(&format!("store i32 0, ptr {ip}"));
            let lc = this.fw.fresh_label("hr.sc");
            let lb = this.fw.fresh_label("hr.sb");
            let ld = this.fw.fresh_label("hr.sd");
            this.fw.emit_term(&format!("br label %{lc}"));
            this.fw.start_block(&lc);
            let i = this.fw.fresh_reg("hr.si");
            let lt = this.fw.fresh_reg("hr.slt");
            this.fw.emit(&format!("{i} = load i32, ptr {ip}"));
            this.fw.emit(&format!("{lt} = icmp slt i32 {i}, {len}"));
            this.fw
                .emit_term(&format!("br i1 {lt}, label %{lb}, label %{ld}"));
            this.fw.start_block(&lb);
            let iv = LlvmVal::new(LlvmType::I32, i.clone());
            let bp = emit_array_element_load(this, &boxed_arr, &iv, LlvmType::Ptr, ptr_sz, 1);
            let unb = emit_unbox_value(
                this.catalog,
                this.mw,
                this.rt,
                &mut this.fw,
                &bp,
                storage_ty,
                true,
            );
            emit_raw_data_store(this, &fdata, &iv, &unb, elem_size);
            let ni = this.fw.fresh_reg("hr.sni");
            this.fw.emit(&format!("{ni} = add i32 {i}, 1"));
            this.fw.emit(&format!("store i32 {ni}, ptr {ip}"));
            this.fw.emit_term(&format!("br label %{lc}"));
            this.fw.start_block(&ld);
            emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, &boxed_arr);
            LlvmVal::new(LlvmType::Ptr, flat)
        });
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
        out
    }

    /// Extracts an `Option Int` or `Option Float` field at offset 0 of a
    /// 1-field options record (`{ baseWeight : Option Int }` / `{ weight : Option Float }`).
    pub(super) fn extract_opt_scalar_from_opts_record(
        &mut self,
        opts: &LlvmVal,
        payload_ty: LlvmType,
        default_lit: &str,
    ) -> String {
        let opt_val = if let LlvmType::Agg(rec_id) = opts.ty {
            emit_extract_unboxed_field(self.catalog, &mut self.fw, opts, rec_id, 0, 0)
        } else {
            self.rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, opts, &[LlvmType::Ptr], 0)
        };
        let some_tag = self.option_ctor_tag_pub("Some").unwrap_or(0);
        let (is_some, payload) = if let LlvmType::Agg(opt_id) = opt_val.ty {
            let cond =
                emit_test_unboxed_tag(self.catalog, &mut self.fw, &opt_val, opt_id, some_tag);
            let pay = emit_extract_unboxed_field(
                self.catalog,
                &mut self.fw,
                &opt_val,
                opt_id,
                some_tag,
                0,
            );
            (cond, self.coerce(pay, payload_ty))
        } else {
            let tg = self.rt.emit_load_ctor_tag(&mut self.fw, &opt_val);
            let cond = self.fw.fresh_reg("optf.c");
            self.fw
                .emit(&format!("{cond} = icmp eq i32 {}, {some_tag}", tg.repr));
            let lbl_s = self.fw.fresh_label("optf.s");
            let lbl_n = self.fw.fresh_label("optf.n");
            let lbl_j = self.fw.fresh_label("optf.j");
            self.fw
                .emit_term(&format!("br i1 {cond}, label %{lbl_s}, label %{lbl_n}"));
            self.fw.start_block(&lbl_s);
            let p = self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                &opt_val,
                &[payload_ty],
                0,
            );
            let pc = self.coerce(p, payload_ty);
            let sb = self.fw.current_block.clone();
            self.fw.emit_term(&format!("br label %{lbl_j}"));
            self.fw.start_block(&lbl_n);
            let nb = self.fw.current_block.clone();
            self.fw.emit_term(&format!("br label %{lbl_j}"));
            self.fw.start_block(&lbl_j);
            let res = self.fw.fresh_reg("optf.r");
            self.fw.emit(&format!(
                "{res} = phi {} [ {}, %{sb} ], [ {default_lit}, %{nb} ]",
                payload_ty.ir_name(),
                pc.repr
            ));
            return res;
        };
        let sel = self.fw.fresh_reg("optf.sel");
        self.fw.emit(&format!(
            "{sel} = select i1 {}, {} {}, {} {default_lit}",
            is_some.repr,
            payload_ty.ir_name(),
            payload.repr,
            payload_ty.ir_name()
        ));
        sel
    }

    /// Resolves a node's string key using the ring's stored `key_fn` closure
    /// when non-null, or returns `node` directly (retained) when `key_fn == null`.
    pub(super) fn resolve_hashring_node_key(
        &mut self,
        ring_or_handle: &LlvmVal,
        node: &LlvmVal,
        node_ir_ty: Option<&TypeRef>,
        is_transient: bool,
    ) -> LlvmVal {
        let kf_sym = if is_transient {
            self.mw.declare_extern(
                "flick_hashring_transient_key_fn",
                "declare ptr @flick_hashring_transient_key_fn(ptr nocapture readonly) nounwind willreturn",
            );
            "flick_hashring_transient_key_fn"
        } else {
            self.mw.declare_extern(
                "flick_hashring_key_fn",
                "declare ptr @flick_hashring_key_fn(ptr nocapture readonly) nounwind willreturn",
            );
            "flick_hashring_key_fn"
        };
        let kf = self.fw.fresh_reg("hr.kf");
        self.fw.emit(&format!(
            "{kf} = call ptr @{kf_sym}(ptr {})",
            ring_or_handle.repr
        ));
        let kf_val = LlvmVal::new(LlvmType::Ptr, kf.clone());
        if node.ty != LlvmType::Ptr {
            if self.catalog.is_managed(node.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, node);
            }
            let boxed_node = self.emit_box_large_agg_if_needed(node.clone(), node_ir_ty);
            return lower_closure_call(self, &kf_val, slice::from_ref(&boxed_node), LlvmType::Ptr);
        }
        let has_kf = self.fw.fresh_reg("hr.hkf");
        self.fw.emit(&format!("{has_kf} = icmp ne ptr {kf}, null"));
        let l_call = self.fw.fresh_label("hr.kfc");
        let l_id = self.fw.fresh_label("hr.kfi");
        let l_done = self.fw.fresh_label("hr.kfd");
        self.fw
            .emit_term(&format!("br i1 {has_kf}, label %{l_call}, label %{l_id}"));
        self.fw.start_block(&l_call);
        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, node);
        let boxed_node = self.emit_box_large_agg_if_needed(node.clone(), node_ir_ty);
        let called = lower_closure_call(self, &kf_val, slice::from_ref(&boxed_node), LlvmType::Ptr);
        let cb = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_done}"));
        self.fw.start_block(&l_id);
        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, node);
        let ib = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_done}"));
        self.fw.start_block(&l_done);
        let out = self.fw.fresh_reg("hr.kn");
        self.fw.emit(&format!(
            "{out} = phi ptr [ {}, %{cb} ], [ {}, %{ib} ]",
            called.repr, node.repr
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }
}
