//! Lazy `Seq` consumers (`to_list`, `fold`, `each`, `any`, `all`, `find`, `first`).

use flick_backend_support::specialize::SpecExpr;
use flick_ir::TypeRef;

use super::collections::{collection_elem_layout, collection_item_type};
use super::expr::FnLower;
use super::kernel_par_tramp::{pack_to_i64, unpack_from_i64};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::LlvmType;

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches lazy Seq consumers (to_list, fold, each, any, all, find, first)"
    )]
    pub(super) fn try_lower_seq_ops_foreign(
        &mut self,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> Option<LlvmVal> {
        match fname {
            "seqToList" if evaled.len() == 1 => {
                let src = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                Some(self.emit_seq_to_list(&src, ret_ty))
            }
            "seqFold" | "seqFoldEffect" if evaled.len() == 3 => {
                self.require_seq_decls();
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let acc_ty =
                    ret_ty.map_or(evaled[1].ty, |t| self.catalog.resolve_type(self.program, t));
                let init = self.coerce(evaled[1].clone(), acc_ty);
                let src = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let in_ty = self.seq_item_llvm_ty(raw_args[2].ty.as_ref());
                let in_wp = Self::seq_want_ptr(in_ty);
                let (cb_p0, cb_p1, cb_r) = self.resolve_cb2_abi(raw_args[0], acc_ty, in_ty, acc_ty);
                let tr = self.emit_seq_u2_tramp(acc_ty, in_ty, cb_p0, cb_p1, cb_r, acc_ty);
                let (bits, acc_is_ptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &init);
                let out_bits = self.fw.fresh_reg("sq.fd");
                self.fw.emit(&format!(
                    "{out_bits} = call i64 @flick_seq_fold(ptr {}, i64 {bits}, i32 {acc_is_ptr}, ptr @{tr}, ptr {}, i32 {in_wp})",
                    src.repr, f.repr
                ));
                Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &out_bits,
                    acc_ty,
                    false,
                ))
            }
            "seqEachEffect" if evaled.len() == 2 => {
                self.require_seq_decls();
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let in_ty = self.seq_item_llvm_ty(raw_args[1].ty.as_ref());
                let in_wp = Self::seq_want_ptr(in_ty);
                let (cb_p, _) = self.resolve_cb_param_ret(raw_args[0], in_ty, LlvmType::I32);
                let tr = self.emit_seq_each_tramp(in_ty, cb_p);
                self.fw.emit(&format!(
                    "call void @flick_seq_each(ptr {}, ptr @{tr}, ptr {}, i32 {in_wp})",
                    src.repr, f.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &f);
                Some(LlvmVal::unit())
            }
            "seqAny" | "seqAll" if evaled.len() == 2 => {
                self.require_seq_decls();
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let in_ty = self.seq_item_llvm_ty(raw_args[1].ty.as_ref());
                let in_wp = Self::seq_want_ptr(in_ty);
                let (cb_p, _) = self.resolve_cb_param_ret(raw_args[0], in_ty, LlvmType::I1);
                let tr = self.emit_seq_pred_tramp(in_ty, cb_p);
                let sym = if fname == "seqAny" {
                    "flick_seq_any"
                } else {
                    "flick_seq_all"
                };
                let r = self.fw.fresh_reg("sq.aa");
                self.fw.emit(&format!(
                    "{r} = call i32 @{sym}(ptr {}, ptr @{tr}, ptr {}, i32 {in_wp})",
                    src.repr, f.repr
                ));
                let b = self.fw.fresh_reg("sq.aab");
                self.fw.emit(&format!("{b} = icmp ne i32 {r}, 0"));
                Some(LlvmVal::new(LlvmType::I1, b))
            }
            "seqFind" if evaled.len() == 2 => {
                self.require_seq_decls();
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let in_ty = self.seq_item_llvm_ty(raw_args[1].ty.as_ref());
                let in_wp = Self::seq_want_ptr(in_ty);
                let (cb_p, _) = self.resolve_cb_param_ret(raw_args[0], in_ty, LlvmType::I1);
                let tr = self.emit_seq_pred_tramp(in_ty, cb_p);
                let out_slot = self.fw.fresh_reg("sq.fdo");
                self.fw.emit_alloca(&out_slot, "i64");
                self.fw.emit(&format!("store i64 0, ptr {out_slot}"));
                let ok_i = self.fw.fresh_reg("sq.fok");
                self.fw.emit(&format!(
                    "{ok_i} = call i32 @flick_seq_find(ptr {}, ptr @{tr}, ptr {}, i32 {in_wp}, ptr {out_slot})",
                    src.repr, f.repr
                ));
                let ok = self.fw.fresh_reg("sq.fokb");
                self.fw.emit(&format!("{ok} = icmp ne i32 {ok_i}, 0"));
                Some(self.emit_cond_option(&ok, ret_ty, |this| {
                    let bits = this.fw.fresh_reg("sq.fv");
                    this.fw.emit(&format!("{bits} = load i64, ptr {out_slot}"));
                    unpack_from_i64(
                        this.catalog,
                        this.mw,
                        this.rt,
                        &mut this.fw,
                        &bits,
                        in_ty,
                        false,
                    )
                }))
            }
            "seqFirst" if evaled.len() == 1 => {
                self.require_seq_decls();
                let src = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let in_ty = self.seq_item_llvm_ty(raw_args[0].ty.as_ref());
                let out_wp = Self::seq_want_ptr(in_ty);
                let out_slot = self.fw.fresh_reg("sq.f1o");
                self.fw.emit_alloca(&out_slot, "i64");
                self.fw.emit(&format!("store i64 0, ptr {out_slot}"));
                let ok_i = self.fw.fresh_reg("sq.f1k");
                self.fw.emit(&format!(
                    "{ok_i} = call i32 @flick_seq_first(ptr {}, i32 {out_wp}, ptr {out_slot})",
                    src.repr
                ));
                let ok = self.fw.fresh_reg("sq.f1kb");
                self.fw.emit(&format!("{ok} = icmp ne i32 {ok_i}, 0"));
                Some(self.emit_cond_option(&ok, ret_ty, |this| {
                    let bits = this.fw.fresh_reg("sq.f1v");
                    this.fw.emit(&format!("{bits} = load i64, ptr {out_slot}"));
                    unpack_from_i64(
                        this.catalog,
                        this.mw,
                        this.rt,
                        &mut this.fw,
                        &bits,
                        in_ty,
                        false,
                    )
                }))
            }
            _ => None,
        }
    }

    pub(super) fn emit_seq_to_list(&mut self, src: &LlvmVal, ret_ty: Option<&TypeRef>) -> LlvmVal {
        self.require_seq_decls();
        let elem_ref = collection_item_type(ret_ty);
        let (e_ty, e_sz, e_kd) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        let (d_ir, r_ir, b_ir, uw_ir) = self.seq_array_hooks(e_ty, e_kd);
        let out = self.fw.fresh_reg("sq.tl");
        self.fw.emit(&format!(
            "{out} = call ptr @flick_seq_to_list(ptr {}, i32 {e_sz}, i32 {e_kd}, ptr {d_ir}, ptr {r_ir}, ptr {b_ir}, ptr {uw_ir})",
            src.repr
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }
}
