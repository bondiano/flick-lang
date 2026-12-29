//! Lazy multi-shot `Seq` constructors/combinators (`flick:rt` `seq*`) and
//! contiguous `List` effect loops (`listFoldEffect`, `listEachEffect`, `listMapEffect`).

use flick_backend_support::specialize::SpecExpr;
use flick_ir::TypeRef;

use super::collections::{collection_elem_layout, collection_item_type};
use super::expr::FnLower;
use super::kernel_par_tramp::pack_to_i64;
use super::numeric::LlvmVal;
use super::types::LlvmType;

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches lazy Seq constructors/combinators and contiguous list*Effect kernels"
    )]
    pub(super) fn try_lower_seq_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> Option<LlvmVal> {
        if fmod != "flick:rt" {
            return None;
        }
        match fname {
            "seqOfList" if evaled.len() == 1 => Some(evaled[0].clone()),
            "seqFrom" if evaled.len() == 1 => {
                self.require_seq_decls();
                let lo = self.coerce(evaled[0].clone(), LlvmType::I32);
                let r = self.fw.fresh_reg("sq.fr");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_range(i32 {}, i32 0, i32 1, i32 0, i32 0)",
                    lo.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqRange" | "seqRangeTo" if evaled.len() == 2 => {
                self.require_seq_decls();
                let lo = self.coerce(evaled[0].clone(), LlvmType::I32);
                let hi = self.coerce(evaled[1].clone(), LlvmType::I32);
                let inc = i32::from(fname == "seqRangeTo");
                let r = self.fw.fresh_reg("sq.rg");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_range(i32 {}, i32 {}, i32 1, i32 1, i32 {inc})",
                    lo.repr, hi.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqRangeBy" if evaled.len() == 3 => {
                self.require_seq_decls();
                let lo = self.coerce(evaled[0].clone(), LlvmType::I32);
                let hi = self.coerce(evaled[1].clone(), LlvmType::I32);
                let step = self.coerce(evaled[2].clone(), LlvmType::I32);
                let r = self.fw.fresh_reg("sq.rb");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_range(i32 {}, i32 {}, i32 {}, i32 1, i32 0)",
                    lo.repr, hi.repr, step.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqRepeat" if evaled.len() == 1 => {
                self.require_seq_decls();
                let elem_ty = self.seq_item_llvm_ty(ret_ty);
                let v = self.coerce(evaled[0].clone(), elem_ty);
                let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                let elem_tag = Self::seq_elem_tag(elem_ty);
                let r = self.fw.fresh_reg("sq.rp");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_repeat(i64 {bits}, i32 {elem_tag})"
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqCycle" if evaled.len() == 1 => {
                self.require_seq_decls();
                let src = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("sq.cy");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_cycle(ptr {})",
                    src.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqIterate" if evaled.len() == 2 => {
                self.require_seq_decls();
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let elem_ty = self.seq_item_llvm_ty(ret_ty);
                let init = self.coerce(evaled[1].clone(), elem_ty);
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], elem_ty, elem_ty);
                let tr = self.emit_seq_u1_tramp(elem_ty, cb_p, cb_r, elem_ty);
                let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &init);
                let elem_tag = Self::seq_elem_tag(elem_ty);
                let r = self.fw.fresh_reg("sq.it");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_iterate(i64 {bits}, i32 {elem_tag}, ptr @{tr}, ptr {})",
                    f.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqUnfold" if evaled.len() == 2 => {
                self.require_seq_decls();
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let st_ty = raw_args[1]
                    .ty
                    .as_ref()
                    .map_or(evaled[1].ty, |t| self.catalog.resolve_type(self.program, t));
                let init = self.coerce(evaled[1].clone(), st_ty);
                let elem_ty = self.seq_item_llvm_ty(ret_ty);
                let elem_tag = Self::seq_elem_tag(elem_ty);
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], st_ty, LlvmType::Ptr);
                let tr = self.emit_seq_unfold_tramp(st_ty, cb_p, cb_r, elem_ty);
                let (bits, st_is_ptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &init);
                let r = self.fw.fresh_reg("sq.uf");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_unfold(i64 {bits}, i32 {st_is_ptr}, ptr @{tr}, ptr {}, i32 {elem_tag})",
                    f.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqAppend" if evaled.len() == 2 => {
                self.require_seq_decls();
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let b = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("sq.ap");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_append(ptr {}, ptr {})",
                    a.repr, b.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqMap" if evaled.len() == 2 => {
                self.require_seq_decls();
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let in_ty = self.seq_item_llvm_ty(raw_args[1].ty.as_ref());
                let out_ty = self.seq_item_llvm_ty(ret_ty);
                let in_wp = Self::seq_want_ptr(in_ty);
                let out_tag = Self::seq_elem_tag(out_ty);
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], in_ty, out_ty);
                let tr = self.emit_seq_u1_tramp(in_ty, cb_p, cb_r, out_ty);
                let r = self.fw.fresh_reg("sq.mp");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_map(ptr {}, ptr @{tr}, ptr {}, i32 {in_wp}, i32 {out_tag})",
                    src.repr, f.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqFilter" | "seqTakeWhile" | "seqDropWhile" if evaled.len() == 2 => {
                self.require_seq_decls();
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let in_ty = self.seq_item_llvm_ty(raw_args[1].ty.as_ref());
                let in_wp = Self::seq_want_ptr(in_ty);
                let (cb_p, _) = self.resolve_cb_param_ret(raw_args[0], in_ty, LlvmType::I1);
                let tr = self.emit_seq_pred_tramp(in_ty, cb_p);
                let sym = match fname {
                    "seqFilter" => "flick_seq_filter",
                    "seqTakeWhile" => "flick_seq_take_while",
                    _ => "flick_seq_drop_while",
                };
                let r = self.fw.fresh_reg("sq.fl");
                self.fw.emit(&format!(
                    "{r} = call ptr @{sym}(ptr {}, ptr @{tr}, ptr {}, i32 {in_wp})",
                    src.repr, f.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqFilterMap" if evaled.len() == 2 => {
                self.require_seq_decls();
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let in_ty = self.seq_item_llvm_ty(raw_args[1].ty.as_ref());
                let out_ty = self.seq_item_llvm_ty(ret_ty);
                let in_wp = Self::seq_want_ptr(in_ty);
                let out_tag = Self::seq_elem_tag(out_ty);
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], in_ty, LlvmType::Ptr);
                let tr = self.emit_seq_opt_tramp(in_ty, cb_p, cb_r, out_ty);
                let r = self.fw.fresh_reg("sq.fm");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_filter_map(ptr {}, ptr @{tr}, ptr {}, i32 {in_wp}, i32 {out_tag})",
                    src.repr, f.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqFlatMap" if evaled.len() == 2 => {
                self.require_seq_decls();
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let in_ty = self.seq_item_llvm_ty(raw_args[1].ty.as_ref());
                let out_ty = self.seq_item_llvm_ty(ret_ty);
                let in_wp = Self::seq_want_ptr(in_ty);
                let out_tag = Self::seq_elem_tag(out_ty);
                let (cb_p, _) = self.resolve_cb_param_ret(raw_args[0], in_ty, LlvmType::Ptr);
                let tr = self.emit_seq_flat_tramp(in_ty, cb_p);
                let r = self.fw.fresh_reg("sq.flm");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_flat_map(ptr {}, ptr @{tr}, ptr {}, i32 {in_wp}, i32 {out_tag})",
                    src.repr, f.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqTake" | "seqDrop" if evaled.len() == 2 => {
                self.require_seq_decls();
                let n = self.coerce(evaled[0].clone(), LlvmType::I32);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let sym = if fname == "seqTake" {
                    "flick_seq_take"
                } else {
                    "flick_seq_drop"
                };
                let r = self.fw.fresh_reg("sq.td");
                self.fw.emit(&format!(
                    "{r} = call ptr @{sym}(ptr {}, i32 {})",
                    src.repr, n.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqZip" if evaled.len() == 2 => {
                self.require_seq_decls();
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let b = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let a_ty = self.seq_item_llvm_ty(raw_args[0].ty.as_ref());
                let b_ty = self.seq_item_llvm_ty(raw_args[1].ty.as_ref());
                let a_wp = Self::seq_want_ptr(a_ty);
                let b_wp = Self::seq_want_ptr(b_ty);
                let pair_ty = self.seq_item_llvm_ty(ret_ty);
                let tr = self.emit_seq_pair_tramp(a_ty, b_ty, pair_ty);
                let r = self.fw.fresh_reg("sq.zp");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_zip_with(ptr {}, ptr {}, ptr @{tr}, ptr null, i32 {a_wp}, i32 {b_wp}, i32 1)",
                    a.repr, b.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqZipWith" | "seqMap2" if evaled.len() == 3 => {
                self.require_seq_decls();
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let a = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let b = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let a_ty = self.seq_item_llvm_ty(raw_args[1].ty.as_ref());
                let b_ty = self.seq_item_llvm_ty(raw_args[2].ty.as_ref());
                let out_ty = self.seq_item_llvm_ty(ret_ty);
                let a_wp = Self::seq_want_ptr(a_ty);
                let b_wp = Self::seq_want_ptr(b_ty);
                let out_tag = Self::seq_elem_tag(out_ty);
                let (cb_p0, cb_p1, cb_r) = self.resolve_cb2_abi(raw_args[0], a_ty, b_ty, out_ty);
                let tr = self.emit_seq_u2_tramp(a_ty, b_ty, cb_p0, cb_p1, cb_r, out_ty);
                let sym = if fname == "seqMap2" {
                    "flick_seq_map2"
                } else {
                    "flick_seq_zip_with"
                };
                let r = self.fw.fresh_reg("sq.zw");
                self.fw.emit(&format!(
                    "{r} = call ptr @{sym}(ptr {}, ptr {}, ptr @{tr}, ptr {}, i32 {a_wp}, i32 {b_wp}, i32 {out_tag})",
                    a.repr, b.repr, f.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqEnumerate" if evaled.len() == 1 => {
                self.require_seq_decls();
                let src = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let in_ty = self.seq_item_llvm_ty(raw_args[0].ty.as_ref());
                let in_wp = Self::seq_want_ptr(in_ty);
                let pair_ty = self.seq_item_llvm_ty(ret_ty);
                let tr = self.emit_seq_pair_tramp(LlvmType::I32, in_ty, pair_ty);
                let r = self.fw.fresh_reg("sq.en");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_enumerate(ptr {}, ptr @{tr}, i32 {in_wp}, i32 1)",
                    src.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqScan" if evaled.len() == 3 => {
                self.require_seq_decls();
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let acc_ty = self.seq_item_llvm_ty(ret_ty);
                let init = self.coerce(evaled[1].clone(), acc_ty);
                let src = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let in_ty = self.seq_item_llvm_ty(raw_args[2].ty.as_ref());
                let in_wp = Self::seq_want_ptr(in_ty);
                let (cb_p0, cb_p1, cb_r) = self.resolve_cb2_abi(raw_args[0], acc_ty, in_ty, acc_ty);
                let tr = self.emit_seq_u2_tramp(acc_ty, in_ty, cb_p0, cb_p1, cb_r, acc_ty);
                let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &init);
                let acc_tag = Self::seq_elem_tag(acc_ty);
                let r = self.fw.fresh_reg("sq.sc");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_seq_scan(ptr {}, i64 {bits}, i32 {acc_tag}, ptr @{tr}, ptr {}, i32 {in_wp})",
                    src.repr, f.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "seqChunks" | "seqWindows" if evaled.len() == 2 => {
                self.require_seq_decls();
                let n = self.coerce(evaled[0].clone(), LlvmType::I32);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let elem_ref = collection_item_type(raw_args[1].ty.as_ref());
                let (e_ty, e_sz, e_kd) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                let (d_ir, r_ir, b_ir, uw_ir) = self.seq_array_hooks(e_ty, e_kd);
                let sym = if fname == "seqChunks" {
                    "flick_seq_chunks"
                } else {
                    "flick_seq_windows"
                };
                let r = self.fw.fresh_reg("sq.cw");
                self.fw.emit(&format!(
                    "{r} = call ptr @{sym}(ptr {}, i32 {}, i32 {e_sz}, i32 {e_kd}, ptr {d_ir}, ptr {r_ir}, ptr {b_ir}, ptr {uw_ir})",
                    src.repr, n.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, r))
            }
            "listFoldEffect" if evaled.len() == 3 => {
                Some(self.lower_list_fold_effect(evaled, raw_args, ret_ty))
            }
            "listEachEffect" if evaled.len() == 2 => {
                Some(self.lower_list_each_effect(evaled, raw_args))
            }
            "listMapEffect" if evaled.len() == 2 => {
                Some(self.lower_list_map_effect(evaled, raw_args, ret_ty))
            }
            _ => self.try_lower_seq_ops_foreign(fname, evaled, raw_args, ret_ty),
        }
    }
}
