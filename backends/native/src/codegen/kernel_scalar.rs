//! Kernel foreign dispatcher plus scalar, list, bitwise, `show`, and `defect` intrinsics.

use std::collections::BTreeSet;

use flick_backend_support::specialize::SpecExpr;
use flick_ir::TypeRef;

use super::CodegenError;
use super::closure::lower_closure_call;
use super::collections::{
    collection_elem_layout, collection_item_type, emit_array_element_load, emit_array_element_store,
};
use super::expr::FnLower;
use super::kernel_collections_trie_ext::extract_trie_keys_with_prefix_args;
use super::numeric::{LlvmVal, emit_shift};
use super::ownership::{collect_used_locals, emit_release_val};
use super::runtime_calls::TAG_LIST;
use super::types::LlvmType;

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches borrowed scalar/collection kernels"
    )]
    pub(super) fn try_lower_borrowed_kernel_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        args: &[&SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if (fmod == "flick:rt" && fname == "hashMapModify"
            || fmod == "flick:HashMap" && fname == "flickModify")
            && args.len() == 3
            && let Some(val) =
                self.try_lower_hamt_modify_direct(args[0], args[1], args[2], live_after)?
        {
            return Ok(Some(val));
        }
        if fmod == "flick:Stream"
            && matches!(fname, "flickRunFold" | "flickRunFoldEffect")
            && args.len() == 3
            && let Some(val) =
                self.try_lower_fused_stream_fold(args[0], args[1], args[2], whole, live_after)?
        {
            return Ok(Some(val));
        }
        if fmod != "flick:rt" {
            return Ok(None);
        }
        if let Some(val) = self.try_lower_borrowed_ref_op(fname, args, whole, live_after)? {
            return Ok(Some(val));
        }
        if let Some(val) = self.try_lower_borrowed_schema_case(fname, args, live_after)? {
            return Ok(Some(val));
        }
        match fname {
            "listInitialize" if args.len() == 2 => {
                self.try_lower_direct_list_initialize(args[0], args[1], whole, live_after)
            }
            "bytesLength" if args.len() == 1 => {
                self.rt.require_bytes(self.mw);
                let (bs, rel) = self.borrow_expr(args[0], live_after)?;
                let out = self.fw.fresh_reg("blen");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_bytes_len(ptr {})",
                    bs.repr
                ));
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &bs);
                }
                Ok(Some(LlvmVal::new(LlvmType::I32, out)))
            }
            "bytesAt" if args.len() == 2 => {
                self.rt.require_bytes(self.mw);
                let mut idx_live = live_after.clone();
                collect_used_locals(args[1], &self.direct_closures, &mut idx_live);
                let idx = self.lower_expr_live(args[0], &idx_live)?;
                let (bs, rel) = self.borrow_expr(args[1], live_after)?;
                let out = self.fw.fresh_reg("bat");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_bytes_at(ptr {}, i32 {})",
                    bs.repr, idx.repr
                ));
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &bs);
                }
                Ok(Some(LlvmVal::new(LlvmType::I32, out)))
            }
            "ownedArraySliceLength" if args.len() == 1 => {
                self.rt.require_array(self.mw);
                let (sl, rel) = self.borrow_expr(args[0], live_after)?;
                let len = self.fw.fresh_reg("oslen");
                self.fw.emit(&format!(
                    "{len} = call i32 @flick_owned_len(ptr {})",
                    sl.repr
                ));
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &sl);
                }
                Ok(Some(LlvmVal::new(LlvmType::I32, len)))
            }
            "ownedArraySliceGet" if args.len() == 2 => {
                self.rt.require_array(self.mw);
                let mut sl_live = live_after.clone();
                collect_used_locals(args[1], &self.direct_closures, &mut sl_live);
                let (sl, rel) = self.borrow_expr(args[0], &sl_live)?;
                let idx = self.lower_expr_live(args[1], live_after)?;
                let elem_ref = collection_item_type(args[0].ty.as_ref()).or(whole.ty.as_ref());
                let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                let loaded = self.emit_owned_elem_load(&sl, &idx, elem_ty, elem_size, elem_kind);
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &sl);
                }
                Ok(Some(loaded))
            }
            "trieSize" if args.len() == 1 => self.try_lower_trie_size_fused(args[0], live_after),
            "listLength" if args.len() == 1 => {
                if let Some((prefix_e, trie_e)) = extract_trie_keys_with_prefix_args(args[0]) {
                    return self
                        .lower_trie_count_with_prefix(prefix_e, trie_e, live_after)
                        .map(Some);
                }
                self.rt.require_array(self.mw);
                let (xs, rel) = self.borrow_expr(args[0], live_after)?;
                let out = self.fw.fresh_reg("llen");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_array_len(ptr {})",
                    xs.repr
                ));
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
                }
                Ok(Some(LlvmVal::new(LlvmType::I32, out)))
            }
            _ => Ok(None),
        }
    }

    /// Lowers kernel foreign calls; returns `None` to fall back to WIT.
    pub(super) fn try_lower_kernel_foreign(
        &mut self,
        module: &str,
        name: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let ret_ty = whole.ty.as_ref();
        if let Some(val) = self.try_lower_transient_foreign(module, name, evaled, raw_args, ret_ty)
        {
            return Ok(Some(val));
        }
        if let Some(val) = self.try_lower_std_ext_foreign(module, name, evaled, raw_args, whole) {
            return Ok(Some(val));
        }
        let Some((fmod, fname)) = self.lookup_foreign_binding(module, name) else {
            return Ok(None);
        };

        if let Some(val) = self.try_lower_atomic_foreign(&fmod, &fname, evaled, whole)? {
            return Ok(Some(val));
        }
        if let Some(val) = self.try_lower_syncref_foreign(&fmod, &fname, evaled, raw_args, whole)? {
            return Ok(Some(val));
        }
        if let Some(val) =
            self.try_lower_arena_pool_foreign(&fmod, &fname, evaled, raw_args, whole)?
        {
            return Ok(Some(val));
        }
        if let Some(val) = self.try_lower_http_foreign(&fmod, &fname, evaled, raw_args, whole)? {
            return Ok(Some(val));
        }
        if let Some(val) = self.try_lower_layer_foreign(&fmod, &fname, evaled, raw_args, whole)? {
            return Ok(Some(val));
        }
        if let Some(val) =
            self.try_lower_cause_or_exit_foreign(&fmod, &fname, evaled, raw_args, whole)?
        {
            return Ok(Some(val));
        }
        if let Some(val) =
            self.try_lower_effect_err_foreign(&fmod, &fname, evaled, raw_args, whole)?
        {
            return Ok(Some(val));
        }
        if let Some(val) = self.try_lower_file_foreign(&fmod, &fname, evaled, whole)? {
            return Ok(Some(val));
        }
        if let Some(val) =
            self.try_lower_record_dict_foreign(&fmod, &fname, evaled, raw_args, ret_ty)
        {
            return Ok(Some(val));
        }
        if let Some(val) = self.try_lower_par_foreign(&fmod, &fname, evaled, raw_args, whole)? {
            return Ok(Some(val));
        }
        if let Some(val) = self
            .try_lower_schema_foreign(&fmod, &fname, evaled, raw_args, whole)
            .or_else(|| self.try_lower_schema_rt_foreign(&fmod, &fname, evaled, raw_args, whole))
            .or_else(|| {
                self.try_lower_json_patch_arb_foreign(&fmod, &fname, evaled, raw_args, whole)
            })
        {
            return Ok(Some(val));
        }
        if let Some(val) =
            self.try_lower_persistent_collections_foreign(&fmod, &fname, evaled, raw_args, ret_ty)
        {
            return Ok(Some(val));
        }
        if let Some(val) = self.try_lower_string_or_bytes_foreign(&fmod, &fname, evaled, whole) {
            return Ok(Some(val));
        }
        if let Some(val) = self.try_lower_std_data_foreign(&fmod, &fname, evaled, raw_args, whole) {
            return Ok(Some(val));
        }
        if let Some(val) =
            self.try_lower_owned_array_foreign(&fmod, &fname, evaled, raw_args, ret_ty)
        {
            return Ok(Some(val));
        }
        if let Some(val) = self.try_lower_seq_foreign(&fmod, &fname, evaled, raw_args, ret_ty) {
            return Ok(Some(val));
        }
        Ok(self.try_lower_list_and_scalar_foreign(&fmod, &fname, evaled, raw_args, ret_ty))
    }

    #[expect(clippy::too_many_lines, reason = "dispatches List/scalar intrinsics")]
    fn try_lower_list_and_scalar_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> Option<LlvmVal> {
        if fmod == "flick:rt"
            && let Some(val) = self.try_lower_prim_instance_kernel(
                fname,
                evaled,
                raw_args.first().and_then(|a| a.ty.as_ref()),
            )
        {
            return Some(val);
        }
        if fmod != "flick:rt" {
            return None;
        }
        match fname {
            "listLength" if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                let out = self.fw.fresh_reg("llen");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_array_len(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::I32, out))
            }
            "listGet" if evaled.len() == 2 => {
                self.rt.require_array(self.mw);
                let list_first = super::adt_eq::is_list_type(self.program, raw_args[0].ty.as_ref())
                    || (evaled[0].ty == LlvmType::Ptr && evaled[1].ty != LlvmType::Ptr);
                let (idx_raw, list_val, list_expr) = if list_first {
                    (&evaled[1], &evaled[0], raw_args[0])
                } else {
                    (&evaled[0], &evaled[1], raw_args[1])
                };
                let idx = self.coerce(idx_raw.clone(), LlvmType::I32);
                let elem_ref = collection_item_type(list_expr.ty.as_ref());
                let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                let len = self.fw.fresh_reg("lglen");
                let ge0 = self.fw.fresh_reg("lgge");
                let ltl = self.fw.fresh_reg("lglt");
                let ok = self.fw.fresh_reg("lgok");
                self.fw.emit(&format!(
                    "{len} = call i32 @flick_array_len(ptr {})",
                    list_val.repr
                ));
                self.fw
                    .emit(&format!("{ge0} = icmp sge i32 {}, 0", idx.repr));
                self.fw
                    .emit(&format!("{ltl} = icmp slt i32 {}, {len}", idx.repr));
                self.fw.emit(&format!("{ok} = and i1 {ge0}, {ltl}"));
                let out = self.emit_cond_option(&ok, ret_ty, |this| {
                    emit_array_element_load(this, list_val, &idx, elem_ty, elem_size, elem_kind)
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, list_val);
                Some(out)
            }
            "listInitialize" if evaled.len() == 2 => {
                self.rt.require_array(self.mw);
                let n_raw = self.coerce(evaled[0].clone(), LlvmType::I32);
                let cb = &evaled[1];
                let elem_ref = collection_item_type(ret_ty);
                let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                let neg = self.fw.fresh_reg("lineg");
                let clen = self.fw.fresh_reg("lilen");
                self.fw
                    .emit(&format!("{neg} = icmp slt i32 {}, 0", n_raw.repr));
                self.fw.emit(&format!(
                    "{clen} = select i1 {neg}, i32 0, i32 {}",
                    n_raw.repr
                ));
                let arr = self.emit_array_new_for_layout(
                    &clen, &clen, elem_ty, elem_size, elem_kind, TAG_LIST, "liarr",
                );
                let arr_val = LlvmVal::new(LlvmType::Ptr, arr);
                let idx_slot = self.fw.fresh_reg("li.i");
                self.fw.emit_alloca(&idx_slot, "i32");
                self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
                let lbl_c = self.fw.fresh_label("li.cond");
                let lbl_b = self.fw.fresh_label("li.body");
                let lbl_d = self.fw.fresh_label("li.done");
                self.fw.emit_term(&format!("br label %{lbl_c}"));
                self.fw.start_block(&lbl_c);
                let i_reg = self.fw.fresh_reg("li.idx");
                self.fw.emit(&format!("{i_reg} = load i32, ptr {idx_slot}"));
                let cmp = self.fw.fresh_reg("li.cmp");
                self.fw
                    .emit(&format!("{cmp} = icmp ult i32 {i_reg}, {clen}"));
                self.fw
                    .emit_term(&format!("br i1 {cmp}, label %{lbl_b}, label %{lbl_d}"));
                self.fw.start_block(&lbl_b);
                let tmark = self.wasm_temps_mark();
                self.wasm_push_temp(&arr_val);
                self.wasm_push_temp(cb);
                let item = lower_closure_call(
                    self,
                    cb,
                    &[LlvmVal::new(LlvmType::I32, i_reg.clone())],
                    elem_ty,
                );
                self.emit_wasm_err_check(true);
                self.wasm_truncate_temps(tmark);
                emit_array_element_store(
                    self,
                    &arr_val,
                    &LlvmVal::new(LlvmType::I32, i_reg.clone()),
                    item,
                    elem_ty,
                    elem_size,
                    elem_kind,
                );
                let nxt = self.fw.fresh_reg("li.nxt");
                self.fw.emit(&format!("{nxt} = add nuw i32 {i_reg}, 1"));
                self.fw.emit(&format!("store i32 {nxt}, ptr {idx_slot}"));
                self.fw.emit_term(&format!("br label %{lbl_c}"));
                self.fw.start_block(&lbl_d);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, cb);
                Some(arr_val)
            }

            "bitAnd" | "bitOr" | "bitXor" | "int64BitAnd" | "int64BitOr" | "int64BitXor"
                if evaled.len() == 2 =>
            {
                let op = match fname {
                    "bitAnd" | "int64BitAnd" => "and",
                    "bitOr" | "int64BitOr" => "or",
                    _ => "xor",
                };
                let ty = int_bit_ty(fname, evaled[0].ty);
                let (a, b) = (
                    self.coerce(evaled[0].clone(), ty),
                    self.coerce(evaled[1].clone(), ty),
                );
                let r = self.fw.fresh_reg("bit");
                self.fw.emit(&format!(
                    "{r} = {op} {} {}, {}",
                    ty.ir_name(),
                    a.repr,
                    b.repr
                ));
                Some(LlvmVal::new(ty, r))
            }
            "bitNot" | "int64BitNot" if evaled.len() == 1 => {
                let ty = int_bit_ty(fname, evaled[0].ty);
                let a = self.coerce(evaled[0].clone(), ty);
                let r = self.fw.fresh_reg("bnot");
                self.fw
                    .emit(&format!("{r} = xor {} {}, -1", ty.ir_name(), a.repr));
                Some(LlvmVal::new(ty, r))
            }
            "shiftLeft" | "shiftRight" | "shiftRightUnsignedInt" if evaled.len() == 2 => {
                let op = match fname {
                    "shiftLeft" => "shl",
                    "shiftRight" => "ashr",
                    _ => "lshr",
                };
                let ty = int_bit_ty(fname, evaled[0].ty);
                let (a, b) = (
                    self.coerce(evaled[0].clone(), ty),
                    self.coerce(evaled[1].clone(), ty),
                );
                Some(emit_shift(&mut self.fw, ty, op, &a.repr, &b.repr))
            }
            "int64ShiftLeft" | "int64ShiftRight" | "int64ShiftRightUnsigned"
                if evaled.len() == 2 =>
            {
                let op = match fname {
                    "int64ShiftLeft" => "shl",
                    "int64ShiftRight" => "ashr",
                    _ => "lshr",
                };
                let lhs = self.coerce(evaled[0].clone(), LlvmType::I64);
                let amt = self.coerce(evaled[1].clone(), LlvmType::I32);
                let amt64 = self.fw.fresh_reg("shz");
                self.fw
                    .emit(&format!("{amt64} = zext i32 {} to i64", amt.repr));
                Some(emit_shift(
                    &mut self.fw,
                    LlvmType::I64,
                    op,
                    &lhs.repr,
                    &amt64,
                ))
            }
            "toBigInt" if evaled.len() == 1 => {
                Some(self.emit_int_to_bigint(&evaled[0], raw_args[0].ty.as_ref()))
            }
            "bigintFromNumber" if evaled.len() == 1 => {
                Some(self.emit_bigint_from_number(&evaled[0], ret_ty))
            }
            "toInt8" | "toInt16" | "toInt32" | "intTruncate" | "toInt64" | "toUInt8"
            | "toUInt16" | "toUInt32" | "toUInt64" | "toFloat32" | "toFloat64"
                if evaled.len() == 1 =>
            {
                Some(self.emit_numeric_convert(fname, &evaled[0], raw_args[0].ty.as_ref()))
            }
            "show" | "showInt64" | "showUInt64" | "stringFromNumber" if evaled.len() == 1 => {
                Some(self.emit_show_prim(fname, &evaled[0], raw_args[0].ty.as_ref()))
            }
            "defect" | "flickTodo" | "flickAssert"
                if evaled.len() == 1 || (fname == "flickAssert" && evaled.len() == 2) =>
            {
                Some(self.emit_defect_or_assert(fname, evaled, ret_ty))
            }
            _ => None,
        }
    }
}

fn int_bit_ty(fname: &str, ty: LlvmType) -> LlvmType {
    if fname.starts_with("int64") {
        LlvmType::I64
    } else if ty.int_bits().is_some() {
        ty
    } else {
        LlvmType::I32
    }
}
