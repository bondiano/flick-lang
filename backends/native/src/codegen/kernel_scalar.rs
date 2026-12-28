//! Kernel foreign dispatcher plus `List`, bitwise, numeric conversion, `show`,
//! and `defect` `"flick:rt"` intrinsics for `flick/native`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, Lang, TypeRef};

use super::CodegenError;
use super::closure::lower_closure_call;
use super::collections::{
    collection_elem_layout, collection_item_type, emit_array_element_load, emit_array_element_store,
};
use super::expr::FnLower;
use super::numeric::{LlvmVal, emit_shift};
use super::ownership::{collect_used_locals, emit_release_val};
use super::runtime_calls::TAG_LIST;
use super::types::{LlvmType, lang_of};

impl FnLower<'_> {
    /// Borrow-aware fast path for read-only collection kernels so fused scalar
    /// loops emit zero retain/release traffic per iteration (`#2561`).
    pub(super) fn try_lower_borrowed_kernel_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        args: &[&SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if fmod != "flick:rt" {
            return Ok(None);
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
            "listLength" if args.len() == 1 => {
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

    /// Attempts to lower a `"flick:rt"` or `"flick:String"` kernel foreign call.
    /// Returns `Some(val)` if handled, or `None` to let the caller fall back to WIT.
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
        let Some((fmod, fname)) = self.lookup_foreign_binding(module, name) else {
            return Ok(None);
        };

        if let Some(val) = self.try_lower_par_foreign(&fmod, &fname, evaled, raw_args, whole)? {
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
        if let Some(val) =
            self.try_lower_owned_array_foreign(&fmod, &fname, evaled, raw_args, ret_ty)
        {
            return Ok(Some(val));
        }
        Ok(self.try_lower_list_and_scalar_foreign(&fmod, &fname, evaled, raw_args, ret_ty))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches List, bitwise, numeric conversion, show, and defect kernel intrinsics"
    )]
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
                let (idx, list_val, list_expr) = if evaled[0].ty == LlvmType::Ptr {
                    (&evaled[1], &evaled[0], raw_args[0])
                } else {
                    (&evaled[0], &evaled[1], raw_args[1])
                };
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
                    emit_array_element_load(this, list_val, idx, elem_ty, elem_size, elem_kind)
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, list_val);
                Some(out)
            }
            "listInitialize" if evaled.len() == 2 => {
                self.rt.require_array(self.mw);
                let n_raw = &evaled[0];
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
                let arr = self.fw.fresh_reg("liarr");
                self.fw.emit(&format!(
                    "{arr} = call ptr @flick_array_new(i32 {clen}, i32 {clen}, i32 {elem_size}, i32 {elem_kind}, i16 {TAG_LIST})"
                ));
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

            "bitAnd" if evaled.len() == 2 => {
                let r = self.fw.fresh_reg("band");
                self.fw.emit(&format!(
                    "{r} = and {} {}, {}",
                    evaled[0].ty.ir_name(),
                    evaled[0].repr,
                    evaled[1].repr
                ));
                Some(LlvmVal::new(evaled[0].ty, r))
            }
            "bitOr" if evaled.len() == 2 => {
                let r = self.fw.fresh_reg("bor");
                self.fw.emit(&format!(
                    "{r} = or {} {}, {}",
                    evaled[0].ty.ir_name(),
                    evaled[0].repr,
                    evaled[1].repr
                ));
                Some(LlvmVal::new(evaled[0].ty, r))
            }
            "bitXor" if evaled.len() == 2 => {
                let r = self.fw.fresh_reg("bxor");
                self.fw.emit(&format!(
                    "{r} = xor {} {}, {}",
                    evaled[0].ty.ir_name(),
                    evaled[0].repr,
                    evaled[1].repr
                ));
                Some(LlvmVal::new(evaled[0].ty, r))
            }
            "bitNot" if evaled.len() == 1 => {
                let r = self.fw.fresh_reg("bnot");
                self.fw.emit(&format!(
                    "{r} = xor {} {}, -1",
                    evaled[0].ty.ir_name(),
                    evaled[0].repr
                ));
                Some(LlvmVal::new(evaled[0].ty, r))
            }
            "shiftLeft" if evaled.len() == 2 => Some(emit_shift(
                &mut self.fw,
                evaled[0].ty,
                "shl",
                &evaled[0].repr,
                &evaled[1].repr,
            )),
            "shiftRight" if evaled.len() == 2 => Some(emit_shift(
                &mut self.fw,
                evaled[0].ty,
                "ashr",
                &evaled[0].repr,
                &evaled[1].repr,
            )),
            "shiftRightUnsignedInt" if evaled.len() == 2 => Some(emit_shift(
                &mut self.fw,
                evaled[0].ty,
                "lshr",
                &evaled[0].repr,
                &evaled[1].repr,
            )),
            "toInt8" | "toInt16" | "toInt32" | "intTruncate" | "toInt64" | "toUInt8"
            | "toUInt16" | "toUInt32" | "toUInt64" | "toFloat32" | "toFloat64"
                if evaled.len() == 1 =>
            {
                Some(self.emit_numeric_convert(fname, &evaled[0], raw_args[0].ty.as_ref()))
            }
            "show" | "showInt64" | "showUInt64" | "stringFromNumber" if evaled.len() == 1 => {
                self.rt.require_utf16(self.mw);
                let out = self.fw.fresh_reg("shw");
                if fname == "showUInt64" {
                    let v = self.coerce(evaled[0].clone(), LlvmType::I64);
                    self.fw.emit(&format!(
                        "{out} = call ptr @flick_utf16_from_u64(i64 {})",
                        v.repr
                    ));
                } else {
                    let v = self.coerce(evaled[0].clone(), LlvmType::I64);
                    self.fw.emit(&format!(
                        "{out} = call ptr @flick_utf16_from_i64(i64 {})",
                        v.repr
                    ));
                }
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "defect" if evaled.len() == 1 => {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                self.emit_destroy_all_arenas();
                self.rt.require_trap(self.mw);
                self.fw.emit("call void @llvm.trap()");
                self.fw.emit_term("unreachable");
                let rty = ret_ty.map_or(LlvmType::I32, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                Some(LlvmVal::new(rty, rty.zero_lit()))
            }
            _ => None,
        }
    }

    fn emit_numeric_convert(
        &mut self,
        op: &str,
        src: &LlvmVal,
        src_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let src_unsigned = src_ty.is_some_and(|t| {
            matches!(
                &**t,
                IrType::Named { module, name, .. }
                    if matches!(
                        lang_of(self.program, module, name),
                        Some(Lang::UInt8 | Lang::UInt16 | Lang::UInt32 | Lang::UInt64)
                    )
            )
        });
        let (target, target_unsigned) = match op {
            "toInt8" => (LlvmType::I8, false),
            "toInt16" => (LlvmType::I16, false),
            "toInt64" => (LlvmType::I64, false),
            "toUInt8" => (LlvmType::I8, true),
            "toUInt16" => (LlvmType::I16, true),
            "toUInt32" => (LlvmType::I32, true),
            "toUInt64" => (LlvmType::I64, true),
            "toFloat32" => (LlvmType::F32, false),
            "toFloat64" => (LlvmType::F64, false),
            _ => (LlvmType::I32, false),
        };
        if src.ty == target {
            return src.clone();
        }
        let r = self.fw.fresh_reg("cvt");
        match (src.ty, target) {
            (LlvmType::F32, LlvmType::F64) => {
                self.fw
                    .emit(&format!("{r} = fpext float {} to double", src.repr));
            }
            (LlvmType::F64, LlvmType::F32) => {
                self.fw
                    .emit(&format!("{r} = fptrunc double {} to float", src.repr));
            }
            (LlvmType::F32 | LlvmType::F64, t) if t.int_bits().is_some() => {
                let inst = if target_unsigned { "fptoui" } else { "fptosi" };
                self.fw.emit(&format!(
                    "{r} = {inst} {} {} to {}",
                    src.ty.ir_name(),
                    src.repr,
                    t.ir_name()
                ));
            }
            (s, LlvmType::F32 | LlvmType::F64) if s.int_bits().is_some() => {
                let inst = if src_unsigned { "uitofp" } else { "sitofp" };
                self.fw.emit(&format!(
                    "{r} = {inst} {} {} to {}",
                    s.ir_name(),
                    src.repr,
                    target.ir_name()
                ));
            }
            (s, t) if s.int_bits().is_some() && t.int_bits().is_some() => {
                let sb = s.int_bits().unwrap_or(32);
                let tb = t.int_bits().unwrap_or(32);
                let inst = if sb < tb {
                    if src_unsigned { "zext" } else { "sext" }
                } else {
                    "trunc"
                };
                self.fw.emit(&format!(
                    "{r} = {inst} {} {} to {}",
                    s.ir_name(),
                    src.repr,
                    t.ir_name()
                ));
            }
            _ => return self.coerce(src.clone(), target),
        }
        LlvmVal::new(target, r)
    }
}
