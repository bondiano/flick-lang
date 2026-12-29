//! `"flick:rt"` `OwnedArray` and `Slice` kernel intrinsics for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::collections::{collection_elem_layout, collection_item_type, emit_array_element_store};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_ARRAY;
use super::types::LlvmType;

impl FnLower<'_> {
    /// Lowers `"flick:rt"` `ownedArray*` kernel calls.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches canonical OwnedArray and Slice kernel primitives"
    )]
    pub(super) fn try_lower_owned_array_foreign(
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
            "ownedArrayMake" if evaled.len() == 2 => {
                self.rt.require_array(self.mw);
                let elem_ref = collection_item_type(ret_ty).or(raw_args[1].ty.as_ref());
                let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                let neg = self.fw.fresh_reg("oaneg");
                let clen = self.fw.fresh_reg("oalen");
                self.fw
                    .emit(&format!("{neg} = icmp slt i32 {}, 0", evaled[0].repr));
                self.fw.emit(&format!(
                    "{clen} = select i1 {neg}, i32 0, i32 {}",
                    evaled[0].repr
                ));
                let backing = self.emit_array_new_for_layout(
                    &clen, &clen, elem_ty, elem_size, elem_kind, TAG_ARRAY, "oabak",
                );
                let bval = LlvmVal::new(LlvmType::Ptr, backing);
                let idx_slot = self.fw.fresh_reg("oam.i");
                self.fw.emit_alloca(&idx_slot, "i32");
                self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
                let lbl_c = self.fw.fresh_label("oam.cond");
                let lbl_b = self.fw.fresh_label("oam.body");
                let lbl_d = self.fw.fresh_label("oam.done");
                self.fw.emit_term(&format!("br label %{lbl_c}"));
                self.fw.start_block(&lbl_c);
                let i_reg = self.fw.fresh_reg("oam.idx");
                self.fw.emit(&format!("{i_reg} = load i32, ptr {idx_slot}"));
                let cmp = self.fw.fresh_reg("oam.cmp");
                self.fw
                    .emit(&format!("{cmp} = icmp ult i32 {i_reg}, {clen}"));
                self.fw
                    .emit_term(&format!("br i1 {cmp}, label %{lbl_b}, label %{lbl_d}"));
                self.fw.start_block(&lbl_b);
                let fill = if elem_kind == 1 {
                    let boxed = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &boxed);
                    boxed
                } else {
                    let c = self.coerce(evaled[1].clone(), elem_ty);
                    if elem_kind == 2 {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &c);
                    }
                    c
                };
                emit_array_element_store(
                    self,
                    &bval,
                    &LlvmVal::new(LlvmType::I32, i_reg.clone()),
                    fill,
                    elem_ty,
                    elem_size,
                    elem_kind,
                );
                let nxt = self.fw.fresh_reg("oam.nxt");
                self.fw.emit(&format!("{nxt} = add nuw i32 {i_reg}, 1"));
                self.fw.emit(&format!("store i32 {nxt}, ptr {idx_slot}"));
                self.fw.emit_term(&format!("br label %{lbl_c}"));
                self.fw.start_block(&lbl_d);
                if self.catalog.is_managed(evaled[1].ty) {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                }
                let oa = self.fw.fresh_reg("oa");
                self.fw.emit(&format!(
                    "{oa} = call ptr @flick_owned_new(ptr {}, i32 0, i32 {clen})",
                    bval.repr
                ));
                Some(LlvmVal::new(LlvmType::Ptr, oa))
            }
            "ownedArrayFromList" if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                let backing = self.fw.fresh_reg("oafl.b");
                let len = self.fw.fresh_reg("oafl.len");
                let oa = self.fw.fresh_reg("oafl");
                self.fw.emit(&format!(
                    "{backing} = call ptr @flick_array_clone(ptr {}, i16 {TAG_ARRAY})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                self.fw
                    .emit(&format!("{len} = call i32 @flick_array_len(ptr {backing})"));
                self.fw.emit(&format!(
                    "{oa} = call ptr @flick_owned_new(ptr {backing}, i32 0, i32 {len})"
                ));
                Some(LlvmVal::new(LlvmType::Ptr, oa))
            }
            "ownedArrayLength" if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                let len = self.fw.fresh_reg("oal");
                self.fw.emit(&format!(
                    "{len} = call i32 @flick_owned_len(ptr {})",
                    evaled[0].repr
                ));
                Some(self.emit_pair(LlvmVal::new(LlvmType::I32, len), evaled[0].clone(), ret_ty))
            }
            "ownedArrayRange" if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                let st = self.fw.fresh_reg("oast");
                let en = self.fw.fresh_reg("oaen");
                self.fw.emit(&format!(
                    "{st} = call i32 @flick_owned_start(ptr {})",
                    evaled[0].repr
                ));
                self.fw.emit(&format!(
                    "{en} = call i32 @flick_owned_end(ptr {})",
                    evaled[0].repr
                ));
                let inner_ty = ret_ty.and_then(|t| match &**t {
                    IrType::Tuple(ts) => ts.first(),
                    _ => None,
                });
                let range_pair = self.emit_pair(
                    LlvmVal::new(LlvmType::I32, st),
                    LlvmVal::new(LlvmType::I32, en),
                    inner_ty,
                );
                Some(self.emit_pair(range_pair, evaled[0].clone(), ret_ty))
            }
            "ownedArrayBackingId" if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                let bak = self.fw.fresh_reg("oabid");
                self.fw.emit(&format!(
                    "{bak} = call ptr @flick_owned_backing(ptr {})",
                    evaled[0].repr
                ));
                emit_retain_val(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &LlvmVal::new(LlvmType::Ptr, bak.clone()),
                );
                Some(self.emit_pair(LlvmVal::new(LlvmType::Ptr, bak), evaled[0].clone(), ret_ty))
            }
            "ownedArraySameBacking" if evaled.len() == 2 => {
                let eq = self.fw.fresh_reg("oasb");
                self.fw.emit(&format!(
                    "{eq} = icmp eq ptr {}, {}",
                    evaled[0].repr, evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Some(LlvmVal::new(LlvmType::I1, eq))
            }
            "ownedArrayGet" if evaled.len() == 2 => {
                self.rt.require_array(self.mw);
                let elem_ref = collection_item_type(raw_args[0].ty.as_ref());
                let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                let loaded = self
                    .emit_owned_elem_load(&evaled[0], &evaled[1], elem_ty, elem_size, elem_kind);
                Some(self.emit_pair(loaded, evaled[0].clone(), ret_ty))
            }
            "ownedArraySet" if evaled.len() == 3 => {
                self.rt.require_array(self.mw);
                let elem_ref =
                    collection_item_type(raw_args[0].ty.as_ref()).or(raw_args[2].ty.as_ref());
                let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                if elem_kind == 2 {
                    let old = self.emit_owned_elem_load(
                        &evaled[0], &evaled[1], elem_ty, elem_size, elem_kind,
                    );
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &old);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &old);
                }
                self.emit_owned_elem_store(
                    &evaled[0],
                    &evaled[1],
                    evaled[2].clone(),
                    elem_ty,
                    elem_size,
                    elem_kind,
                );
                Some(evaled[0].clone())
            }
            "ownedArraySwap" if evaled.len() == 3 => {
                self.rt.require_array(self.mw);
                let elem_ref =
                    collection_item_type(raw_args[0].ty.as_ref()).or(raw_args[2].ty.as_ref());
                let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                let old = self
                    .emit_owned_elem_load(&evaled[0], &evaled[1], elem_ty, elem_size, elem_kind);
                if elem_kind == 2 {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &old);
                }
                self.emit_owned_elem_store(
                    &evaled[0],
                    &evaled[1],
                    evaled[2].clone(),
                    elem_ty,
                    elem_size,
                    elem_kind,
                );
                Some(self.emit_pair(old, evaled[0].clone(), ret_ty))
            }
            "ownedArraySplitAt" if evaled.len() == 2 => {
                self.rt.require_array(self.mw);
                let bak = self.fw.fresh_reg("sp.b");
                let st = self.fw.fresh_reg("sp.st");
                let en = self.fw.fresh_reg("sp.en");
                let mid = self.fw.fresh_reg("sp.mid");
                let left = self.fw.fresh_reg("sp.l");
                let right = self.fw.fresh_reg("sp.r");
                self.fw.emit(&format!(
                    "{bak} = call ptr @flick_owned_backing(ptr {})",
                    evaled[0].repr
                ));
                self.fw.emit(&format!(
                    "{st} = call i32 @flick_owned_start(ptr {})",
                    evaled[0].repr
                ));
                self.fw.emit(&format!(
                    "{en} = call i32 @flick_owned_end(ptr {})",
                    evaled[0].repr
                ));
                self.fw
                    .emit(&format!("{mid} = add i32 {st}, {}", evaled[1].repr));
                let bak_val = LlvmVal::new(LlvmType::Ptr, bak.clone());
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &bak_val);
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &bak_val);
                self.fw.emit(&format!(
                    "{left} = call ptr @flick_owned_new(ptr {bak}, i32 {st}, i32 {mid})"
                ));
                self.fw.emit(&format!(
                    "{right} = call ptr @flick_owned_new(ptr {bak}, i32 {mid}, i32 {en})"
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(self.emit_pair(
                    LlvmVal::new(LlvmType::Ptr, left),
                    LlvmVal::new(LlvmType::Ptr, right),
                    ret_ty,
                ))
            }
            "ownedArrayJoin" if evaled.len() == 2 => {
                self.rt.require_array(self.mw);
                let code = self.fw.fresh_reg("jn.c");
                self.fw.emit(&format!(
                    "{code} = call i32 @flick_owned_join_check(ptr {}, ptr {})",
                    evaled[0].repr, evaled[1].repr
                ));
                let is_ok = self.fw.fresh_reg("jn.ok");
                self.fw.emit(&format!("{is_ok} = icmp eq i32 {code}, 0"));
                let lbl_ok = self.fw.fresh_label("jn.yes");
                let lbl_no = self.fw.fresh_label("jn.no");
                let lbl_done = self.fw.fresh_label("jn.done");
                self.fw
                    .emit_term(&format!("br i1 {is_ok}, label %{lbl_ok}, label %{lbl_no}"));
                self.fw.start_block(&lbl_ok);
                let bak = self.fw.fresh_reg("jn.b");
                let st = self.fw.fresh_reg("jn.st");
                let en = self.fw.fresh_reg("jn.en");
                let merged = self.fw.fresh_reg("jn.m");
                self.fw.emit(&format!(
                    "{bak} = call ptr @flick_owned_backing(ptr {})",
                    evaled[0].repr
                ));
                self.fw.emit(&format!(
                    "{st} = call i32 @flick_owned_start(ptr {})",
                    evaled[0].repr
                ));
                self.fw.emit(&format!(
                    "{en} = call i32 @flick_owned_end(ptr {})",
                    evaled[1].repr
                ));
                emit_retain_val(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &LlvmVal::new(LlvmType::Ptr, bak.clone()),
                );
                self.fw.emit(&format!(
                    "{merged} = call ptr @flick_owned_new(ptr {bak}, i32 {st}, i32 {en})"
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let ok_blk = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{lbl_done}"));

                self.fw.start_block(&lbl_no);
                let no_blk = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{lbl_done}"));

                self.fw.start_block(&lbl_done);
                let out_l = self.fw.fresh_reg("jn.ol");
                let out_r = self.fw.fresh_reg("jn.or");
                self.fw.emit(&format!(
                    "{out_l} = phi ptr [ {merged}, %{ok_blk} ], [ {}, %{no_blk} ]",
                    evaled[0].repr
                ));
                self.fw.emit(&format!(
                    "{out_r} = phi ptr [ null, %{ok_blk} ], [ {}, %{no_blk} ]",
                    evaled[1].repr
                ));
                Some(self.emit_triple(
                    LlvmVal::new(LlvmType::I32, code),
                    LlvmVal::new(LlvmType::Ptr, out_l),
                    LlvmVal::new(LlvmType::Ptr, out_r),
                    ret_ty,
                ))
            }
            "ownedArrayIntoList" | "ownedArraySliceToList" if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                let out = self.fw.fresh_reg("oatol");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_owned_to_list(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "ownedArrayAsSlice" if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                let view = self.fw.fresh_reg("oasl");
                self.fw.emit(&format!(
                    "{view} = call ptr @flick_owned_slice_view(ptr {})",
                    evaled[0].repr
                ));
                Some(self.emit_pair(LlvmVal::new(LlvmType::Ptr, view), evaled[0].clone(), ret_ty))
            }
            "ownedArraySliceLength" if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                let len = self.fw.fresh_reg("oslen");
                self.fw.emit(&format!(
                    "{len} = call i32 @flick_owned_len(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::I32, len))
            }
            "ownedArraySliceOffset" if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                let off = self.fw.fresh_reg("osoff");
                self.fw.emit(&format!(
                    "{off} = call i32 @flick_owned_start(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::new(LlvmType::I32, off))
            }
            "ownedArraySliceBackingId" if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                let bak = self.fw.fresh_reg("osbid");
                self.fw.emit(&format!(
                    "{bak} = call ptr @flick_owned_backing(ptr {})",
                    evaled[0].repr
                ));
                let bak_val = LlvmVal::new(LlvmType::Ptr, bak);
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &bak_val);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(bak_val)
            }
            "ownedArraySliceGet" if evaled.len() == 2 => {
                self.rt.require_array(self.mw);
                let (et, es, ek) = self.owned_elem_layout(raw_args[0].ty.as_ref(), ret_ty);
                let loaded = self.emit_owned_elem_load(&evaled[0], &evaled[1], et, es, ek);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(loaded)
            }
            "ownedArraySliceSet" if evaled.len() == 3 => {
                self.rt.require_array(self.mw);
                let (et, es, ek) =
                    self.owned_elem_layout(raw_args[0].ty.as_ref(), raw_args[2].ty.as_ref());
                self.emit_owned_elem_store(&evaled[0], &evaled[1], evaled[2].clone(), et, es, ek);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Some(LlvmVal::unit())
            }
            _ => None,
        }
    }

    fn owned_elem_layout(
        &mut self,
        container_ty: Option<&TypeRef>,
        fallback_elem: Option<&TypeRef>,
    ) -> (LlvmType, u32, u32) {
        let elem_ref = collection_item_type(container_ty).or(fallback_elem);
        collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        )
    }
}
