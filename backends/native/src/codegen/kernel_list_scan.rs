//! Direct dense LLVM loop lowering for `BigInt.parse`, `List.all`, `List.count_by`,
//! and zero-allocation `List.all pred (String.chars text)` UTF-16 code-point fusion.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};

use super::CodegenError;
use super::collections::{collection_elem_layout, collection_item_type};
use super::expr::FnLower;
use super::kernel_list::strip_wrappers;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
use super::runtime_calls::TAG_ADT;
use super::types::LlvmType;
use super::unboxed::emit_construct_unboxed;

impl FnLower<'_> {
    pub(super) fn lower_bigint_parse_fast(
        &mut self,
        arg: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let (s, rel_s) = self.borrow_expr(arg, live_after)?;
        self.rt.require_bigint(self.mw);
        let bi = self.fw.fresh_reg("bip.v");
        self.fw.emit(&format!(
            "{bi} = call ptr @flick_bigint_parse_utf16(ptr {})",
            s.repr
        ));
        if rel_s {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
        }
        let ok = self.fw.fresh_reg("bip.ok");
        self.fw.emit(&format!("{ok} = icmp ne ptr {bi}, null"));
        let ret_ty = whole.ty.as_ref().map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let l_some = self.fw.fresh_label("bip.s");
        let l_none = self.fw.fresh_label("bip.n");
        let l_end = self.fw.fresh_label("bip.e");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{l_some}, label %{l_none}"));
        self.fw.start_block(&l_some);
        let bi_val = LlvmVal::new(LlvmType::Ptr, bi);
        let some_v = match ret_ty {
            LlvmType::Agg(id) => {
                emit_construct_unboxed(self.catalog, &mut self.fw, id, 1, &[bi_val])
            }
            _ => self.rt.emit_heap_aggregate(
                self.mw,
                &mut self.fw,
                self.catalog,
                TAG_ADT,
                1,
                &[bi_val],
            ),
        };
        let end_some = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_none);
        let none_v = match ret_ty {
            LlvmType::Agg(id) => emit_construct_unboxed(self.catalog, &mut self.fw, id, 0, &[]),
            _ => self.emit_static_nullary_adt(0),
        };
        let end_none = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let res = self.fw.fresh_reg("bip.res");
        self.fw.emit(&format!(
            "{res} = phi {} [ {}, %{end_some} ], [ {}, %{end_none} ]",
            ret_ty.ir_name(),
            some_v.repr,
            none_v.repr
        ));
        Ok(LlvmVal::new(ret_ty, res))
    }

    pub(super) fn extract_string_chars_arg<'e>(&self, expr: &'e SpecExpr) -> Option<&'e SpecExpr> {
        let stripped = strip_wrappers(expr);
        let SpecExprKind::App { func, arg, .. } = &stripped.kind else {
            return None;
        };
        let SpecExprKind::CallDirect { target, dicts } = &strip_wrappers(func).kind else {
            return None;
        };
        if !dicts.is_empty() {
            return None;
        }
        let def = self.specialized.definitions.get(target)?;
        (def.source.0 == "String" && def.source.1 == "chars").then_some(arg.as_ref())
    }

    /// Fuses `List.all pred (String.chars text)` into a zero-allocation loop over
    /// UTF-16 code points using a stack-allocated `FLICK_FLAG_STATIC` 1-char string.
    #[expect(
        clippy::too_many_lines,
        reason = "zero-alloc UTF-16 List.all(String.chars) loop"
    )]
    pub(super) fn lower_list_all_string_chars(
        &mut self,
        pred_expr: &SpecExpr,
        str_expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut cb_live = live_after.clone();
        collect_used_locals(str_expr, &self.direct_closures, &mut cb_live);
        let cb = self.prepare_unary_callback(pred_expr, &cb_live)?;
        let (s, rel_s) = self.borrow_expr(str_expr, live_after)?;
        self.rt.require_utf16(self.mw);
        let len = self.fw.fresh_reg("lac.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_utf16_len(ptr {})",
            s.repr
        ));
        let stk = self.fw.fresh_reg("lac.stk");
        let i_slot = self.fw.fresh_reg("lac.ip");
        let res_slot = self.fw.fresh_reg("lac.rp");
        self.fw
            .emit_alloca(&stk, "{ %flick_header, i32, i32, [3 x i16] }");
        self.fw.emit_alloca(&i_slot, "i32");
        self.fw.emit_alloca(&res_slot, "i1");
        let hdr_sz = if self.rt.profile.pointer_bits == 32 {
            34
        } else {
            38
        };
        self.fw.emit(&format!(
            "store %flick_header {{ i32 -1, i16 2, i16 1, i32 {hdr_sz}, i32 0, ptr null }}, ptr {stk}"
        ));
        let rsv_p = self.fw.fresh_reg("lac.rsv");
        self.fw.emit(&format!(
            "{rsv_p} = getelementptr inbounds {{ %flick_header, i32, i32, [3 x i16] }}, ptr {stk}, i32 0, i32 2"
        ));
        self.fw.emit(&format!("store i32 0, ptr {rsv_p}"));
        let len_p = self.fw.fresh_reg("lac.lp");
        let u0_p = self.fw.fresh_reg("lac.u0");
        let u1_p = self.fw.fresh_reg("lac.u1");
        let u2_p = self.fw.fresh_reg("lac.u2");
        self.fw.emit(&format!(
            "{len_p} = getelementptr inbounds {{ %flick_header, i32, i32, [3 x i16] }}, ptr {stk}, i32 0, i32 1"
        ));
        self.fw.emit(&format!(
            "{u0_p} = getelementptr inbounds {{ %flick_header, i32, i32, [3 x i16] }}, ptr {stk}, i32 0, i32 3, i32 0"
        ));
        self.fw.emit(&format!(
            "{u1_p} = getelementptr inbounds {{ %flick_header, i32, i32, [3 x i16] }}, ptr {stk}, i32 0, i32 3, i32 1"
        ));
        self.fw.emit(&format!(
            "{u2_p} = getelementptr inbounds {{ %flick_header, i32, i32, [3 x i16] }}, ptr {stk}, i32 0, i32 3, i32 2"
        ));
        self.fw.emit(&format!("store i16 0, ptr {u2_p}"));
        self.fw.emit(&format!("store i32 0, ptr {i_slot}"));
        self.fw.emit(&format!("store i1 true, ptr {res_slot}"));

        let l_cond = self.fw.fresh_label("lac.c");
        let l_body = self.fw.fresh_label("lac.b");
        let l_sur = self.fw.fresh_label("lac.sur");
        let l_bmp = self.fw.fresh_label("lac.bmp");
        let l_call = self.fw.fresh_label("lac.call");
        let l_fail = self.fw.fresh_label("lac.fail");
        let l_done = self.fw.fresh_label("lac.done");
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_cond);
        let i = self.fw.fresh_reg("lac.i");
        let lt = self.fw.fresh_reg("lac.lt");
        self.fw.emit(&format!("{i} = load i32, ptr {i_slot}"));
        self.fw.emit(&format!("{lt} = icmp slt i32 {i}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {lt}, label %{l_body}, label %{l_done}"));
        self.fw.start_block(&l_body);
        let first_unit = self.fw.fresh_reg("lac.cu");
        self.fw.emit(&format!(
            "{first_unit} = call i16 @flick_utf16_unit_at(ptr {}, i32 {i})",
            s.repr
        ));
        let first_ext = self.fw.fresh_reg("lac.cu32");
        self.fw
            .emit(&format!("{first_ext} = zext i16 {first_unit} to i32"));
        let hi_lo = self.fw.fresh_reg("lac.hl");
        let hi_hi = self.fw.fresh_reg("lac.hh");
        let is_hi = self.fw.fresh_reg("lac.ish");
        let ni1 = self.fw.fresh_reg("lac.ni1");
        let has_next = self.fw.fresh_reg("lac.hn");
        let try_sur = self.fw.fresh_reg("lac.ts");
        self.fw
            .emit(&format!("{hi_lo} = icmp uge i32 {first_ext}, 55296"));
        self.fw
            .emit(&format!("{hi_hi} = icmp ule i32 {first_ext}, 56319"));
        self.fw.emit(&format!("{is_hi} = and i1 {hi_lo}, {hi_hi}"));
        self.fw.emit(&format!("{ni1} = add i32 {i}, 1"));
        self.fw
            .emit(&format!("{has_next} = icmp slt i32 {ni1}, {len}"));
        self.fw
            .emit(&format!("{try_sur} = and i1 {is_hi}, {has_next}"));
        self.fw
            .emit_term(&format!("br i1 {try_sur}, label %{l_sur}, label %{l_bmp}"));
        self.fw.start_block(&l_sur);
        let trail_unit = self.fw.fresh_reg("lac.cu2");
        let trail_ext = self.fw.fresh_reg("lac.c2");
        let lo_lo = self.fw.fresh_reg("lac.ll");
        let lo_hi = self.fw.fresh_reg("lac.lh");
        let is_lo = self.fw.fresh_reg("lac.isl");
        let l_pair = self.fw.fresh_label("lac.pair");
        self.fw.emit(&format!(
            "{trail_unit} = call i16 @flick_utf16_unit_at(ptr {}, i32 {ni1})",
            s.repr
        ));
        self.fw
            .emit(&format!("{trail_ext} = zext i16 {trail_unit} to i32"));
        self.fw
            .emit(&format!("{lo_lo} = icmp uge i32 {trail_ext}, 56320"));
        self.fw
            .emit(&format!("{lo_hi} = icmp ule i32 {trail_ext}, 57343"));
        self.fw.emit(&format!("{is_lo} = and i1 {lo_lo}, {lo_hi}"));
        self.fw
            .emit_term(&format!("br i1 {is_lo}, label %{l_pair}, label %{l_bmp}"));
        self.fw.start_block(&l_pair);
        self.fw.emit(&format!("store i32 2, ptr {len_p}"));
        self.fw.emit(&format!("store i16 {first_unit}, ptr {u0_p}"));
        self.fw.emit(&format!("store i16 {trail_unit}, ptr {u1_p}"));
        let ni2 = self.fw.fresh_reg("lac.ni2");
        self.fw.emit(&format!("{ni2} = add i32 {i}, 2"));
        self.fw.emit(&format!("store i32 {ni2}, ptr {i_slot}"));
        self.fw.emit_term(&format!("br label %{l_call}"));
        self.fw.start_block(&l_bmp);
        self.fw.emit(&format!("store i32 1, ptr {len_p}"));
        self.fw.emit(&format!("store i16 {first_unit}, ptr {u0_p}"));
        self.fw.emit(&format!("store i16 0, ptr {u1_p}"));
        self.fw.emit(&format!("store i32 {ni1}, ptr {i_slot}"));
        self.fw.emit_term(&format!("br label %{l_call}"));
        self.fw.start_block(&l_call);
        let ok = self.invoke_unary_callback(&cb, LlvmVal::new(LlvmType::Ptr, stk), LlvmType::I1);
        self.fw.emit_term(&format!(
            "br i1 {}, label %{l_cond}, label %{l_fail}",
            ok.repr
        ));
        self.fw.start_block(&l_fail);
        self.fw.emit(&format!("store i1 false, ptr {res_slot}"));
        self.fw.emit_term(&format!("br label %{l_done}"));
        self.fw.start_block(&l_done);
        if rel_s {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
        }
        self.finish_unary_callback(cb);
        let out = self.fw.fresh_reg("lac.res");
        self.fw.emit(&format!("{out} = load i1, ptr {res_slot}"));
        Ok(LlvmVal::new(LlvmType::I1, out))
    }

    pub(super) fn lower_list_all_fast(
        &mut self,
        pred_expr: &SpecExpr,
        list_expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut cb_live = live_after.clone();
        collect_used_locals(list_expr, &self.direct_closures, &mut cb_live);
        let cb = self.prepare_unary_callback(pred_expr, &cb_live)?;
        let mut xs_live = live_after.clone();
        if let super::kernel_list::LoopCallback::DirectLambda(dc) = &cb {
            for (cname, _) in &dc.captures {
                xs_live.insert(cname.clone());
            }
        }
        let (xs, rel_xs) = self.borrow_expr(list_expr, &xs_live)?;
        let elem_ref = collection_item_type(list_expr.ty.as_ref());
        let elem_ty = elem_ref.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let (storage_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        self.rt.require_array(self.mw);
        let len = self.fw.fresh_reg("la.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            xs.repr
        ));
        let xs_data = self.hoist_array_data(&xs.repr, "la.xd");
        let xs_ek = self.hoist_array_elem_kind(&xs.repr, elem_kind, "la.ek");
        let i_slot = self.fw.fresh_reg("la.ip");
        let res_slot = self.fw.fresh_reg("la.rp");
        self.fw.emit_alloca(&i_slot, "i32");
        self.fw.emit_alloca(&res_slot, "i1");
        self.fw.emit(&format!("store i32 0, ptr {i_slot}"));
        self.fw.emit(&format!("store i1 true, ptr {res_slot}"));
        let l_cond = self.fw.fresh_label("la.c");
        let l_body = self.fw.fresh_label("la.b");
        let l_next = self.fw.fresh_label("la.n");
        let l_fail = self.fw.fresh_label("la.f");
        let l_done = self.fw.fresh_label("la.d");
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_cond);
        let i = self.fw.fresh_reg("la.i");
        let lt = self.fw.fresh_reg("la.lt");
        self.fw.emit(&format!("{i} = load i32, ptr {i_slot}"));
        self.fw.emit(&format!("{lt} = icmp slt i32 {i}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {lt}, label %{l_body}, label %{l_done}"));
        self.fw.start_block(&l_body);
        let iv = LlvmVal::new(LlvmType::I32, i.clone());
        let el = self.load_elem_hoisted(
            &xs,
            &xs_data,
            xs_ek.as_deref(),
            &iv,
            storage_ty,
            elem_ty,
            elem_size,
            elem_kind,
        );
        let ok = self.invoke_unary_callback(&cb, el, LlvmType::I1);
        self.fw.emit_term(&format!(
            "br i1 {}, label %{l_next}, label %{l_fail}",
            ok.repr
        ));
        self.fw.start_block(&l_next);
        let ni = self.fw.fresh_reg("la.ni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {i_slot}"));
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_fail);
        self.fw.emit(&format!("store i1 false, ptr {res_slot}"));
        self.fw.emit_term(&format!("br label %{l_done}"));
        self.fw.start_block(&l_done);
        if rel_xs {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
        }
        self.finish_unary_callback(cb);
        let out = self.fw.fresh_reg("la.res");
        self.fw.emit(&format!("{out} = load i1, ptr {res_slot}"));
        Ok(LlvmVal::new(LlvmType::I1, out))
    }

    pub(super) fn lower_list_count_by_fast(
        &mut self,
        pred_expr: &SpecExpr,
        list_expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut cb_live = live_after.clone();
        collect_used_locals(list_expr, &self.direct_closures, &mut cb_live);
        let cb = self.prepare_unary_callback(pred_expr, &cb_live)?;
        let mut xs_live = live_after.clone();
        if let super::kernel_list::LoopCallback::DirectLambda(dc) = &cb {
            for (cname, _) in &dc.captures {
                xs_live.insert(cname.clone());
            }
        }
        let (xs, rel_xs) = self.borrow_expr(list_expr, &xs_live)?;
        let elem_ref = collection_item_type(list_expr.ty.as_ref());
        let elem_ty = elem_ref.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let (storage_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        self.rt.require_array(self.mw);
        let len = self.fw.fresh_reg("lc.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            xs.repr
        ));
        let xs_data = self.hoist_array_data(&xs.repr, "lc.xd");
        let xs_ek = self.hoist_array_elem_kind(&xs.repr, elem_kind, "lc.ek");
        let i_slot = self.fw.fresh_reg("lc.ip");
        let acc_slot = self.fw.fresh_reg("lc.ap");
        self.fw.emit_alloca(&i_slot, "i32");
        self.fw.emit_alloca(&acc_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {i_slot}"));
        self.fw.emit(&format!("store i32 0, ptr {acc_slot}"));
        let l_cond = self.fw.fresh_label("lc.c");
        let l_body = self.fw.fresh_label("lc.b");
        let l_done = self.fw.fresh_label("lc.d");
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_cond);
        let i = self.fw.fresh_reg("lc.i");
        let lt = self.fw.fresh_reg("lc.lt");
        self.fw.emit(&format!("{i} = load i32, ptr {i_slot}"));
        self.fw.emit(&format!("{lt} = icmp slt i32 {i}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {lt}, label %{l_body}, label %{l_done}"));
        self.fw.start_block(&l_body);
        let iv = LlvmVal::new(LlvmType::I32, i.clone());
        let el = self.load_elem_hoisted(
            &xs,
            &xs_data,
            xs_ek.as_deref(),
            &iv,
            storage_ty,
            elem_ty,
            elem_size,
            elem_kind,
        );
        let ok = self.invoke_unary_callback(&cb, el, LlvmType::I1);
        let cur = self.fw.fresh_reg("lc.cur");
        let add1 = self.fw.fresh_reg("lc.add");
        let nxt = self.fw.fresh_reg("lc.nxt");
        self.fw.emit(&format!("{cur} = load i32, ptr {acc_slot}"));
        self.fw
            .emit(&format!("{add1} = zext i1 {} to i32", ok.repr));
        self.fw.emit(&format!("{nxt} = add i32 {cur}, {add1}"));
        self.fw.emit(&format!("store i32 {nxt}, ptr {acc_slot}"));
        let ni = self.fw.fresh_reg("lc.ni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {i_slot}"));
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_done);
        if rel_xs {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
        }
        self.finish_unary_callback(cb);
        let out = self.fw.fresh_reg("lc.res");
        self.fw.emit(&format!("{out} = load i32, ptr {acc_slot}"));
        Ok(LlvmVal::new(LlvmType::I32, out))
    }
}
