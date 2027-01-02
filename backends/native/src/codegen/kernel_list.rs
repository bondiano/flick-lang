//! Direct C99 and dense LLVM loop lowering for hot `List.*` (`range`, `reverse`,
//! `sort`, `filter`, `map`, `zip`) and `BigInt.parse` stdlib calls.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecDict, SpecExpr, SymbolId};
use flick_ir::{IrType, Lang};

use super::CodegenError;
use super::collections::{collection_elem_layout, collection_item_type};
use super::expr::FnLower;
pub(super) use super::kernel_list_cb::{LoopCallback, strip_wrappers};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_LIST;
use super::tail_trampoline::FnSig;
use super::target::TargetKind;
use super::types::{LlvmType, lang_of};

impl FnLower<'_> {
    /// Attempts to lower saturated calls to hot `BigInt.parse` and `List.*`
    /// stdlib routines into dense C99/LLVM loops.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches dense List and BigInt.parse direct call fast paths"
    )]
    pub(super) fn try_lower_list_or_bigint_direct_call(
        &mut self,
        target: &SymbolId,
        dicts: &[SpecDict],
        args: &[&SpecExpr],
        whole: &SpecExpr,
        sig: &FnSig,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let Some(def) = self.specialized.definitions.get(target) else {
            return Ok(None);
        };
        let (mod_name, fn_name) = (def.source.0.as_str(), def.source.1.as_str());
        if self.current_item.as_deref() == Some(target.as_str()) {
            return Ok(None);
        }
        if mod_name == "Instances" {
            return self.try_lower_instance_direct_call(target, dicts, args, live_after);
        }
        if mod_name == "BigInt" && fn_name == "parse" && dicts.is_empty() && args.len() == 1 {
            return self
                .lower_bigint_parse_fast(args[0], whole, live_after)
                .map(Some);
        }
        if mod_name == "Option" && fn_name == "all" && dicts.is_empty() && args.len() == 1 {
            return self
                .lower_option_all_fast(args[0], whole, live_after)
                .map(Some);
        }
        if mod_name == "Option" && fn_name == "with_default" && dicts.is_empty() && args.len() == 2
        {
            return self
                .lower_option_with_default_fast(args[0], args[1], whole, live_after)
                .map(Some);
        }
        if !matches!(mod_name, "List" | "List.Core" | "List.Search") {
            return Ok(None);
        }
        let wasm_safe = self.rt.profile.kind != TargetKind::Wasm32 || !self.fn_may_fail(target);
        match (fn_name, args.len()) {
            ("range", 2) if dicts.is_empty() => {
                let evaled = self.eval_args(args, &sig.params, live_after)?;
                self.rt.require_array(self.mw);
                self.mw.declare_extern(
                    "flick_list_range_i32",
                    "declare noalias ptr @flick_list_range_i32(i32, i32) nounwind willreturn",
                );
                let out = self.fw.fresh_reg("lrng");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_list_range_i32(i32 {}, i32 {})",
                    evaled[0].repr, evaled[1].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("reverse", 1) if dicts.is_empty() => {
                let (xs, rel_xs) = self.borrow_expr(args[0], live_after)?;
                self.rt.require_array(self.mw);
                self.mw.declare_extern(
                    "flick_list_reverse",
                    "declare noalias ptr @flick_list_reverse(ptr nocapture readonly) nounwind willreturn",
                );
                let out = self.fw.fresh_reg("lrev");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_list_reverse(ptr {})",
                    xs.repr
                ));
                if rel_xs {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
                }
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("concat", 1) if dicts.is_empty() => {
                let (xss, rel_xss) = self.borrow_expr(args[0], live_after)?;
                self.rt.require_array(self.mw);
                self.mw.declare_extern(
                    "flick_list_concat",
                    "declare noalias ptr @flick_list_concat(ptr nocapture readonly) nounwind willreturn",
                );
                let out = self.fw.fresh_reg("lcat");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_list_concat(ptr {})",
                    xss.repr
                ));
                if rel_xss {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xss);
                }
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("sort", 1) => {
                let elem_ty = collection_item_type(args[0].ty.as_ref().or(whole.ty.as_ref()));
                let sort_sym = match elem_ty.map(|t| &**t) {
                    Some(IrType::Named { module, name, .. }) => {
                        match lang_of(self.program, module, name) {
                            Some(Lang::Int) => Some("flick_list_sort_i32"),
                            Some(Lang::Float) => Some("flick_list_sort_f64"),
                            Some(Lang::String) => Some("flick_list_sort_utf16"),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                let Some(sort_sym) = sort_sym else {
                    return Ok(None);
                };
                let (xs, rel_xs) = self.borrow_expr(args[0], live_after)?;
                self.rt.require_array(self.mw);
                if sort_sym == "flick_list_sort_utf16" {
                    self.rt.require_utf16(self.mw);
                }
                self.mw.declare_extern(
                    sort_sym,
                    &format!(
                        "declare noalias ptr @{sort_sym}(ptr nocapture readonly) nounwind willreturn"
                    ),
                );
                let out = self.fw.fresh_reg("lsrt");
                self.fw
                    .emit(&format!("{out} = call ptr @{sort_sym}(ptr {})", xs.repr));
                if rel_xs {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
                }
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("filter" | "filter_pure", 2) if dicts.is_empty() && wasm_safe => self
                .lower_list_filter_fast(args[0], args[1], whole, live_after)
                .map(Some),
            ("map" | "map_pure", 2) if dicts.is_empty() && wasm_safe => self
                .lower_list_map_fast(args[0], args[1], whole, live_after)
                .map(Some),
            ("fold_left" | "fold_left_pure", 3) if dicts.is_empty() && wasm_safe => {
                self.try_lower_list_fold_left_fast(args[0], args[1], args[2], whole, live_after)
            }
            ("zip", 2) if dicts.is_empty() => self
                .lower_list_zip_fast(args[0], args[1], whole, live_after)
                .map(Some),
            ("all" | "all_pure", 2) if dicts.is_empty() => {
                if let Some(str_arg) = self.extract_string_chars_arg(args[1]) {
                    return self
                        .lower_list_all_string_chars(args[0], str_arg, live_after)
                        .map(Some);
                }
                self.lower_list_all_fast(args[0], args[1], live_after)
                    .map(Some)
            }
            ("count_by" | "count_by_pure", 2) if dicts.is_empty() => self
                .lower_list_count_by_fast(args[0], args[1], live_after)
                .map(Some),
            _ => Ok(None),
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "single-pass dense List.filter LLVM loop with Perceus ownership"
    )]
    fn lower_list_filter_fast(
        &mut self,
        pred_expr: &SpecExpr,
        list_expr: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut cb_live = live_after.clone();
        collect_used_locals(list_expr, &self.direct_closures, &mut cb_live);
        let cb = self.prepare_unary_callback(pred_expr, &cb_live)?;
        let mut xs_live = live_after.clone();
        if let LoopCallback::DirectLambda(dc) = &cb {
            for (cname, _) in &dc.captures {
                xs_live.insert(cname.clone());
            }
        }
        let (xs, rel_xs) = self.borrow_expr(list_expr, &xs_live)?;
        let elem_ref = collection_item_type(list_expr.ty.as_ref().or(whole.ty.as_ref()));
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
        self.mw.declare_extern(
            "flick_array_set_len",
            "declare void @flick_array_set_len(ptr, i32) nounwind willreturn",
        );
        let len = self.fw.fresh_reg("lf.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            xs.repr
        ));
        let out_arr = self.emit_array_new_for_layout(
            &len, &len, storage_ty, elem_size, elem_kind, TAG_LIST, "lf.out",
        );
        let out_val = LlvmVal::new(LlvmType::Ptr, out_arr.clone());
        let xs_data = self.hoist_array_data(&xs.repr, "lf.xd");
        let xs_ek = self.hoist_array_elem_kind(&xs.repr, elem_kind, "lf.ek");
        let out_data = self.hoist_array_data(&out_arr, "lf.od");
        let i_slot = self.fw.fresh_reg("lf.ip");
        let o_slot = self.fw.fresh_reg("lf.op");
        self.fw.emit_alloca(&i_slot, "i32");
        self.fw.emit_alloca(&o_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {i_slot}"));
        self.fw.emit(&format!("store i32 0, ptr {o_slot}"));
        let l_cond = self.fw.fresh_label("lf.c");
        let l_body = self.fw.fresh_label("lf.b");
        let l_keep = self.fw.fresh_label("lf.k");
        let l_skip = self.fw.fresh_label("lf.s");
        let l_next = self.fw.fresh_label("lf.n");
        let l_done = self.fw.fresh_label("lf.d");
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_cond);
        let i = self.fw.fresh_reg("lf.i");
        let lt = self.fw.fresh_reg("lf.lt");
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
        if self.catalog.is_managed(el.ty) {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &el);
        }
        let ok = self.invoke_unary_callback(&cb, el.clone(), LlvmType::I1);
        self.fw.emit_term(&format!(
            "br i1 {}, label %{l_keep}, label %{l_skip}",
            ok.repr
        ));
        self.fw.start_block(&l_keep);
        let oi = self.fw.fresh_reg("lf.oi");
        self.fw.emit(&format!("{oi} = load i32, ptr {o_slot}"));
        let oiv = LlvmVal::new(LlvmType::I32, oi.clone());
        self.store_elem_hoisted(&out_data, &oiv, el.clone(), storage_ty, elem_size);
        let noi = self.fw.fresh_reg("lf.noi");
        self.fw.emit(&format!("{noi} = add i32 {oi}, 1"));
        self.fw.emit(&format!("store i32 {noi}, ptr {o_slot}"));
        self.fw.emit_term(&format!("br label %{l_next}"));
        self.fw.start_block(&l_skip);
        if self.catalog.is_managed(el.ty) {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &el);
        }
        self.fw.emit_term(&format!("br label %{l_next}"));
        self.fw.start_block(&l_next);
        let ni = self.fw.fresh_reg("lf.ni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {i_slot}"));
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_done);
        let final_len = self.fw.fresh_reg("lf.fl");
        self.fw
            .emit(&format!("{final_len} = load i32, ptr {o_slot}"));
        self.fw.emit(&format!(
            "call void @flick_array_set_len(ptr {out_arr}, i32 {final_len})"
        ));
        if rel_xs {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
        }
        self.finish_unary_callback(cb);
        Ok(out_val)
    }

    fn lower_list_map_fast(
        &mut self,
        fn_expr: &SpecExpr,
        list_expr: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut cb_live = live_after.clone();
        collect_used_locals(list_expr, &self.direct_closures, &mut cb_live);
        let cb = self.prepare_unary_callback(fn_expr, &cb_live)?;
        let mut xs_live = live_after.clone();
        if let LoopCallback::DirectLambda(dc) = &cb {
            for (cname, _) in &dc.captures {
                xs_live.insert(cname.clone());
            }
        }
        let (xs, rel_xs) = self.borrow_expr(list_expr, &xs_live)?;
        let in_ref = collection_item_type(list_expr.ty.as_ref());
        let in_ty = in_ref.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let (in_storage, in_bytes, in_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            in_ref,
            self.rt.profile.pointer_bits,
        );
        let out_ref = collection_item_type(whole.ty.as_ref());
        let out_ty = out_ref.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let (out_storage, out_bytes, out_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            out_ref,
            self.rt.profile.pointer_bits,
        );
        self.rt.require_array(self.mw);
        let len = self.fw.fresh_reg("lm.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            xs.repr
        ));
        let out_arr = self.emit_array_new_for_layout(
            &len,
            &len,
            out_storage,
            out_bytes,
            out_kind,
            TAG_LIST,
            "lm.out",
        );
        let out_val = LlvmVal::new(LlvmType::Ptr, out_arr);
        let in_data = self.hoist_array_data(&xs.repr, "lm.id");
        let in_ek = self.hoist_array_elem_kind(&xs.repr, in_kind, "lm.ek");
        let out_data = self.hoist_array_data(&out_val.repr, "lm.od");
        let i_slot = self.fw.fresh_reg("lm.ip");
        self.fw.emit_alloca(&i_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {i_slot}"));
        let l_cond = self.fw.fresh_label("lm.c");
        let l_body = self.fw.fresh_label("lm.b");
        let l_done = self.fw.fresh_label("lm.d");
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_cond);
        let i = self.fw.fresh_reg("lm.i");
        let lt = self.fw.fresh_reg("lm.lt");
        self.fw.emit(&format!("{i} = load i32, ptr {i_slot}"));
        self.fw.emit(&format!("{lt} = icmp slt i32 {i}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {lt}, label %{l_body}, label %{l_done}"));
        self.fw.start_block(&l_body);
        let iv = LlvmVal::new(LlvmType::I32, i.clone());
        let el = self.load_elem_hoisted(
            &xs,
            &in_data,
            in_ek.as_deref(),
            &iv,
            in_storage,
            in_ty,
            in_bytes,
            in_kind,
        );
        let mapped = self.invoke_unary_callback(&cb, el, out_ty);
        self.store_elem_hoisted(&out_data, &iv, mapped, out_storage, out_bytes);
        let ni = self.fw.fresh_reg("lm.ni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {i_slot}"));
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_done);
        if rel_xs {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
        }
        self.finish_unary_callback(cb);
        Ok(out_val)
    }
}
