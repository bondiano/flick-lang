//! Dense single-pass LLVM loop lowering for `List.fold_left` and `Option.all`.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};
use flick_ir::{IrType, TypeRef};

use super::CodegenError;
use super::closure::lower_direct_lambda;
use super::collections::{collection_elem_layout, collection_item_type};
use super::escape::DirectClosure;
use super::expr::FnLower;
use super::kernel_list::strip_wrappers;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_LIST;
use super::types::LlvmType;
use super::unboxed::{emit_extract_unboxed_field, emit_test_unboxed_tag};

enum FoldTarget {
    DirectLambda(DirectClosure),
    DirectFn {
        llvm_name: String,
        p0: LlvmType,
        p1: LlvmType,
        ret: LlvmType,
    },
}

impl FnLower<'_> {
    /// Lowers saturated `List.fold_left` / `List.fold_left_pure` calls whose
    /// callback is a direct 2-arg lambda or 2-arg top-level function into a
    /// tight, zero-closure LLVM loop.
    #[expect(
        clippy::too_many_lines,
        reason = "single-pass dense List.fold_left LLVM loop with exact RC hygiene"
    )]
    pub(super) fn try_lower_list_fold_left_fast(
        &mut self,
        fn_expr: &SpecExpr,
        init_expr: &SpecExpr,
        list_expr: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let stripped = strip_wrappers(fn_expr);
        let target = match &stripped.kind {
            SpecExprKind::Lambda { params, body } if params.len() == 2 => {
                let dc = lower_direct_lambda(self, params, body, stripped)?;
                if dc.may_fail {
                    return Ok(None);
                }
                FoldTarget::DirectLambda(dc)
            }
            SpecExprKind::CallDirect { target, dicts } if dicts.is_empty() => {
                let Some(sig) = self.sigs.get(target) else {
                    return Ok(None);
                };
                if sig.params.len() != 2 || self.fn_may_fail(target) {
                    return Ok(None);
                }
                FoldTarget::DirectFn {
                    llvm_name: sig.llvm_name.clone(),
                    p0: sig.params[0].1,
                    p1: sig.params[1].1,
                    ret: sig.ret,
                }
            }
            _ => return Ok(None),
        };

        let mut init_live = live_after.clone();
        collect_used_locals(list_expr, &self.direct_closures, &mut init_live);
        if let FoldTarget::DirectLambda(dc) = &target {
            for (cname, _) in &dc.captures {
                init_live.insert(cname.clone());
            }
        }
        let acc_ty = whole.ty.as_ref().map_or_else(
            || match &target {
                FoldTarget::DirectLambda(dc) => dc.ret_ty,
                FoldTarget::DirectFn { ret, .. } => *ret,
            },
            |t| self.catalog.resolve_type(self.program, t),
        );
        let init_raw = self.lower_expr_live(init_expr, &init_live)?;
        let init_val = self.coerce(init_raw, acc_ty);

        let mut xs_live = live_after.clone();
        if let FoldTarget::DirectLambda(dc) = &target {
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
        let len = self.fw.fresh_reg("lfl.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            xs.repr
        ));
        let xs_data = self.hoist_array_data(&xs.repr, "lfl.xd");
        let xs_ek = self.hoist_array_elem_kind(&xs.repr, elem_kind, "lfl.ek");
        let i_slot = self.fw.fresh_reg("lfl.ip");
        let acc_slot = self.fw.fresh_reg("lfl.ap");
        self.fw.emit_alloca(&i_slot, "i32");
        self.fw.emit_alloca(&acc_slot, &acc_ty.ir_name());
        self.fw.emit(&format!("store i32 0, ptr {i_slot}"));
        self.fw.emit(&format!(
            "store {} {}, ptr {acc_slot}",
            acc_ty.ir_name(),
            init_val.repr
        ));

        let l_cond = self.fw.fresh_label("lfl.c");
        let l_body = self.fw.fresh_label("lfl.b");
        let l_done = self.fw.fresh_label("lfl.d");
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_cond);
        let i = self.fw.fresh_reg("lfl.i");
        let lt = self.fw.fresh_reg("lfl.lt");
        self.fw.emit(&format!("{i} = load i32, ptr {i_slot}"));
        self.fw.emit(&format!("{lt} = icmp slt i32 {i}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {lt}, label %{l_body}, label %{l_done}"));

        self.fw.start_block(&l_body);
        let cur_acc_reg = self.fw.fresh_reg("lfl.acc");
        self.fw.emit(&format!(
            "{cur_acc_reg} = load {}, ptr {acc_slot}",
            acc_ty.ir_name()
        ));
        let cur_acc = LlvmVal::new(acc_ty, cur_acc_reg);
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

        let next_raw = match &target {
            FoldTarget::DirectLambda(dc) => {
                let mut call_args = String::new();
                for (idx, (cname, cty)) in dc.captures.iter().enumerate() {
                    if idx > 0 {
                        call_args.push_str(", ");
                    }
                    let cv = self
                        .locals
                        .get(cname)
                        .cloned()
                        .unwrap_or_else(LlvmVal::unit);
                    let cc = self.coerce(cv, *cty);
                    if self.catalog.is_managed(cc.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &cc);
                    }
                    let _ = write!(call_args, "{} {}", cc.ty.ir_name(), cc.repr);
                }
                let a0 = self.coerce(cur_acc, dc.param_tys[0]);
                let a1 = self.coerce(el, dc.param_tys[1]);
                if !call_args.is_empty() {
                    call_args.push_str(", ");
                }
                let _ = write!(
                    call_args,
                    "{} {}, {} {}",
                    a0.ty.ir_name(),
                    a0.repr,
                    a1.ty.ir_name(),
                    a1.repr
                );
                let out = self.fw.fresh_reg("lfl.r");
                self.fw.emit(&format!(
                    "{out} = call {} @{}({call_args})",
                    dc.ret_ty.ir_name(),
                    dc.llvm_name
                ));
                LlvmVal::new(dc.ret_ty, out)
            }
            FoldTarget::DirectFn {
                llvm_name,
                p0,
                p1,
                ret,
            } => {
                let a0 = self.coerce(cur_acc, *p0);
                let a1 = self.coerce(el, *p1);
                let out = self.fw.fresh_reg("lfl.r");
                self.fw.emit(&format!(
                    "{out} = call {} @{llvm_name}({} {}, {} {})",
                    ret.ir_name(),
                    a0.ty.ir_name(),
                    a0.repr,
                    a1.ty.ir_name(),
                    a1.repr
                ));
                LlvmVal::new(*ret, out)
            }
        };
        let next_acc = self.coerce(next_raw, acc_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {acc_slot}",
            acc_ty.ir_name(),
            next_acc.repr
        ));
        let ni = self.fw.fresh_reg("lfl.ni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {i_slot}"));
        self.fw.emit_term(&format!("br label %{l_cond}"));

        self.fw.start_block(&l_done);
        if rel_xs {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
        }
        let final_acc = self.fw.fresh_reg("lfl.res");
        self.fw.emit(&format!(
            "{final_acc} = load {}, ptr {acc_slot}",
            acc_ty.ir_name()
        ));
        Ok(Some(LlvmVal::new(acc_ty, final_acc)))
    }

    /// Lowers `Option.all : List (Option a) -> Option (List a)` into a single-pass
    /// allocation-tight LLVM loop with clean early-exit RC cleanup on `None`.
    #[expect(
        clippy::too_many_lines,
        reason = "single-pass Option.all LLVM loop with early-exit partial-array cleanup"
    )]
    pub(super) fn lower_option_all_fast(
        &mut self,
        list_expr: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let (xs, rel_xs) = self.borrow_expr(list_expr, live_after)?;
        let opt_ref = collection_item_type(list_expr.ty.as_ref());
        let opt_ty = opt_ref.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let (in_storage, in_bytes, in_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            opt_ref,
            self.rt.profile.pointer_bits,
        );
        let inner_ref: Option<&TypeRef> = opt_ref.and_then(|t| match &**t {
            IrType::Named { args, .. } => args.first(),
            _ => None,
        });
        let inner_ty = inner_ref.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let (out_storage, out_bytes, out_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            inner_ref,
            self.rt.profile.pointer_bits,
        );
        self.rt.require_array(self.mw);
        self.mw.declare_extern(
            "flick_array_set_len",
            "declare void @flick_array_set_len(ptr, i32) nounwind willreturn",
        );
        let len = self.fw.fresh_reg("oa.len");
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
            "oa.out",
        );
        let out_val = LlvmVal::new(LlvmType::Ptr, out_arr.clone());
        let i_slot = self.fw.fresh_reg("oa.ip");
        self.fw.emit_alloca(&i_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {i_slot}"));

        let some_tag = self.option_ctor_tag_pub("Some").unwrap_or(0);
        let ret_ty = whole.ty.as_ref().map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let l_cond = self.fw.fresh_label("oa.c");
        let l_body = self.fw.fresh_label("oa.b");
        let l_some = self.fw.fresh_label("oa.s");
        let l_none = self.fw.fresh_label("oa.n");
        let l_ok = self.fw.fresh_label("oa.ok");
        let l_join = self.fw.fresh_label("oa.j");
        self.fw.emit_term(&format!("br label %{l_cond}"));

        self.fw.start_block(&l_cond);
        let i = self.fw.fresh_reg("oa.i");
        let lt = self.fw.fresh_reg("oa.lt");
        self.fw.emit(&format!("{i} = load i32, ptr {i_slot}"));
        self.fw.emit(&format!("{lt} = icmp slt i32 {i}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {lt}, label %{l_body}, label %{l_ok}"));

        self.fw.start_block(&l_body);
        let iv = LlvmVal::new(LlvmType::I32, i.clone());
        let opt_v = self.load_elem_unboxed(&xs, &iv, in_storage, opt_ty, in_bytes, in_kind);
        let is_some = if let LlvmType::Agg(agg_id) = opt_ty {
            emit_test_unboxed_tag(self.catalog, &mut self.fw, &opt_v, agg_id, some_tag)
        } else {
            let tg = self.rt.emit_load_ctor_tag(&mut self.fw, &opt_v);
            let eq = self.fw.fresh_reg("oa.eq");
            self.fw
                .emit(&format!("{eq} = icmp eq i32 {}, {some_tag}", tg.repr));
            LlvmVal::new(LlvmType::I1, eq)
        };
        self.fw.emit_term(&format!(
            "br i1 {}, label %{l_some}, label %{l_none}",
            is_some.repr
        ));

        self.fw.start_block(&l_some);
        let payload = if let LlvmType::Agg(agg_id) = opt_ty {
            emit_extract_unboxed_field(self.catalog, &mut self.fw, &opt_v, agg_id, some_tag, 0)
        } else {
            let p = self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                &opt_v,
                &[inner_ty],
                0,
            );
            if self.catalog.is_managed(p.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &p);
            }
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &opt_v);
            p
        };
        self.store_elem_boxed(&out_val, &iv, payload, out_storage, out_bytes, out_kind);
        let ni = self.fw.fresh_reg("oa.ni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {i_slot}"));
        self.fw.emit_term(&format!("br label %{l_cond}"));

        self.fw.start_block(&l_none);
        if self.catalog.is_managed(opt_v.ty) {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &opt_v);
        }
        self.fw.emit(&format!(
            "call void @flick_array_set_len(ptr {out_arr}, i32 {i})"
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &out_val);
        if rel_xs {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
        }
        let none_v = self.emit_option_none(whole.ty.as_ref());
        let none_c = self.coerce(none_v, ret_ty);
        let none_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_join}"));

        self.fw.start_block(&l_ok);
        if rel_xs {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
        }
        let some_v = self.emit_option_some(out_val, whole.ty.as_ref());
        let some_c = self.coerce(some_v, ret_ty);
        let ok_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_join}"));

        self.fw.start_block(&l_join);
        let res = self.fw.fresh_reg("oa.res");
        self.fw.emit(&format!(
            "{res} = phi {} [ {}, %{ok_blk} ], [ {}, %{none_blk} ]",
            ret_ty.ir_name(),
            some_c.repr,
            none_c.repr
        ));
        Ok(LlvmVal::new(ret_ty, res))
    }
}
