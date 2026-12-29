//! Dictionary method currying, unapplied `MethodCall` lowering, `Abstract`,
//! and `Dicts` application helpers for `flick/native`.

use std::collections::BTreeSet;
use std::slice;

use flick_backend_support::specialize::{
    SpecDict, SpecExpr, SpecExprKind, SpecParam, SpecPat, ValueRep,
};
use flick_ir::{IrType, Stage, TypeRef};

use super::CodegenError;
use super::closure::{emit_curried_closure_call_in_fw, lower_closure_call, lower_lambda};
use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::kernel_effect_tramp::coerce_in_fw;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::{LlvmType, llvm_type_of_ref_unboxed};
use super::unboxed::emit_unbox_value;

/// Rewrites a dictionary method lambda into uniform curried all-boxed ABI
/// (`(ptr %env, ptr %a0) -> ptr`, returning nested closures for multi-param
/// methods and boxing the final result) to match `flick_dict_get` call sites.
pub(super) fn curry_boxed_dict_method(expr: &SpecExpr) -> SpecExpr {
    let mut flat_params = Vec::new();
    let mut cur = expr;
    while let SpecExprKind::Lambda { params, body } = &cur.kind {
        for p in params {
            let mut bp = p.clone();
            bp.rep = ValueRep::Boxed;
            flat_params.push(bp);
        }
        cur = body.as_ref();
    }
    if flat_params.is_empty() {
        return eta_expand_boxed_dict_method(expr);
    }
    let mut wrapped = if matches!(cur.kind, SpecExprKind::Box { .. }) {
        cur.clone()
    } else {
        SpecExpr {
            kind: SpecExprKind::Box {
                expr: Box::new(cur.clone()),
                from_ty: cur.ty.clone(),
            },
            span: cur.span,
            ty: None,
            rep: ValueRep::Boxed,
        }
    };
    for p in flat_params.into_iter().rev() {
        wrapped = SpecExpr {
            kind: SpecExprKind::Lambda {
                params: vec![p],
                body: Box::new(wrapped),
            },
            span: expr.span,
            ty: None,
            rep: ValueRep::Boxed,
        };
    }
    wrapped
}

impl FnLower<'_> {
    /// Lowers an unapplied `SpecExprKind::MethodCall { dict, name }` into its runtime
    /// method closure or value.
    pub(super) fn lower_method_call_value(
        &mut self,
        dict: &SpecDict,
        name: &str,
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        if let Some((cls, _)) = super::dict_structural::resolve_structural_dict(dict)
            && matches!(
                (cls.as_str(), name),
                ("Show", "show") | ("Hash", "hash") | ("Eq", "eq") | ("Ord", "compare")
            )
            && let Some(ty) = expr.ty.as_ref()
        {
            let arity = if matches!(name, "eq" | "compare") {
                2
            } else {
                1
            };
            let (ptys, rty) = super::types::split_fun_type(ty, arity);
            if ptys.len() == arity {
                let mut params = Vec::with_capacity(arity);
                let mut call_expr = SpecExpr {
                    kind: SpecExprKind::MethodCall {
                        dict: dict.clone(),
                        name: name.to_owned(),
                    },
                    span: expr.span,
                    ty: Some(ty.clone()),
                    rep: ValueRep::Boxed,
                };
                for (i, pt) in ptys.iter().enumerate() {
                    let pname = format!("$sm_{i}");
                    params.push(SpecParam {
                        boxed_ty: None,
                        pat: SpecPat::Bind(pname.clone()),
                        stage: Stage::Runtime,
                        rep: ValueRep::Unboxed(pt.clone()),
                        binder_reps: vec![(pname.clone(), ValueRep::Unboxed(pt.clone()))],
                    });
                    let arg = SpecExpr {
                        kind: SpecExprKind::Local(pname),
                        span: expr.span,
                        ty: Some(pt.clone()),
                        rep: ValueRep::Unboxed(pt.clone()),
                    };
                    call_expr = SpecExpr {
                        kind: SpecExprKind::App {
                            func: Box::new(call_expr),
                            arg: Box::new(arg),
                            stage: Stage::Runtime,
                            arg_first: false,
                        },
                        span: expr.span,
                        ty: Some(rty.clone()),
                        rep: ValueRep::Unboxed(rty.clone()),
                    };
                }
                let lam = SpecExpr {
                    kind: SpecExprKind::Lambda {
                        params: params.clone(),
                        body: Box::new(call_expr.clone()),
                    },
                    span: expr.span,
                    ty: Some(ty.clone()),
                    rep: ValueRep::Boxed,
                };
                return lower_lambda(self, &params, &call_expr, &lam, live_after);
            }
        }
        let dval = self.lower_spec_dict(dict, live_after, expr.span)?;
        let kptr = self.intern_cstr(name);
        let raw = self.fw.fresh_reg("mget");
        self.fw.emit(&format!(
            "{raw} = call ptr @flick_dict_get(ptr {}, ptr {kptr})",
            dval.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &dval);
        let ptr_val = LlvmVal::new(LlvmType::Ptr, raw);
        let expected = match &expr.rep {
            ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
            ValueRep::Boxed => LlvmType::Ptr,
        };
        if expected == LlvmType::Ptr {
            if let Some(t) = expr.ty.as_ref()
                && self.catalog.resolve_type(self.program, t) == LlvmType::Ptr
            {
                Ok(self.emit_unbox_large_agg_if_needed(ptr_val, t))
            } else {
                Ok(ptr_val)
            }
        } else {
            Ok(emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &ptr_val,
                expected,
                true,
            ))
        }
    }

    /// Lowers `SpecExprKind::Dicts(inner, dicts)` applying runtime dictionaries to `inner`.
    pub(super) fn lower_dicts_expr(
        &mut self,
        inner: &SpecExpr,
        dicts: &[SpecDict],
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        if dicts.is_empty() {
            return self.lower_expr_live(inner, live_after);
        }
        let mut dvals = Vec::with_capacity(dicts.len());
        for d in dicts {
            dvals.push(self.lower_spec_dict(d, live_after, expr.span)?);
        }
        let fval = self.lower_expr_live(inner, live_after)?;
        let ret_ty = match &expr.rep {
            ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
            ValueRep::Boxed => LlvmType::Ptr,
        };
        let out = lower_closure_call(self, &fval, &dvals, ret_ty);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &fval);
        if out.ty == LlvmType::Ptr
            && !self.is_fallback_abi()
            && let Some(dst_ty) = expr.ty.as_ref()
        {
            let src_ty = self.declared_field_ty(inner).or_else(|| inner.ty.clone());
            if let Some(st) = src_ty.as_ref()
                && self.fun_abi_differs(st, dst_ty)
            {
                return Ok(self.emit_closure_abi_adapter(&out, st, dst_ty));
            }
        }
        Ok(out)
    }

    pub(super) fn declared_field_ty(&self, expr: &SpecExpr) -> Option<TypeRef> {
        let (rec_ty, label) = match &expr.kind {
            SpecExprKind::FieldOffset { record, label, .. }
            | SpecExprKind::FieldByLabel { record, label } => (record.ty.as_ref()?, label.as_str()),
            _ => return None,
        };
        let (fields, _) = super::record_dict::resolve_record_shape(
            self.program,
            &self.catalog.index,
            Some(rec_ty),
        )?;
        fields.into_iter().find(|(l, _)| l == label).map(|(_, t)| t)
    }

    pub(super) fn adapt_field_closure_if_needed(
        &mut self,
        val: LlvmVal,
        record_ty: Option<&TypeRef>,
        label: &str,
        expr_ty: Option<&TypeRef>,
        expr_rep: &ValueRep,
    ) -> LlvmVal {
        if val.ty != LlvmType::Ptr || !matches!(expr_rep, ValueRep::Unboxed(_)) {
            return val;
        }
        let Some(dst_ty) = expr_ty else {
            return val;
        };
        let Some((fields, _)) =
            super::record_dict::resolve_record_shape(self.program, &self.catalog.index, record_ty)
        else {
            return val;
        };
        let Some((_, src_ty)) = fields.into_iter().find(|(l, _)| l == label) else {
            return val;
        };
        if has_forall_constraints(&src_ty) {
            return val;
        }
        if self.fun_abi_differs(&src_ty, dst_ty) {
            self.emit_closure_abi_adapter(&val, &src_ty, dst_ty)
        } else {
            val
        }
    }

    pub(super) fn peel_one_fun(ty: &TypeRef) -> Option<(TypeRef, TypeRef)> {
        let mut cur = ty;
        while let IrType::Forall { body, .. } = &**cur {
            cur = body;
        }
        match &**cur {
            IrType::Fun { param, result, .. } => Some((param.clone(), result.clone())),
            _ => None,
        }
    }

    pub(super) fn fun_abi_differs(&mut self, src: &TypeRef, dst: &TypeRef) -> bool {
        let (Some((sp, sr)), Some((dp, dr))) = (Self::peel_one_fun(src), Self::peel_one_fun(dst))
        else {
            return false;
        };
        let src_param_ty = self.catalog.resolve_type(self.program, &sp);
        let dst_param_ty = self.catalog.resolve_type(self.program, &dp);
        let src_ret_ty = self.catalog.resolve_type(self.program, &sr);
        let dst_ret_ty = self.catalog.resolve_type(self.program, &dr);
        src_param_ty != dst_param_ty || src_ret_ty != dst_ret_ty || self.fun_abi_differs(&sr, &dr)
    }

    pub(super) fn emit_closure_abi_adapter(
        &mut self,
        cl: &LlvmVal,
        src: &TypeRef,
        dst: &TypeRef,
    ) -> LlvmVal {
        let Some((abi_tag, boxed_sym, spec_sym)) = self.emit_closure_abi_adapter_fn(src, dst)
        else {
            return cl.clone();
        };
        let boxed_fn = LlvmVal::new(LlvmType::Ptr, format!("@{boxed_sym}"));
        let spec_fn = LlvmVal::new(LlvmType::Ptr, format!("@{spec_sym}"));
        super::closure_abi::emit_dual_abi_closure(
            self.mw,
            &mut self.fw,
            self.catalog,
            self.rt,
            abi_tag,
            &boxed_fn,
            &spec_fn,
            slice::from_ref(cl),
        )
    }

    fn emit_closure_abi_adapter_fn(
        &mut self,
        src: &TypeRef,
        dst: &TypeRef,
    ) -> Option<(u32, String, String)> {
        let (sp, sr) = Self::peel_one_fun(src)?;
        let (dp, dr) = Self::peel_one_fun(dst)?;
        let src_param_ty = self.catalog.resolve_type(self.program, &sp);
        let dst_param_ty = self.catalog.resolve_type(self.program, &dp);
        let src_ret_ty = self.catalog.resolve_type(self.program, &sr);
        let dst_ret_ty = self.catalog.resolve_type(self.program, &dr);
        let abi_tag =
            super::closure_abi::closure_abi_tag(self.catalog, Some(dst_param_ty), dst_ret_ty);
        let nested = (src_ret_ty == LlvmType::Ptr
            && dst_ret_ty == LlvmType::Ptr
            && self.fun_abi_differs(&sr, &dr))
        .then(|| self.emit_closure_abi_adapter_fn(&sr, &dr))
        .flatten();

        let name = self.fresh_tramp_name("dict_adapt", "<dict:adapt>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let env = LlvmVal::new(LlvmType::Ptr, "%cl.env");
        let (env_tys, cap_idx): (&[LlvmType], usize) = if abi_tag != 0 {
            (&[LlvmType::Ptr, LlvmType::Ptr, LlvmType::Ptr], 2)
        } else {
            (&[LlvmType::Ptr, LlvmType::Ptr], 1)
        };
        let inner =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &env, env_tys, cap_idx);
        emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &inner);
        let arg = coerce_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            LlvmVal::new(dst_param_ty, "%p.0"),
            src_param_ty,
        );
        let raw_ret = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &inner,
            &[arg],
            src_ret_ty,
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &inner);
        let out = if let Some((ntag, nbox, nspec)) = nested {
            let nbf = LlvmVal::new(LlvmType::Ptr, format!("@{nbox}"));
            let nsf = LlvmVal::new(LlvmType::Ptr, format!("@{nspec}"));
            super::closure_abi::emit_dual_abi_closure(
                self.mw,
                &mut fw,
                self.catalog,
                self.rt,
                ntag,
                &nbf,
                &nsf,
                slice::from_ref(&raw_ret),
            )
        } else {
            coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, raw_ret, dst_ret_ty)
        };
        fw.emit_ret(dst_ret_ty, &out.repr);
        self.mw.push_function(&format!(
            "define internal {} @{name}(ptr %cl.env, {} %p.0) {{\n{}}}",
            dst_ret_ty.ir_name(),
            dst_param_ty.ir_name(),
            fw
        ));
        let boxed_sym = if abi_tag != 0 {
            super::closure_abi::emit_boxed_closure_thunk(
                self.catalog,
                self.mw,
                self.rt,
                &name,
                Some(dst_param_ty),
                dst_ret_ty,
            )
        } else {
            name.clone()
        };
        Some((abi_tag, boxed_sym, name))
    }
}

fn has_forall_constraints(ty: &TypeRef) -> bool {
    let mut cur = ty;
    while let IrType::Forall {
        constraints, body, ..
    } = &**cur
    {
        if !constraints.is_empty() {
            return true;
        }
        cur = body;
    }
    false
}

fn eta_expand_boxed_dict_method(expr: &SpecExpr) -> SpecExpr {
    if !matches!(
        &expr.kind,
        SpecExprKind::CallDirect { .. }
            | SpecExprKind::Construct { .. }
            | SpecExprKind::CallForeign {
                polymorphic: false,
                ..
            }
    ) {
        return expr.clone();
    }
    let Some(fty) = expr.ty.as_ref() else {
        return expr.clone();
    };
    let (ptys, rty) = super::types::split_fun_type(fty, 16);
    if ptys.is_empty() {
        return expr.clone();
    }
    let mut call = expr.clone();
    let mut params = Vec::with_capacity(ptys.len());
    for (i, pt) in ptys.iter().enumerate() {
        let pname = format!("$dm_{i}");
        params.push(SpecParam {
            boxed_ty: None,
            pat: SpecPat::Bind(pname.clone()),
            stage: Stage::Runtime,
            rep: ValueRep::Boxed,
            binder_reps: vec![(pname.clone(), ValueRep::Boxed)],
        });
        let arg = SpecExpr {
            kind: SpecExprKind::Local(pname),
            span: expr.span,
            ty: Some(pt.clone()),
            rep: ValueRep::Boxed,
        };
        call = SpecExpr {
            kind: SpecExprKind::App {
                func: Box::new(call),
                arg: Box::new(arg),
                stage: Stage::Runtime,
                arg_first: false,
            },
            span: expr.span,
            ty: (i + 1 == ptys.len()).then(|| rty.clone()),
            rep: ValueRep::Unboxed(rty.clone()),
        };
    }
    let mut wrapped = SpecExpr {
        kind: SpecExprKind::Box {
            expr: Box::new(call),
            from_ty: Some(rty),
        },
        span: expr.span,
        ty: None,
        rep: ValueRep::Boxed,
    };
    for p in params.into_iter().rev() {
        wrapped = SpecExpr {
            kind: SpecExprKind::Lambda {
                params: vec![p],
                body: Box::new(wrapped),
            },
            span: expr.span,
            ty: None,
            rep: ValueRep::Boxed,
        };
    }
    wrapped
}
