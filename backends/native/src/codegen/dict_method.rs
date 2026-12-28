//! Dictionary method currying, unapplied `MethodCall` lowering, `Abstract`,
//! and `Dicts` application helpers for `flick/native`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{
    SpecDict, SpecExpr, SpecExprKind, SpecParam, SpecPat, ValueRep,
};
use flick_ir::Stage;

use super::CodegenError;
use super::closure::{lower_closure_call, lower_lambda};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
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
        return expr.clone();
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
            Ok(ptr_val)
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

    /// Lowers `SpecExprKind::Abstract(names, body)` into a closure abstracting dictionary params.
    pub(super) fn lower_abstract(
        &mut self,
        names: &[String],
        body: &SpecExpr,
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let params: Vec<SpecParam> = names
            .iter()
            .map(|n| SpecParam {
                boxed_ty: None,
                pat: SpecPat::Bind(n.clone()),
                stage: Stage::Runtime,
                rep: ValueRep::Boxed,
                binder_reps: vec![(n.clone(), ValueRep::Boxed)],
            })
            .collect();
        lower_lambda(self, &params, body, expr, live_after)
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
        Ok(out)
    }
}
