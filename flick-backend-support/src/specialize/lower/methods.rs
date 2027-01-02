//! Method references: direct calls of known instances, and the methods of a
//! record or tuple by the instances of its fields.

use flick_ir::{Dict, Expr, ExprKind, Pat, Span, TypeRef};

use super::super::SpecializeError;
use super::super::index::ItemEntry;
use super::super::ir::{SpecExpr, SpecExprKind};
use super::super::type_util::match_method_subst;
use super::super::types::{CanonicalDict, DefKey, DictSpec, DirectMethodReq};
use super::LowerCtx;

/// The global that `method` only passes its parameters on to, as the methods of
/// the primitive types do.
pub(in crate::specialize) fn forwarded(method: &Expr) -> Option<(&Expr, DefKey)> {
    let ExprKind::Lambda { params, body } = &method.kind else {
        return None;
    };
    let mut function = &**body;
    for param in params.iter().rev() {
        let (Pat::Bind(name), ExprKind::App { func, arg, .. }) = (&param.pat, &function.kind)
        else {
            return None;
        };
        if !matches!(&arg.kind, ExprKind::Local(local) if local == name) {
            return None;
        }
        function = func;
    }
    let ExprKind::Global { module, name, .. } = &function.kind else {
        return None;
    };
    Some((function, (module.clone(), name.clone())))
}

impl LowerCtx<'_, '_> {
    pub(super) fn lower_method_ref(
        &mut self,
        raw_dict: &Dict,
        method_name: &str,
        raw_type_args: &[TypeRef],
        extra_dicts: &[Dict],
        span: Span,
        ty: Option<TypeRef>,
    ) -> Result<SpecExpr, SpecializeError> {
        let resolved = self.resolve_dict(raw_dict);
        let type_args: Vec<TypeRef> = raw_type_args.iter().map(|a| self.subst_ty(a)).collect();

        // Replace dictionary calls with direct calls ONLY when exact dictionary
        // evidence is statically known!
        if self.spec.config.devirtualize_known_dicts
            && type_args.iter().all(|a| self.spec.is_concrete(a))
            && let Some(canon) = CanonicalDict::from_static_with(&resolved, &self.spec.index)
            && let Some((inst_key, ctx_dicts)) = self.spec.index.resolve_static_instance(&canon)
            && let Some(type_subst) = match_method_subst(
                &self.spec.index,
                &inst_key,
                method_name,
                ty.as_ref(),
                &mut self.spec.interner,
            )
        {
            if self.spec.config.uniform_cells
                && type_subst.is_empty()
                && let Some(ItemEntry::Instance { methods, .. }) = self.spec.index.item(&inst_key)
                && let Some((_, method)) = methods.iter().find(|(name, _)| name == method_name)
                && let Some((function, key)) = forwarded(method)
                // the value of another global may be the result of a computation
                && let Some(ItemEntry::Foreign { .. }) = self.spec.index.item(&key)
            {
                // the call is where the method has it
                self.spec.index.item_with_code(&inst_key);
                return self.lower_expr(function);
            }
            let mut method_dict_specs = Vec::with_capacity(extra_dicts.len());
            let mut runtime_extra = Vec::new();
            for d in extra_dicts {
                if let Some(c) = CanonicalDict::from_static_with(d, &self.spec.index) {
                    method_dict_specs.push(DictSpec::Known(c));
                } else {
                    method_dict_specs.push(DictSpec::Runtime);
                    runtime_extra.push(self.lower_runtime_dict(d)?);
                }
            }
            let req = DirectMethodReq {
                instance: inst_key,
                method: method_name.to_owned(),
                context_dicts: ctx_dicts,
                type_args,
                type_subst,
                method_dict_specs,
                call_ty: ty.clone(),
            };
            if let Some(sym) = self.spec.enqueue_direct_method(req)? {
                self.spec.direct_dict_calls += 1;
                let rep = self.rep_for_ty(ty.as_ref());
                return Ok(SpecExpr {
                    kind: SpecExprKind::CallDirect {
                        target: sym,
                        dicts: runtime_extra,
                    },
                    span,
                    ty,
                    rep,
                });
            }
        }

        if let Some(body) = self.structural_method(&resolved, method_name, ty.as_ref(), span) {
            return self.lower_expr(&body);
        }

        let spec_dict = self.lower_runtime_dict(&resolved)?;
        let base = SpecExpr::boxed(
            SpecExprKind::MethodCall {
                dict: spec_dict,
                name: method_name.to_owned(),
            },
            span,
            ty.clone(),
        );
        if extra_dicts.is_empty() {
            Ok(base)
        } else {
            let extra = self.lower_runtime_dicts(extra_dicts)?;
            Ok(SpecExpr::boxed(
                SpecExprKind::Dicts(Box::new(base), extra),
                span,
                ty,
            ))
        }
    }
}
