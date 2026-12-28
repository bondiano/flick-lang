//! Method references: direct calls of known instances, and `eq` of a record
//! or tuple by the instances of its fields.

use flick_ir::{BinOp, Dict, Expr, ExprKind, IrType, Param, Pat, Span, Stage, TypeRef};

use super::super::SpecializeError;
use super::super::ir::{SpecExpr, SpecExprKind};
use super::super::type_util::match_method_subst;
use super::super::types::{CanonicalDict, DictSpec, DirectMethodReq};
use super::LowerCtx;

/// One operand: its fields as locals, with the instance of each.
struct Fields<'a> {
    side: &'static str,
    locals: Vec<(String, TypeRef, &'a Dict)>,
}

impl<'a> Fields<'a> {
    /// The pattern that binds the fields of a value of type `ty`, through
    /// the records and tuples inside it.
    fn bind(&mut self, dict: &'a Dict, ty: &TypeRef) -> Pat {
        if let Dict::Structural { fields, .. } = dict {
            match &**ty {
                IrType::Tuple(items) if items.len() == fields.len() => {
                    let items = fields.iter().zip(items).map(|(d, t)| self.bind(d, t));
                    return Pat::Tuple(items.collect());
                }
                IrType::Record { fields: row, tail }
                    if tail.is_none() && row.len() == fields.len() =>
                {
                    let row = fields
                        .iter()
                        .zip(row)
                        .map(|(d, (l, t))| (l.clone(), self.bind(d, t)));
                    return Pat::Record(row.collect());
                }
                _ => {}
            }
        }
        let name = format!("{}{}", self.side, self.locals.len());
        self.locals.push((name.clone(), ty.clone(), dict));
        Pat::Bind(name)
    }

    fn param(&mut self, dict: &'a Dict, ty: &TypeRef) -> Param {
        let pat = self.bind(dict, ty);
        let binder_types = self.locals.iter().map(|(n, t, _)| (n.clone(), t.clone()));
        Param {
            pat,
            stage: Stage::Pure,
            ty: Some(ty.clone()),
            binder_types: binder_types.collect(),
        }
    }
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

        if let Some(eq) = self.structural_eq(&resolved, method_name, ty.as_ref(), span) {
            return self.lower_expr(&eq);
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

    /// The method `eq` of `dict` at type `ty` as a function, when `dict` is
    /// the known instance of a record or tuple: no other code has its body,
    /// and a backend without runtime dictionaries cannot call it.
    fn structural_eq(
        &mut self,
        dict: &Dict,
        method: &str,
        ty: Option<&TypeRef>,
        span: Span,
    ) -> Option<Expr> {
        let Dict::Structural { class, .. } = dict else {
            return None;
        };
        if class != "Eq" || method != "eq" {
            return None;
        }
        CanonicalDict::from_static_with(dict, &self.spec.index)?;
        let ty = ty?;
        let (params, bool) = ty.fun_stages();
        let (&(operand, _), bool) = (params.first()?, TypeRef::new(bool.clone()));
        let (mut a, mut b) = (fields("$a"), fields("$b"));
        let params = vec![a.param(dict, operand), b.param(dict, operand)];
        let interner = &mut self.spec.interner;
        let of = |kind, ty| Expr::with_ty(kind, span, Some(ty));
        let apply = |func, arg, ty| {
            let app = ExprKind::App {
                func: Box::new(func),
                arg: Box::new(arg),
                stage: Stage::Pure,
                arg_first: false,
            };
            of(app, ty)
        };
        let equal = a.locals.into_iter().zip(b.locals);
        let equal = equal.map(|((a, ty, dict), (b, _, _))| {
            let rest = interner.fun(ty.clone(), Stage::Pure, bool.clone());
            let method = ExprKind::Method {
                dict: dict.clone(),
                name: method.to_owned(),
                type_args: Vec::new(),
            };
            let method = of(method, interner.fun(ty.clone(), Stage::Pure, rest.clone()));
            let [a, b] = [a, b].map(|name| of(ExprKind::Local(name), ty.clone()));
            apply(apply(method, a, rest), b, bool.clone())
        });
        let body = equal.reduce(|all, next| {
            let and = ExprKind::Binary(BinOp::And, Box::new(all), Box::new(next));
            of(and, bool.clone())
        })?;
        let lambda = ExprKind::Lambda {
            params,
            body: Box::new(body),
        };
        Some(of(lambda, ty.clone()))
    }
}

fn fields<'a>(side: &'static str) -> Fields<'a> {
    Fields {
        side,
        locals: Vec::new(),
    }
}
