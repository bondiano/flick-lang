//! Boxed-cell and boxed-callback ABI adapters for `LowerCtx`.

use std::mem;

use flick_ir::{BinOp, Dict, Expr, ExprKind, IrType, Lit, Num, Span, Stage, TypeRef};

use super::super::SpecializeError;
use super::super::ir::{SpecDict, SpecExpr, SpecExprKind, SpecParam, SpecPat, SpecStmt};
use super::super::types::{SymbolId, ValueRep};
use super::{LowerCtx, LowerMode, coerce};

impl LowerCtx<'_, '_> {
    pub(crate) fn lower_runtime_dicts(
        &mut self,
        dicts: &[Dict],
    ) -> Result<Vec<SpecDict>, SpecializeError> {
        dicts.iter().map(|d| self.lower_runtime_dict(d)).collect()
    }

    pub(crate) fn lower_runtime_dict(&mut self, dict: &Dict) -> Result<SpecDict, SpecializeError> {
        match dict {
            Dict::Instance { module, name, args } => {
                let target = self.spec.enqueue_runtime_instance(module, name);
                let spec_args = self.lower_runtime_dicts(args)?;
                Ok(SpecDict::Instance {
                    target,
                    module: module.clone(),
                    name: name.clone(),
                    args: spec_args,
                })
            }
            Dict::Given(name) => Ok(SpecDict::Given(name.clone())),
            Dict::Value { module, name } => {
                let def = (module.clone(), name.clone());
                let target = self
                    .spec
                    .enqueue_specialized_value(&def, Vec::new(), Vec::new())?;
                Ok(SpecDict::Value { target })
            }
            Dict::Opened { binder, field } => Ok(SpecDict::Opened {
                binder: binder.clone(),
                field: field.clone(),
            }),
            Dict::Field(local) => Ok(SpecDict::Field(local.clone())),
            Dict::Super { dict: inner, class } => Ok(SpecDict::Super {
                dict: Box::new(self.lower_runtime_dict(inner)?),
                class: class.clone(),
            }),
            Dict::Lambda { params, body } => Ok(SpecDict::Lambda {
                params: params.clone(),
                body: Box::new(self.lower_runtime_dict(body)?),
            }),
            Dict::Apply { func, args } => Ok(SpecDict::Apply {
                func: Box::new(self.lower_runtime_dict(func)?),
                args: self.lower_runtime_dicts(args)?,
            }),
            Dict::Structural { class, fields } => Ok(SpecDict::Structural {
                class: class.clone(),
                fields: self.lower_runtime_dicts(fields)?,
            }),
            Dict::Primitive { constraint, labels } => Ok(SpecDict::Primitive {
                constraint: constraint.clone(),
                labels: labels.clone(),
            }),
            Dict::Site { place, definition } => Ok(SpecDict::Site {
                place: place.clone(),
                definition: definition.clone(),
            }),
            Dict::Error => Ok(SpecDict::Error),
        }
    }
    /// Preserves synthetic `$transient.*` session markers across specialization
    /// as monomorphic [`SpecExprKind::CallForeign`] references.
    pub(super) fn lower_transient_marker_ref(
        &mut self,
        module: &str,
        name: &str,
        resolved_dicts: &[flick_ir::Dict],
        span: Span,
        ty: Option<TypeRef>,
    ) -> Result<SpecExpr, SpecializeError> {
        let spec_dicts = self.lower_runtime_dicts(resolved_dicts)?;
        let rep = if self.mode == LowerMode::Fallback {
            ValueRep::Boxed
        } else {
            self.rep_for_ty(ty.as_ref())
        };
        Ok(SpecExpr {
            kind: SpecExprKind::CallForeign {
                target: SymbolId(format!("{module}.{name}")),
                module: module.to_owned(),
                name: name.to_owned(),
                polymorphic: false,
                dicts: spec_dicts,
            },
            span,
            ty,
            rep,
        })
    }

    /// Adapts a lowered expression (value or concrete function) to the uniform
    /// boxed-cell ABI when storing it in a runtime dictionary or packed module.
    pub(super) fn adapt_for_boxed_cell(&mut self, mut expr: SpecExpr, span: Span) -> SpecExpr {
        if self.mode == LowerMode::Fallback || self.spec.config.uniform_cells {
            return coerce(expr, &ValueRep::Boxed, span);
        }
        if let SpecExprKind::Abstract(_, inner) = &mut expr.kind {
            let placeholder = SpecExpr::boxed(SpecExprKind::Lit(Lit::Unit), span, None);
            let old_inner = mem::replace(inner.as_mut(), placeholder);
            let adapted = self.adapt_for_boxed_cell(old_inner, span);
            let rep = adapted.rep.clone();
            **inner = adapted;
            expr.rep = rep;
            return expr;
        }
        let already_boxed_abi = matches!(
            &expr.kind,
            SpecExprKind::CallFallback { .. }
                | SpecExprKind::CallForeign {
                    polymorphic: true,
                    ..
                }
                | SpecExprKind::MethodCall { .. }
        ) || matches!(&expr.kind, SpecExprKind::Local(n) if self.boxed_local_funs.get(n).copied().unwrap_or(false))
            || matches!(&expr.kind, SpecExprKind::Lambda { params, body } if params.iter().all(|p| matches!(p.rep, ValueRep::Boxed)) && matches!(body.rep, ValueRep::Boxed))
            || matches!(&expr.kind, SpecExprKind::Task(b) if matches!(b.rep, ValueRep::Boxed));
        if already_boxed_abi {
            return expr;
        }
        let Some(ty) = expr.ty.clone() else {
            return coerce(expr, &ValueRep::Boxed, span);
        };
        if has_top_forall_constraints(&ty) {
            return coerce(expr, &ValueRep::Boxed, span);
        }
        let (params, ret) = peel_forall_fun_stages(&ty);
        if params.is_empty() {
            return coerce(expr, &ValueRep::Boxed, span);
        }
        let ret_ty = TypeRef::new(ret.clone());
        let has_concrete_io = self.spec.is_concrete(&ret_ty)
            || params.iter().any(|(pty, _)| self.spec.is_concrete(pty));
        if matches!(expr.rep, ValueRep::Boxed) && !has_concrete_io {
            return expr;
        }
        let ret_rep = self.rep_for_ty(Some(&ret_ty));
        let last_idx = params.len().saturating_sub(1);
        let mut spec_params = Vec::with_capacity(params.len());
        let (hoisted, mut call) = hoist_boxed_fn(expr, ty.clone(), span);
        for (i, (pty, stage)) in params.into_iter().enumerate() {
            let pname = format!("$box_arg_{i}");
            spec_params.push(SpecParam {
                #[cfg(feature = "perceus")]
                boxed_ty: Some(pty.clone()),
                pat: SpecPat::Bind(pname.clone()),
                stage,
                rep: ValueRep::Boxed,
                binder_reps: vec![(pname.clone(), ValueRep::Boxed)],
            });
            let arg_local = SpecExpr::boxed(SpecExprKind::Local(pname), span, None);
            let arg_unboxed = if self.spec.is_concrete(pty) {
                self.spec.touch_layout(pty);
                coerce(arg_local, &ValueRep::Unboxed(pty.clone()), span)
            } else {
                arg_local
            };
            let is_last = i == last_idx;
            call = SpecExpr {
                kind: SpecExprKind::App {
                    func: Box::new(call),
                    arg: Box::new(arg_unboxed),
                    stage,
                    arg_first: false,
                },
                span,
                ty: is_last.then(|| ret_ty.clone()),
                rep: if is_last {
                    ret_rep.clone()
                } else {
                    ValueRep::Boxed
                },
            };
        }
        let boxed_ret = coerce(call, &ValueRep::Boxed, span);
        let lambda = SpecExpr::boxed(
            SpecExprKind::Lambda {
                params: spec_params,
                body: Box::new(boxed_ret),
            },
            span,
            None,
        );
        wrap_hoisted_boxed_fn(hoisted, lambda, span)
    }

    /// Adapts a `Specialized`-mode lambda literal passed across a boxed ABI
    /// boundary so every parameter and the return value cross as `ValueRep::Boxed`
    /// while preserving concrete representations inside the lambda body.
    pub(super) fn adapt_lambda_for_boxed_abi(
        &mut self,
        mut expr: SpecExpr,
        span: Span,
    ) -> SpecExpr {
        if self.spec.config.uniform_cells {
            return self.adapt_for_boxed_cell(expr, span);
        }
        let SpecExprKind::Lambda { params, body } = &expr.kind else {
            return self.adapt_for_boxed_cell(expr, span);
        };
        let body_is_fn = matches!(body.kind, SpecExprKind::Lambda { .. })
            || body
                .ty
                .as_ref()
                .is_some_and(|t| !t.fun_stages().0.is_empty());
        if params.is_empty()
            || (!body_is_fn
                && params.iter().all(|p| matches!(p.rep, ValueRep::Boxed))
                && matches!(body.rep, ValueRep::Boxed))
        {
            expr.rep = ValueRep::Boxed;
            return expr;
        }
        #[cfg(feature = "perceus")]
        let concrete_params: Vec<_> = {
            let signature = expr.ty.as_ref().map_or_default(|ty| ty.fun_stages().0);
            params
                .iter()
                .enumerate()
                .map(|(i, p)| match &p.rep {
                    ValueRep::Unboxed(ty) => Some(ty.clone()),
                    ValueRep::Boxed => p
                        .boxed_ty
                        .clone()
                        .or_else(|| signature.get(i).map(|(ty, _)| (*ty).clone())),
                })
                .collect()
        };
        let param_specs: Vec<(ValueRep, Stage)> =
            params.iter().map(|p| (p.rep.clone(), p.stage)).collect();
        let body_rep = body.rep.clone();
        let body_ty = body.ty.clone();
        let mut outer_params = Vec::with_capacity(param_specs.len());
        let mut call = expr;
        for (i, (prep, stage)) in param_specs.into_iter().enumerate() {
            let pname = format!("$box_arg_cb_{i}");
            outer_params.push(SpecParam {
                #[cfg(feature = "perceus")]
                boxed_ty: concrete_params[i].clone(),
                pat: SpecPat::Bind(pname.clone()),
                stage,
                rep: ValueRep::Boxed,
                binder_reps: vec![(pname.clone(), ValueRep::Boxed)],
            });
            let arg_local = SpecExpr::boxed(SpecExprKind::Local(pname), span, None);
            let arg_coerced = coerce(arg_local, &prep, span);
            call = SpecExpr {
                kind: SpecExprKind::App {
                    func: Box::new(call),
                    arg: Box::new(arg_coerced),
                    stage,
                    arg_first: false,
                },
                span,
                ty: body_ty.clone(),
                rep: body_rep.clone(),
            };
        }
        let boxed_ret = self.adapt_for_boxed_cell(call, span);
        SpecExpr::boxed(
            SpecExprKind::Lambda {
                params: outer_params,
                body: Box::new(boxed_ret),
            },
            span,
            None,
        )
    }

    /// Recovers concrete unboxed return representation for specialized lambdas whose
    /// synthesized body lacks an explicit `ty` (such as operator sections `(* 2)` or `(> 10i64)`).
    pub(super) fn recover_lambda_body_rep(
        &mut self,
        body: &mut SpecExpr,
        param_count: usize,
        lam_ty: Option<&TypeRef>,
    ) {
        if self.mode != LowerMode::Specialized
            || !matches!(body.rep, ValueRep::Boxed)
            || body.ty.is_some()
            || matches!(body.kind, SpecExprKind::Box { .. })
        {
            return;
        }
        let Some(mut cursor) = lam_ty.cloned() else {
            return;
        };
        let mut peeled = 0usize;
        while peeled < param_count {
            while let IrType::Forall { body: b, .. } = &*cursor {
                cursor = b.clone();
            }
            if let IrType::Fun { result, .. } = &*cursor {
                cursor = result.clone();
                peeled += 1;
            } else {
                break;
            }
        }
        if peeled != param_count {
            return;
        }
        while let IrType::Forall { body: b, .. } = &*cursor {
            cursor = b.clone();
        }
        let ret_rep = self.rep_for_ty(Some(&cursor));
        if matches!(ret_rep, ValueRep::Unboxed(_)) {
            body.ty = Some(cursor);
            body.rep = ret_rep;
        }
    }
}

fn has_top_forall_constraints(mut ty: &IrType) -> bool {
    while let IrType::Forall {
        constraints, body, ..
    } = ty
    {
        if !constraints.is_empty() {
            return true;
        }
        ty = body;
    }
    false
}

pub(super) fn builtin_num_ty(num: Num) -> TypeRef {
    let name = match num {
        Num::Int => "Int",
        Num::Float => "Float",
        Num::BigInt => "BigInt",
        Num::Int8 => "Int8",
        Num::Int16 => "Int16",
        Num::Int64 => "Int64",
        Num::UInt8 => "UInt8",
        Num::UInt16 => "UInt16",
        Num::UInt32 => "UInt32",
        Num::UInt64 => "UInt64",
        Num::Float32 => "Float32",
    };
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: name.into(),
        args: Vec::new(),
    })
}

pub(super) fn infer_binary_ty(op: BinOp, l_rep: &ValueRep, r_rep: &ValueRep) -> Option<TypeRef> {
    match op {
        BinOp::Or
        | BinOp::And
        | BinOp::Eq
        | BinOp::NotEq
        | BinOp::Same
        | BinOp::NotSame
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge => Some(TypeRef::new(IrType::Named {
            module: "Prelude".into(),
            name: "Bool".into(),
            args: Vec::new(),
        })),
        BinOp::Arith(_, num) => match (l_rep, r_rep) {
            (ValueRep::Unboxed(t), _) | (_, ValueRep::Unboxed(t)) => Some(t.clone()),
            _ => Some(builtin_num_ty(num)),
        },
        BinOp::Concat => match (l_rep, r_rep) {
            (ValueRep::Unboxed(t), _) | (_, ValueRep::Unboxed(t)) => Some(t.clone()),
            _ => Some(TypeRef::new(IrType::Named {
                module: "Prelude".into(),
                name: "String".into(),
                args: Vec::new(),
            })),
        },
        BinOp::ListConcat => match (l_rep, r_rep) {
            (ValueRep::Unboxed(t), _) | (_, ValueRep::Unboxed(t)) => Some(t.clone()),
            _ => None,
        },
    }
}

pub(super) fn unwrap_task_body(mut expr: &Expr) -> Option<&Expr> {
    loop {
        match &expr.kind {
            ExprKind::Task(body) => return Some(body),
            ExprKind::Lift(inner, _) => expr = inner,
            _ => return None,
        }
    }
}

pub(super) fn peel_forall_fun_stages(mut ty: &IrType) -> (Vec<(&TypeRef, Stage)>, &IrType) {
    let mut params = Vec::new();
    loop {
        match ty {
            IrType::Forall { body, .. } => ty = body,
            IrType::Fun {
                param,
                stage,
                result,
            } => {
                params.push((param, *stage));
                ty = result;
            }
            _ => break,
        }
    }
    (params, ty)
}

fn hoist_boxed_fn(
    expr: SpecExpr,
    ty: TypeRef,
    span: Span,
) -> (Option<(String, ValueRep, SpecExpr)>, SpecExpr) {
    if matches!(
        &expr.kind,
        SpecExprKind::CallDirect { .. }
            | SpecExprKind::CallFallback { .. }
            | SpecExprKind::CallForeign { .. }
            | SpecExprKind::Construct { .. }
            | SpecExprKind::Local(_)
            | SpecExprKind::Lambda { .. }
    ) {
        return (None, expr);
    }
    let fn_name = "$box_fn".to_owned();
    let fn_rep = expr.rep.clone();
    let local_ref = SpecExpr {
        kind: SpecExprKind::Local(fn_name.clone()),
        span,
        ty: Some(ty),
        rep: fn_rep.clone(),
    };
    (Some((fn_name, fn_rep, expr)), local_ref)
}

fn wrap_hoisted_boxed_fn(
    hoisted: Option<(String, ValueRep, SpecExpr)>,
    lambda: SpecExpr,
    span: Span,
) -> SpecExpr {
    let Some((fn_name, fn_rep, value)) = hoisted else {
        return lambda;
    };
    SpecExpr::boxed(
        SpecExprKind::Block(
            vec![SpecStmt::Let {
                pat: SpecPat::Bind(fn_name.clone()),
                binder_reps: vec![(fn_name, fn_rep)],
                value,
            }],
            Box::new(lambda),
        ),
        span,
        None,
    )
}
