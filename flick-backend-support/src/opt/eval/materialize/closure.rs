//! Residual closure and captured-environment materialization for records of
//! functions (#1052).

use std::collections::HashSet;

use flick_ir::{Dict, Expr, ExprKind, Param, Pat, Span, Stmt};
#[cfg(feature = "typed-ir")]
use flick_ir::{IrType, TypeRef};

use super::MaterializeContext;
use super::subst::{collect_internal_binders, scan_free_uses};
use crate::dict_norm::InstanceLookup;
use crate::opt::eval::StopReason;
use crate::opt::eval::defs::join_nul;
use crate::opt::eval::value::{
    Copying, DictValue, Env, Value, each_expr_pat, find_field, walk_pat,
};
#[cfg(feature = "typed-ir")]
use crate::opt::types::{all_free_type_vars_in, subst_types};
use crate::opt::walk::{rename, respan};
use crate::opt::{Generics, specialize};

/// Encodes an external global identity `(module, name)` into a compact
/// NUL-delimited key for visibility checks.
pub(in crate::opt::eval) fn global_key(module: &str, name: &str) -> String {
    join_nul(&[module, name])
}

/// Context for materializing residual closures and their captured environments.
pub(in crate::opt::eval) struct ClosureContext<'a> {
    pub fresh: &'a mut usize,
    pub export_generics: Generics<'a>,
    pub visible_external_globals: &'a HashSet<String>,
    /// What other modules export.
    pub names: &'a dyn InstanceLookup,
    pub preserve_types: bool,
}

/// Returns `true` if `root` is or transitively contains a [`Value::Callable`].
pub(in crate::opt::eval) fn contains_callable(root: &Value<'_>) -> bool {
    let mut stack = vec![root];
    while let Some(val) = stack.pop() {
        match val {
            Value::Callable(_) => return true,
            Value::Tuple(items) | Value::List(items) | Value::Con { args: items, .. } => {
                for item in items.iter() {
                    stack.push(item);
                }
            }
            Value::Record(fields) => {
                for (_, item) in fields.iter() {
                    stack.push(item);
                }
            }
            _ => {}
        }
    }
    false
}

pub(super) enum CaptureTarget {
    Whole {
        local: String,
        cap_name: String,
    },
    Field {
        local: String,
        label: String,
        cap_name: String,
    },
}

pub(super) fn can_emit_global(
    module: &str,
    name: &str,
    current_module: &str,
    visible_external_globals: &HashSet<String>,
    export_generics: Generics<'_>,
) -> bool {
    module == current_module
        || visible_external_globals.contains(global_key(module, name).as_str())
        || export_generics.head(module, name).is_some()
}

/// Whether the module may name the function that `site` names.
pub(super) fn can_name(
    site: &Expr,
    ctx: &MaterializeContext<'_>,
    cctx: &ClosureContext<'_>,
) -> bool {
    let ExprKind::Global { module, name, .. } = &site.kind else {
        return false;
    };
    module == ctx.current_module || cctx.names.is_value_reachable(module, name)
}

pub(super) fn dict_value_to_ir(
    dict: &DictValue<'_>,
    ctx: &MaterializeContext<'_>,
    cctx: &ClosureContext<'_>,
    max_depth: u32,
) -> Result<Dict, StopReason> {
    if max_depth == 0 {
        return Err(StopReason::FrameDepth);
    }
    match dict {
        DictValue::Instance { module, name, args } => {
            let mut ir_args = Vec::with_capacity(args.len());
            for arg in args.iter() {
                ir_args.push(dict_value_to_ir(arg, ctx, cctx, max_depth - 1)?);
            }
            Ok(Dict::Instance {
                module: (**module).to_owned(),
                name: (**name).to_owned(),
                args: ir_args,
            })
        }
        DictValue::Super { dict, class } => Ok(Dict::Super {
            dict: Box::new(dict_value_to_ir(dict, ctx, cctx, max_depth - 1)?),
            class: (**class).to_owned(),
        }),
        DictValue::Value { module, name } => {
            if !can_emit_global(
                module,
                name,
                ctx.current_module,
                cctx.visible_external_globals,
                cctx.export_generics,
            ) {
                return Err(StopReason::Unmaterializable);
            }
            Ok(Dict::Value {
                module: (**module).to_owned(),
                name: (**name).to_owned(),
            })
        }
        DictValue::Structural { class, fields } => {
            let mut ir_fields = Vec::with_capacity(fields.len());
            for field in fields.iter() {
                ir_fields.push(dict_value_to_ir(field, ctx, cctx, max_depth - 1)?);
            }
            Ok(Dict::Structural {
                class: (**class).to_owned(),
                fields: ir_fields,
            })
        }
        DictValue::Record(_) => Err(StopReason::Unmaterializable),
    }
}

#[inline(never)]
#[allow(
    clippy::too_many_arguments,
    reason = "internal closure materialization setup"
)]
pub(super) fn prepare_closure<'v>(
    env: &'v Env<'v>,
    dict_params: &[String],
    params: &[Param],
    body: &Expr,
    rec_group: &[Stmt],
    copying: Copying,
    span: Span,
    ctx: &MaterializeContext<'_>,
    cctx: &mut ClosureContext<'_>,
    max_depth: u32,
) -> Result<(Expr, Vec<CaptureTarget>, Vec<&'v Value<'v>>), StopReason> {
    if !dict_params.is_empty() || !rec_group.is_empty() || params.is_empty() {
        return Err(StopReason::Unmaterializable);
    }
    if copying == Copying::Never
        || copying == Copying::WhereVisible && !body_is_visible(body, ctx, cctx)
    {
        return Err(StopReason::Unmaterializable);
    }

    let mut lambda = Expr::new(
        ExprKind::Lambda {
            params: params.to_vec(),
            body: Box::new(body.clone()),
        },
        span,
    );
    respan(&mut lambda, span);
    #[cfg(feature = "typed-ir")]
    if cctx.preserve_types {
        instantiate_closure_types(env, &mut lambda)?;
    }
    *cctx.fresh += 1;
    let suffix = format!("$e{}", *cctx.fresh);
    rename(&mut lambda, &suffix);

    let internal_binders = collect_internal_binders(&lambda);
    let free = {
        let ExprKind::Lambda {
            body: renamed_body, ..
        } = &lambda.kind
        else {
            return Err(StopReason::UnsafeContext);
        };
        scan_free_uses(renamed_body, &internal_binders)
    };
    if free.has_free_var {
        return Err(StopReason::Unmaterializable);
    }

    if !free.dicts.is_empty() {
        let mut resolved_dicts: Vec<(String, Dict)> = Vec::new();
        for d in free.dicts {
            let Some(dict_val) = env.peek_dict(&d) else {
                return Err(StopReason::Unmaterializable);
            };
            resolved_dicts.push((d, dict_value_to_ir(dict_val, ctx, cctx, max_depth)?));
        }
        let given: Vec<(&str, &Dict)> = resolved_dicts
            .iter()
            .map(|(n, d)| (n.as_str(), d))
            .collect();
        if let ExprKind::Lambda {
            body: renamed_body, ..
        } = &mut lambda.kind
        {
            specialize::instantiate(renamed_body, &given, ctx.lang, cctx.preserve_types);
        }
    }

    let mut targets = Vec::new();
    let mut values = Vec::new();
    for (name, usage) in free.locals {
        let Some(val) = env.peek(&name) else {
            if !env.is_from_def() && env.is_shadowed_local(&name) {
                continue;
            }
            return Err(StopReason::Unmaterializable);
        };
        if !usage.whole
            && !usage.fields.is_empty()
            && let Value::Record(rec_fields) = val
        {
            for label in usage.fields {
                let Some(field_val) = find_field(rec_fields, &label) else {
                    return Err(StopReason::Unmaterializable);
                };
                targets.push(CaptureTarget::Field {
                    local: name.clone(),
                    label: label.clone(),
                    cap_name: format!("{name}${label}{suffix}"),
                });
                values.push(field_val);
            }
        } else {
            targets.push(CaptureTarget::Whole {
                local: name.clone(),
                cap_name: format!("{name}{suffix}"),
            });
            values.push(val);
        }
    }

    Ok((lambda, targets, values))
}

fn dict_is_visible(root: &Dict, ctx: &MaterializeContext<'_>, cctx: &ClosureContext<'_>) -> bool {
    let mut stack = vec![root];
    while let Some(d) = stack.pop() {
        match d {
            Dict::Value { module, name }
                if !can_emit_global(
                    module,
                    name,
                    ctx.current_module,
                    cctx.visible_external_globals,
                    cctx.export_generics,
                ) =>
            {
                return false;
            }
            Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
                for a in args {
                    stack.push(a);
                }
            }
            Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => stack.push(dict),
            Dict::Apply { func, args } => {
                stack.push(func);
                for a in args {
                    stack.push(a);
                }
            }
            _ => {}
        }
    }
    true
}

fn body_is_visible(root: &Expr, ctx: &MaterializeContext<'_>, cctx: &ClosureContext<'_>) -> bool {
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Global { module, name, .. }
                if !can_emit_global(
                    module,
                    name,
                    ctx.current_module,
                    cctx.visible_external_globals,
                    cctx.export_generics,
                ) =>
            {
                return false;
            }
            ExprKind::Con(c) if !ctx.can_emit_ctor(c) => return false,
            ExprKind::Dicts(_, dicts) if !dicts.iter().all(|d| dict_is_visible(d, ctx, cctx)) => {
                return false;
            }
            ExprKind::Method { dict, .. } if !dict_is_visible(dict, ctx, cctx) => return false,
            _ => {}
        }
        let mut pat_ok = true;
        each_expr_pat(e, true, &mut |pat| {
            walk_pat(pat, &mut |p| {
                if let Pat::Con(c, _) = p
                    && !ctx.can_emit_ctor(c)
                {
                    pat_ok = false;
                }
            });
        });
        if !pat_ok {
            return false;
        }
        e.each_child(&mut |child| stack.push(child));
    }
    true
}

#[cfg(feature = "typed-ir")]
fn instantiate_closure_types(env: &Env<'_>, lambda: &mut Expr) -> Result<(), StopReason> {
    if env.is_from_def() {
        let pairs: Vec<(&str, &TypeRef)> = env
            .type_subst()
            .map_or_default(|s| s.iter().map(|(k, v)| (k.as_str(), v)).collect());
        let keys: Vec<&str> = pairs.iter().map(|&(k, _)| k).collect();
        if !all_free_type_vars_in(lambda, &keys) {
            return Err(StopReason::Unmaterializable);
        }
        if !pairs.is_empty() {
            subst_types(lambda, &pairs);
        }
    }
    if let ExprKind::Lambda { params, body } = &mut lambda.kind {
        lambda.ty = lambda_type(params, body);
    }
    Ok(())
}

#[cfg(feature = "typed-ir")]
fn lambda_type(params: &[Param], body: &Expr) -> Option<TypeRef> {
    let mut ty = body.ty.clone()?;
    for p in params.iter().rev() {
        let param_ty = p.ty.clone()?;
        ty = TypeRef::new(IrType::Fun {
            param: param_ty,
            stage: p.stage,
            result: ty,
        });
    }
    Some(ty)
}
