//! IR & type rewriters for pure-stage specialized copies and their call sites.

use std::collections::{HashMap, HashSet};
use std::mem;

use flick_ir::{Expr, ExprKind, Stage, Stmt};
#[cfg(feature = "typed-ir")]
use flick_ir::{IrType, TypeRef};

use super::{bind_pat, bind_pats, unbind};

pub(super) struct RewriteTarget<'a> {
    pub old_mod: &'a str,
    pub old_name: &'a str,
    pub new_mod: &'a str,
    pub new_name: &'a str,
    pub arity: usize,
    pub cb_params: &'a HashMap<String, usize>,
    pub cb_param_indices: &'a [(usize, String, usize)],
    pub preserve_types: bool,
}

enum RtCallKind {
    Callback(usize),
    SelfRec,
}

pub(super) fn rewrite_body_pure(
    e: &mut Expr,
    target: &RewriteTarget<'_>,
    shadowed: &mut HashSet<String>,
) {
    match &mut e.kind {
        ExprKind::Local(name) => {
            #[cfg(feature = "typed-ir")]
            if target.preserve_types
                && !shadowed.contains(name)
                && let Some(&cb_arity) = target.cb_params.get(name)
                && let Some(ty) = e.ty.take()
            {
                e.ty = Some(purify_fun_type(&ty, cb_arity));
            }
            #[cfg(not(feature = "typed-ir"))]
            let _ = name;
        }
        ExprKind::App { stage, .. } if *stage == Stage::Runtime => {
            if let Some(kind) = classify_rt_call(e, target, shadowed) {
                match kind {
                    RtCallKind::Callback(cb_arity) => {
                        rewrite_cb_call_chain(e, cb_arity, target, shadowed);
                    }
                    RtCallKind::SelfRec => {
                        rewrite_self_call_chain(e, target, shadowed);
                    }
                }
                return;
            }
            e.each_child_mut(&mut |c| rewrite_body_pure(c, target, shadowed));
        }
        ExprKind::Lambda { params, body } => {
            let added = bind_pats(params.iter().map(|p| &p.pat), shadowed);
            rewrite_body_pure(body, target, shadowed);
            unbind(added, shadowed);
        }
        ExprKind::Block(stmts, tail) => {
            let mut added = Vec::new();
            for stmt in stmts {
                match stmt {
                    Stmt::Let { pat, value, .. } => {
                        rewrite_body_pure(value, target, shadowed);
                        added.extend(bind_pat(pat, shadowed));
                    }
                    Stmt::Var { name, value, .. } => {
                        rewrite_body_pure(value, target, shadowed);
                        if shadowed.insert(name.clone()) {
                            added.push(name.clone());
                        }
                    }
                    Stmt::Assign(_, value) | Stmt::Expr(value) => {
                        rewrite_body_pure(value, target, shadowed);
                    }
                    Stmt::Fun { name, value, .. } => {
                        if shadowed.insert(name.clone()) {
                            added.push(name.clone());
                        }
                        rewrite_body_pure(value, target, shadowed);
                    }
                }
            }
            rewrite_body_pure(tail, target, shadowed);
            unbind(added, shadowed);
        }
        ExprKind::Match(scrut, arms) => {
            rewrite_body_pure(scrut, target, shadowed);
            for arm in arms {
                let added = bind_pat(&arm.pat, shadowed);
                if let Some(g) = &mut arm.guard {
                    rewrite_body_pure(g, target, shadowed);
                }
                rewrite_body_pure(&mut arm.body, target, shadowed);
                unbind(added, shadowed);
            }
        }
        ExprKind::Each {
            stop,
            pat,
            source,
            body,
            ..
        } => {
            if let Some(s) = stop {
                rewrite_body_pure(s, target, shadowed);
            }
            rewrite_body_pure(source, target, shadowed);
            let added = bind_pat(pat, shadowed);
            rewrite_body_pure(body, target, shadowed);
            unbind(added, shadowed);
        }
        _ => {
            e.each_child_mut(&mut |c| rewrite_body_pure(c, target, shadowed));
        }
    }
}

fn classify_rt_call(
    e: &Expr,
    target: &RewriteTarget<'_>,
    shadowed: &HashSet<String>,
) -> Option<RtCallKind> {
    let mut len = 0usize;
    let mut cur = e;
    while let ExprKind::App { func, .. } = &cur.kind {
        len += 1;
        cur = func;
    }
    match &cur.kind {
        ExprKind::Local(name) if !shadowed.contains(name) => target
            .cb_params
            .get(name)
            .copied()
            .filter(|&a| a == len)
            .map(RtCallKind::Callback),
        ExprKind::Global { module, name, .. }
            if module == target.old_mod && name == target.old_name && len == target.arity =>
        {
            Some(RtCallKind::SelfRec)
        }
        _ => None,
    }
}

fn rewrite_cb_call_chain(
    e: &mut Expr,
    depth: usize,
    target: &RewriteTarget<'_>,
    shadowed: &mut HashSet<String>,
) {
    if let ExprKind::App {
        func, arg, stage, ..
    } = &mut e.kind
    {
        if *stage == Stage::Runtime {
            *stage = Stage::Pure;
        }
        rewrite_body_pure(arg, target, shadowed);
        if depth > 1 {
            rewrite_cb_call_chain(func, depth - 1, target, shadowed);
            #[cfg(feature = "typed-ir")]
            if target.preserve_types
                && let Some(ty) = func.ty.take()
            {
                func.ty = Some(purify_fun_type(&ty, depth - 1));
            }
        } else {
            rewrite_body_pure(func, target, shadowed);
        }
    }
}

fn rewrite_self_call_chain(
    e: &mut Expr,
    target: &RewriteTarget<'_>,
    shadowed: &mut HashSet<String>,
) {
    fn step(
        e: &mut Expr,
        remaining: usize,
        target: &RewriteTarget<'_>,
        shadowed: &mut HashSet<String>,
    ) {
        if remaining == 0 {
            if let ExprKind::Global { module, name, .. } = &mut e.kind {
                target.new_mod.clone_into(module);
                target.new_name.clone_into(name);
                #[cfg(feature = "typed-ir")]
                if target.preserve_types
                    && let Some(ty) = e.ty.take()
                {
                    e.ty = Some(purify_callee_type(&ty, target.cb_param_indices));
                }
            }
            return;
        }
        if let ExprKind::App {
            func, arg, stage, ..
        } = &mut e.kind
        {
            if *stage == Stage::Runtime {
                *stage = Stage::Pure;
            }
            rewrite_body_pure(arg, target, shadowed);
            step(func, remaining - 1, target, shadowed);
            #[cfg(feature = "typed-ir")]
            if target.preserve_types
                && let Some(ty) = func.ty.as_deref()
                && let IrType::Fun { result, .. } = ty
            {
                e.ty = Some(result.clone());
            }
        }
    }
    step(e, target.arity, target, shadowed);
}

pub(super) fn rewrite_app_chain(
    e: &mut Expr,
    this_module: &str,
    copy_name: &str,
    arity: usize,
    cb_set: &HashSet<usize>,
    preserve_types: bool,
) {
    fn step(
        e: &mut Expr,
        idx_from_left: usize,
        this_module: &str,
        copy_name: &str,
        cb_set: &HashSet<usize>,
        preserve_types: bool,
    ) {
        if idx_from_left == 0 {
            if let ExprKind::Global { module, name, .. } = &mut e.kind {
                this_module.clone_into(module);
                copy_name.clone_into(name);
                #[cfg(feature = "typed-ir")]
                if preserve_types && let Some(ty) = e.ty.take() {
                    e.ty = Some(purify_callsite_head_type(&ty, cb_set));
                }
                #[cfg(not(feature = "typed-ir"))]
                let _ = preserve_types;
            }
            return;
        }
        let arg_pos = idx_from_left - 1;
        if let ExprKind::App {
            func, arg, stage, ..
        } = &mut e.kind
        {
            if *stage == Stage::Runtime {
                *stage = Stage::Pure;
            }
            if cb_set.contains(&arg_pos)
                && let ExprKind::Lift(inner, _) = &mut arg.kind
            {
                let unlifted = mem::replace(
                    inner.as_mut(),
                    Expr::new(ExprKind::Lit(flick_ir::Lit::Unit), arg.span),
                );
                **arg = unlifted;
            }
            step(
                func,
                arg_pos,
                this_module,
                copy_name,
                cb_set,
                preserve_types,
            );
            #[cfg(feature = "typed-ir")]
            if preserve_types
                && let Some(ty) = func.ty.as_deref()
                && let IrType::Fun { result, .. } = ty
            {
                e.ty = Some(result.clone());
            }
        }
    }
    step(e, arity, this_module, copy_name, cb_set, preserve_types);
}

#[cfg(feature = "typed-ir")]
pub(super) fn purify_fun_type(ty: &TypeRef, depth: usize) -> TypeRef {
    if depth == 0 {
        return ty.clone();
    }
    match &**ty {
        IrType::Fun {
            param,
            stage,
            result,
        } => TypeRef::new(IrType::Fun {
            param: param.clone(),
            stage: if *stage == Stage::Runtime {
                Stage::Pure
            } else {
                *stage
            },
            result: purify_fun_type(result, depth - 1),
        }),
        _ => ty.clone(),
    }
}

#[cfg(feature = "typed-ir")]
pub(super) fn purify_callee_type(
    ty: &TypeRef,
    cb_param_indices: &[(usize, String, usize)],
) -> TypeRef {
    fn go(ty: &TypeRef, idx: usize, cb_param_indices: &[(usize, String, usize)]) -> TypeRef {
        match &**ty {
            IrType::Fun {
                param,
                stage,
                result,
            } => {
                let param = match cb_param_indices.iter().find(|(i, _, _)| *i == idx) {
                    Some((_, _, cb_arity)) => purify_fun_type(param, *cb_arity),
                    None => param.clone(),
                };
                TypeRef::new(IrType::Fun {
                    param,
                    stage: if *stage == Stage::Runtime {
                        Stage::Pure
                    } else {
                        *stage
                    },
                    result: go(result, idx + 1, cb_param_indices),
                })
            }
            _ => ty.clone(),
        }
    }
    go(ty, 0, cb_param_indices)
}

#[cfg(feature = "typed-ir")]
fn purify_callsite_head_type(ty: &TypeRef, cb_set: &HashSet<usize>) -> TypeRef {
    fn go(ty: &TypeRef, idx: usize, cb_set: &HashSet<usize>) -> TypeRef {
        match &**ty {
            IrType::Fun {
                param,
                stage,
                result,
            } => {
                let param = if cb_set.contains(&idx) {
                    purify_all_stages(param)
                } else {
                    param.clone()
                };
                TypeRef::new(IrType::Fun {
                    param,
                    stage: if *stage == Stage::Runtime {
                        Stage::Pure
                    } else {
                        *stage
                    },
                    result: go(result, idx + 1, cb_set),
                })
            }
            _ => ty.clone(),
        }
    }
    go(ty, 0, cb_set)
}

#[cfg(feature = "typed-ir")]
fn purify_all_stages(ty: &TypeRef) -> TypeRef {
    match &**ty {
        IrType::Fun {
            param,
            stage,
            result,
        } => TypeRef::new(IrType::Fun {
            param: param.clone(),
            stage: if *stage == Stage::Runtime {
                Stage::Pure
            } else {
                *stage
            },
            result: purify_all_stages(result),
        }),
        _ => ty.clone(),
    }
}
