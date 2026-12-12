//! Shared IR node traversal and lexical `EvidenceScope` tracking.
//!
//! Both [`build`](super::build) and [`validate`](super::validate) walk `flick_ir::Expr` trees
//! through these helpers so child-index steps (`Expr::each_child`) and De Bruijn scopes stay
//! strictly identical between extraction and cross-validation.

use flick_ir::{Dict, Expr, ExprKind, Item, ItemKind, Module, Pat, Program, Stmt};

use super::error::SidecarError;
use super::model::{EvidenceSiteKind, ExprRoot, ItemRef, NodeRef};
use crate::ir::identity::body::collect_pat_binders;
use crate::ir::identity::evidence::EvidenceScope;
use crate::ir::identity::logical::{DefId, ModuleIdentity};

/// Checks whether `def_id` belongs to the defining module and application site of `identity`.
#[must_use]
pub(super) fn def_id_matches_module(def_id: &DefId, identity: &ModuleIdentity) -> bool {
    match identity {
        ModuleIdentity::Source(id) => {
            def_id.origin() == id.package
                && def_id.entity().module == id.name
                && def_id.application().is_none()
        }
        ModuleIdentity::Application { template, site } => {
            def_id.origin() == template.package
                && def_id.entity().module == template.name
                && def_id.application() == Some(site)
        }
    }
}

/// Resolves an [`ItemRef`] to its enclosing `(Module, Item)` inside `program`.
pub(super) fn resolve_item(
    program: &Program,
    item_ref: ItemRef,
) -> Result<(&Module, &Item), SidecarError> {
    let module = program
        .modules
        .get(item_ref.module_index as usize)
        .ok_or(SidecarError::DanglingItemRef(item_ref))?;
    let item = module
        .items
        .get(item_ref.item_index as usize)
        .ok_or(SidecarError::DanglingItemRef(item_ref))?;
    Ok((module, item))
}

/// Resolves the root expression and initial [`EvidenceScope`] for `(item, root)`.
pub(super) fn resolve_root<'a>(
    item: &'a Item,
    root: &ExprRoot,
    instance_type_params: &[String],
) -> Option<(&'a Expr, EvidenceScope)> {
    match (&item.kind, root) {
        (
            ItemKind::Value {
                type_params,
                dicts,
                body,
                ..
            },
            ExprRoot::Body,
        ) => Some((
            body,
            EvidenceScope::new()
                .with_type_vars(type_params.iter().cloned())
                .with_givens(dicts.iter().cloned()),
        )),
        (ItemKind::Destructure { body, .. }, ExprRoot::Body) => Some((body, EvidenceScope::new())),
        (ItemKind::Instance { info, methods }, ExprRoot::InstanceMethod(method_name)) => {
            let (_, body) = methods.iter().find(|(name, _)| name == method_name)?;
            Some((
                body,
                EvidenceScope::new()
                    .with_type_vars(instance_type_params.iter().cloned())
                    .with_givens(info.context.iter().cloned()),
            ))
        }
        (ItemKind::Foreign(foreign), ExprRoot::ForeignCatch) => {
            let catch = foreign.catch.as_ref()?;
            Some((catch, EvidenceScope::new()))
        }
        _ => None,
    }
}

/// Walks every `ExprKind::Method` and `ExprKind::Dicts` site inside `expr`, invoking `visit`
/// with `(steps, site_kind, dict_index, dict, scope)` in exact `Expr::each_child` order.
pub(super) fn walk_expr_evidence<'a, F>(
    expr: &'a Expr,
    scope: &mut EvidenceScope,
    steps: &mut Vec<u32>,
    visit: &mut F,
) -> Result<(), SidecarError>
where
    F: FnMut(&[u32], EvidenceSiteKind, u32, &'a Dict, &EvidenceScope) -> Result<(), SidecarError>,
{
    match &expr.kind {
        ExprKind::Method { dict, .. } => {
            visit(steps, EvidenceSiteKind::Method, 0, dict, scope)?;
        }
        ExprKind::Dicts(_, dicts) => {
            for (idx, dict) in dicts.iter().enumerate() {
                let dict_index = u32::try_from(idx)
                    .map_err(|_| SidecarError::InvalidStructure("dict index overflow"))?;
                visit(steps, EvidenceSiteKind::DictArg, dict_index, dict, scope)?;
            }
        }
        _ => {}
    }

    let children = direct_children_with_scope(expr);
    for (idx, child) in children.into_iter().enumerate() {
        let step = u32::try_from(idx)
            .map_err(|_| SidecarError::InvalidStructure("child step overflow"))?;
        steps.push(step);
        let saved_locals = scope.locals.len();
        let saved_givens = scope.givens.len();
        let saved_type_vars = scope.type_vars.len();
        scope.locals.extend(child.extra_locals);
        scope.givens.extend(child.extra_givens);
        scope.type_vars.extend(child.extra_type_vars);
        let res = walk_expr_evidence(child.expr, scope, steps, visit);
        scope.locals.truncate(saved_locals);
        scope.givens.truncate(saved_givens);
        scope.type_vars.truncate(saved_type_vars);
        steps.pop();
        res?;
    }
    Ok(())
}

/// Resolves a [`NodeRef`] against `program`, returning the exact `&Expr` and its lexical [`EvidenceScope`].
pub(super) fn resolve_node_with_scope<'a>(
    program: &'a Program,
    node_ref: &NodeRef,
    instance_type_params: &[String],
) -> Result<(&'a Expr, EvidenceScope), SidecarError> {
    let (_, item) = resolve_item(program, node_ref.item)
        .map_err(|_| SidecarError::DanglingNodeRef(Box::new(node_ref.clone())))?;
    let (mut current, mut scope) = resolve_root(item, &node_ref.root, instance_type_params)
        .ok_or_else(|| SidecarError::DanglingNodeRef(Box::new(node_ref.clone())))?;

    for &step in &node_ref.steps {
        let mut children = direct_children_with_scope(current);
        let idx = step as usize;
        if idx >= children.len() {
            return Err(SidecarError::DanglingNodeRef(Box::new(node_ref.clone())));
        }
        let child = children.swap_remove(idx);
        scope.locals.extend(child.extra_locals);
        scope.givens.extend(child.extra_givens);
        scope.type_vars.extend(child.extra_type_vars);
        current = child.expr;
    }
    Ok((current, scope))
}

/// Checks whether `steps` resolves to an existing descendant expression of `root` via `Expr::each_child`.
#[must_use]
pub(super) fn expr_path_exists(root: &Expr, steps: &[u32]) -> bool {
    let mut current = root;
    for &step in steps {
        let mut target: Option<&Expr> = None;
        let mut idx = 0_u32;
        current.each_child(&mut |child| {
            if idx == step {
                target = Some(child);
            }
            idx = idx.saturating_add(1);
        });
        let Some(next) = target else {
            return false;
        };
        current = next;
    }
    true
}

struct ChildStep<'a> {
    expr: &'a Expr,
    extra_locals: Vec<String>,
    extra_givens: Vec<String>,
    extra_type_vars: Vec<String>,
}

impl<'a> ChildStep<'a> {
    fn plain(expr: &'a Expr) -> Self {
        Self {
            expr,
            extra_locals: Vec::new(),
            extra_givens: Vec::new(),
            extra_type_vars: Vec::new(),
        }
    }
}

fn pat_binders_lossy(pat: &Pat) -> Vec<String> {
    collect_pat_binders(pat).unwrap_or_default()
}

/// Returns direct children of `expr` in exact [`flick_ir::Expr::each_child`] order paired with
/// the lexical binders each child sees on top of the parent scope.
fn direct_children_with_scope(expr: &Expr) -> Vec<ChildStep<'_>> {
    match &expr.kind {
        ExprKind::Abstract(dicts, inner) => vec![ChildStep {
            expr: inner,
            extra_locals: Vec::new(),
            extra_givens: dicts.clone(),
            extra_type_vars: Vec::new(),
        }],
        ExprKind::Lambda { params, body } => {
            let mut locals = Vec::new();
            for param in params {
                locals.extend(pat_binders_lossy(&param.pat));
            }
            vec![ChildStep {
                expr: body,
                extra_locals: locals,
                extra_givens: Vec::new(),
                extra_type_vars: Vec::new(),
            }]
        }
        ExprKind::Block(stmts, result) => block_children(stmts, result),
        ExprKind::Match(scrutinee, arms) => {
            let mut out = vec![ChildStep::plain(scrutinee)];
            for arm in arms {
                let binders = pat_binders_lossy(&arm.pat);
                if let Some(guard) = &arm.guard {
                    out.push(ChildStep {
                        expr: guard,
                        extra_locals: binders.clone(),
                        extra_givens: Vec::new(),
                        extra_type_vars: Vec::new(),
                    });
                }
                out.push(ChildStep {
                    expr: &arm.body,
                    extra_locals: binders,
                    extra_givens: Vec::new(),
                    extra_type_vars: Vec::new(),
                });
            }
            out
        }
        ExprKind::Each {
            source,
            stop,
            pat,
            body,
            ..
        } => {
            // Order must match `flick_ir::Expr::each_loop_child`: source, optional stop, body.
            let mut out = vec![ChildStep::plain(source)];
            if let Some(stop) = stop {
                out.push(ChildStep::plain(stop));
            }
            out.push(ChildStep {
                expr: body,
                extra_locals: pat_binders_lossy(pat),
                extra_givens: Vec::new(),
                extra_type_vars: Vec::new(),
            });
            out
        }
        ExprKind::Handle(handler) => {
            let mut out = Vec::new();
            for handled in &handler.effects {
                for op in &handled.operations {
                    out.push(ChildStep::plain(&op.function));
                }
            }
            out.push(ChildStep::plain(&handler.body));
            if let Some(ret) = &handler.ret {
                out.push(ChildStep::plain(ret));
            }
            for arm in &handler.errors {
                let binders = pat_binders_lossy(&arm.pat);
                if let Some(guard) = &arm.guard {
                    out.push(ChildStep {
                        expr: guard,
                        extra_locals: binders.clone(),
                        extra_givens: Vec::new(),
                        extra_type_vars: Vec::new(),
                    });
                }
                out.push(ChildStep {
                    expr: &arm.body,
                    extra_locals: binders,
                    extra_givens: Vec::new(),
                    extra_type_vars: Vec::new(),
                });
            }
            out
        }
        _ => {
            let mut out = Vec::new();
            expr.each_child(&mut |child| out.push(ChildStep::plain(child)));
            out
        }
    }
}

fn block_children<'a>(stmts: &'a [Stmt], result: &'a Expr) -> Vec<ChildStep<'a>> {
    let mut out = Vec::with_capacity(stmts.len() + 1);
    let mut accumulated_locals = Vec::new();
    for stmt in stmts {
        match stmt {
            Stmt::Let { pat, value, .. } => {
                out.push(ChildStep {
                    expr: value,
                    extra_locals: accumulated_locals.clone(),
                    extra_givens: Vec::new(),
                    extra_type_vars: Vec::new(),
                });
                accumulated_locals.extend(pat_binders_lossy(pat));
            }
            Stmt::Var { name, value, .. } => {
                out.push(ChildStep {
                    expr: value,
                    extra_locals: accumulated_locals.clone(),
                    extra_givens: Vec::new(),
                    extra_type_vars: Vec::new(),
                });
                accumulated_locals.push(name.clone());
            }
            Stmt::Assign(_, value) | Stmt::Expr(value) => {
                out.push(ChildStep {
                    expr: value,
                    extra_locals: accumulated_locals.clone(),
                    extra_givens: Vec::new(),
                    extra_type_vars: Vec::new(),
                });
            }
            Stmt::Fun {
                name,
                rec,
                type_params,
                dicts,
                value,
                ..
            } => {
                let mut locals = accumulated_locals.clone();
                if *rec {
                    locals.push(name.clone());
                }
                out.push(ChildStep {
                    expr: value,
                    extra_locals: locals,
                    extra_givens: dicts.clone(),
                    extra_type_vars: type_params.clone(),
                });
                accumulated_locals.push(name.clone());
            }
        }
    }
    out.push(ChildStep {
        expr: result,
        extra_locals: accumulated_locals,
        extra_givens: Vec::new(),
        extra_type_vars: Vec::new(),
    });
    out
}
