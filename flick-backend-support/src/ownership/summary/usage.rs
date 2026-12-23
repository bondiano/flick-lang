//! What a function does with one of its parameters.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{
    Expr, ExprKind, OwnershipSummary, ParamRetention, Pat, Retention, StorageOp, StorageOwner,
};

use crate::ownership::{
    app_spine, is_cleanup_or_async_global, is_slice_global, pat_binders, peel_dicts,
    record_update_parts,
};

#[derive(Default, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum AccessKind {
    #[default]
    Unused,
    FieldReadOnly,
    Direct,
    Mutated,
    Escaped,
}

#[derive(Default)]
pub(super) struct ParamUsage {
    pub(super) access: AccessKind,
    pub(super) read_fields: BTreeSet<String>,
    pub(super) propagated_caps: BTreeSet<flick_ir::OwnershipCapability>,
}

impl ParamUsage {
    fn raise(&mut self, next: AccessKind) {
        if next > self.access {
            self.access = next;
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct UsageCtx<'a> {
    pub(super) module_name: &'a str,
    pub(super) param: &'a str,
    pub(super) closure_depth: usize,
    pub(super) in_sync_borrow: bool,
    pub(super) local_summaries: &'a BTreeMap<String, OwnershipSummary>,
    pub(super) imported: &'a dyn Fn(&str, &str) -> Option<OwnershipSummary>,
    pub(super) foreigns: &'a BTreeMap<(&'a str, &'a str), Option<Retention>>,
}

impl UsageCtx<'_> {
    fn deeper(self) -> Self {
        Self {
            closure_depth: self.closure_depth + 1,
            in_sync_borrow: false,
            ..self
        }
    }
}

pub(super) fn scan_param_usage(expr: &Expr, ctx: UsageCtx<'_>, usage: &mut ParamUsage) {
    let mut stack = vec![(expr, ctx)];
    while let Some((cur, ctx)) = stack.pop() {
        match &cur.kind {
            ExprKind::Local(n) | ExprKind::Var(n) if n == ctx.param => {
                if ctx.closure_depth > 0 && !ctx.in_sync_borrow {
                    usage.raise(AccessKind::Escaped);
                } else {
                    usage.raise(AccessKind::Direct);
                }
            }
            ExprKind::Field(base, field)
                if matches!(&base.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == ctx.param) =>
            {
                if ctx.closure_depth > 0 && !ctx.in_sync_borrow {
                    usage.raise(AccessKind::Escaped);
                }
                usage.read_fields.insert(field.label.clone());
                usage.raise(AccessKind::FieldReadOnly);
            }
            ExprKind::Update(..) | ExprKind::RecordOverlay(..)
                if record_update_parts(cur).is_some_and(|(base, _)| {
                    matches!(&base.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == ctx.param)
                }) =>
            {
                let (_, fields) = record_update_parts(cur).expect("matched update");
                if ctx.closure_depth > 0 && !ctx.in_sync_borrow {
                    usage.raise(AccessKind::Escaped);
                }
                usage.raise(AccessKind::Mutated);
                for (_, v) in fields {
                    stack.push((v, ctx));
                }
            }
            ExprKind::Lambda { params, body } => {
                if params.iter().any(|p| pat_binders(&p.pat).contains(&ctx.param)) {
                    continue;
                }
                let next = if ctx.in_sync_borrow {
                    UsageCtx {
                        in_sync_borrow: false,
                        ..ctx
                    }
                } else {
                    ctx.deeper()
                };
                stack.push((body, next));
            }
            ExprKind::Task(inner) | ExprKind::Generate { body: inner, .. } => {
                stack.push((inner, ctx.deeper()));
            }
            ExprKind::Storage(storage) => scan_storage_usage(storage, ctx, usage, &mut stack),
            ExprKind::Record(fields) => {
                for (_, v) in fields {
                    if matches!(&v.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == ctx.param) {
                        usage.raise(AccessKind::Escaped);
                    }
                    stack.push((v, ctx));
                }
            }
            ExprKind::Tuple(items) | ExprKind::List(items) => {
                for item in items {
                    if matches!(&item.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == ctx.param)
                    {
                        usage.raise(AccessKind::Escaped);
                    }
                    stack.push((item, ctx));
                }
            }
            ExprKind::App { .. } => scan_app_usage(cur, ctx, usage, &mut stack),
            ExprKind::Block(stmts, tail) => scan_block_usage(stmts, tail, ctx, &mut stack),
            ExprKind::Match(scrut, arms) => scan_match_usage(scrut, arms, ctx, usage, &mut stack),
            _ => cur.each_child(&mut |c| stack.push((c, ctx))),
        }
    }
}

fn scan_block_usage<'a>(
    stmts: &'a [flick_ir::Stmt],
    tail: &'a Expr,
    ctx: UsageCtx<'a>,
    stack: &mut Vec<(&'a Expr, UsageCtx<'a>)>,
) {
    for stmt in stmts {
        match stmt {
            flick_ir::Stmt::Let { pat, value, .. } => {
                stack.push((value, ctx));
                if pat_binders(pat).contains(&ctx.param) {
                    return;
                }
            }
            flick_ir::Stmt::Var { name, value, .. } => {
                stack.push((value, ctx));
                if name == ctx.param {
                    return;
                }
            }
            flick_ir::Stmt::Assign(_, value) | flick_ir::Stmt::Expr(value) => {
                stack.push((value, ctx));
            }
            flick_ir::Stmt::Fun { name, value, .. } => {
                stack.push((value, ctx.deeper()));
                if name == ctx.param {
                    return;
                }
            }
        }
    }
    stack.push((tail, ctx));
}

fn scan_match_usage<'a>(
    scrut: &'a Expr,
    arms: &'a [flick_ir::Arm],
    ctx: UsageCtx<'a>,
    usage: &mut ParamUsage,
    stack: &mut Vec<(&'a Expr, UsageCtx<'a>)>,
) {
    stack.push((scrut, ctx));
    let is_scrut = matches!(&scrut.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == ctx.param);
    for arm in arms {
        if is_scrut
            && let Pat::List(_, Some(rest)) = &arm.pat
            && !matches!(rest.as_ref(), Pat::Wild)
        {
            usage.raise(AccessKind::Escaped);
        }
        if pat_binders(&arm.pat).contains(&ctx.param) {
            continue;
        }
        if let Some(g) = &arm.guard {
            stack.push((g, ctx));
        }
        stack.push((&arm.body, ctx));
    }
}

fn scan_storage_usage<'a>(
    storage: &'a flick_ir::StorageExpr,
    ctx: UsageCtx<'a>,
    usage: &mut ParamUsage,
    stack: &mut Vec<(&'a Expr, UsageCtx<'a>)>,
) {
    match &storage.op {
        StorageOp::Borrow { .. } if storage.operands.len() == 2 => {
            stack.push((&storage.operands[0], ctx));
            stack.push((
                &storage.operands[1],
                UsageCtx {
                    in_sync_borrow: true,
                    ..ctx
                },
            ));
        }
        StorageOp::Store { owner, .. } if *owner != StorageOwner::Shared => {
            if let Some(recv) = storage.operands.first()
                && matches!(&recv.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == ctx.param)
            {
                usage.raise(AccessKind::Mutated);
            }
            for op in &storage.operands {
                stack.push((op, ctx));
            }
        }
        StorageOp::Load { field, .. }
            if storage.operands.first().is_some_and(
                |recv| matches!(&recv.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == ctx.param),
            ) =>
        {
            if ctx.closure_depth > 0 && !ctx.in_sync_borrow {
                usage.raise(AccessKind::Escaped);
            }
            usage.read_fields.insert(field.clone());
            usage.raise(AccessKind::FieldReadOnly);
        }
        _ => {
            for op in &storage.operands {
                stack.push((op, ctx));
            }
        }
    }
}

fn scan_app_usage<'a>(
    expr: &'a Expr,
    ctx: UsageCtx<'a>,
    usage: &mut ParamUsage,
    stack: &mut Vec<(&'a Expr, UsageCtx<'a>)>,
) {
    let (head, args) = app_spine(expr);
    let head = peel_dicts(head);
    for (idx, &(arg, _)) in args.iter().enumerate() {
        let passes_param =
            matches!(&arg.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == ctx.param);
        if passes_param {
            match &head.kind {
                ExprKind::Local(_)
                | ExprKind::Var(_)
                | ExprKind::Method { .. }
                | ExprKind::Con(_) => {
                    usage.raise(AccessKind::Escaped);
                }
                ExprKind::Global { module, name, .. } => {
                    if is_slice_global(module, name) || is_cleanup_or_async_global(module, name) {
                        usage.raise(AccessKind::Escaped);
                    } else if let Some(ret) = ctx.foreigns.get(&(module.as_str(), name.as_str())) {
                        // the result may hold one that is kept for the call
                        usage.raise(if *ret == Some(Retention::Call) {
                            AccessKind::Direct
                        } else {
                            AccessKind::Escaped
                        });
                    } else {
                        let callee = if module == ctx.module_name {
                            ctx.local_summaries.get(name).cloned()
                        } else {
                            (ctx.imported)(module, name)
                        };
                        match callee.and_then(|s| {
                            usage
                                .propagated_caps
                                .extend(s.required_capabilities.iter().copied());
                            // a partial application holds its arguments
                            let param = s.params.get(idx)?;
                            (args.len() >= s.params.len()).then_some(param.retention)
                        }) {
                            Some(ParamRetention::ReadLoanOnly) => {
                                usage.raise(AccessKind::FieldReadOnly);
                            }
                            Some(ParamRetention::ExclusiveWrite) => {
                                usage.raise(AccessKind::Mutated);
                            }
                            Some(ParamRetention::ConsumedNoRetain) => {
                                usage.raise(AccessKind::Direct);
                            }
                            Some(ParamRetention::RetainedOrShared) | None => {
                                usage.raise(AccessKind::Escaped);
                            }
                        }
                    }
                }
                _ => usage.raise(AccessKind::Escaped),
            }
        } else {
            stack.push((arg, ctx));
        }
    }
    stack.push((head, ctx));
}
