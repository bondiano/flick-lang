//! Cross-module [`flick_ir::OwnershipSummary`] computation via bounded fixpoint.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{
    Expr, ExprKind, ItemKind, Module, OWNERSHIP_EVIDENCE_VERSION, OwnershipSummary, ParamOwnership,
    ParamRetention, Pat, ResultOwnership, Retention, StorageOp, StorageOwner, SubobjectPath,
};

use super::{
    app_spine, foreign_retentions, is_cleanup_or_async_global, is_slice_global, pat_binders,
    peel_dicts, record_update_parts, type_is_non_duplicable,
};

const MAX_FIXPOINT_ROUNDS: usize = 8;

/// Computes [`OwnershipSummary`] for every top-level value in `module`,
/// consulting `imported` summaries for calls into other modules.
pub(crate) fn compute_module_summaries(
    module: &Module,
    imported: &dyn Fn(&str, &str) -> Option<OwnershipSummary>,
    non_duplicable_params: &BTreeMap<String, Vec<bool>>,
) -> BTreeMap<String, OwnershipSummary> {
    let foreigns = foreign_retentions(module);
    let mut values: Vec<(&str, &Expr)> = Vec::new();
    let mut summaries: BTreeMap<String, OwnershipSummary> = BTreeMap::new();

    for item in &module.items {
        let ItemKind::Value { name, body, .. } = &item.kind else {
            continue;
        };
        values.push((name.as_str(), body));
        let params = extract_params(body);
        let mask = non_duplicable_params.get(name.as_str());
        let param_summaries = params
            .iter()
            .enumerate()
            .map(|(idx, (pname, ty))| {
                let non_dup = mask.and_then(|m| m.get(idx).copied()).unwrap_or(false)
                    || type_is_non_duplicable(ty.as_deref());
                let _ = pname;
                ParamOwnership {
                    non_duplicable: non_dup,
                    retention: ParamRetention::ConsumedNoRetain,
                    exclusive_subobjects: Vec::new(),
                    read_loan_fields: Vec::new(),
                }
            })
            .collect();
        summaries.insert(
            name.clone(),
            OwnershipSummary {
                version: OWNERSHIP_EVIDENCE_VERSION,
                params: param_summaries,
                result: ResultOwnership::SharedOrUnknown,
                required_capabilities: Vec::new(),
            },
        );
    }

    for _ in 0..MAX_FIXPOINT_ROUNDS {
        let mut changed = false;
        for &(name, body) in &values {
            let next = summarize_item(
                module.name.as_str(),
                body,
                non_duplicable_params.get(name),
                &summaries,
                imported,
                &foreigns,
            );
            if summaries.get(name) != Some(&next) {
                summaries.insert(name.to_owned(), next);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    summaries.retain(|_, s| s.is_informative());
    summaries
}

fn extract_params(mut expr: &Expr) -> Vec<(Option<String>, Option<flick_ir::TypeRef>)> {
    let mut out = Vec::new();
    while let ExprKind::Abstract(_, inner) = &expr.kind {
        expr = inner;
    }
    while let ExprKind::Lambda { params, body } = &expr.kind {
        for p in params {
            let name = match &p.pat {
                Pat::Bind(n) => Some(n.clone()),
                _ => None,
            };
            out.push((name, p.ty.clone()));
        }
        expr = body;
    }
    out
}

fn peel_lambda_body(mut expr: &Expr) -> &Expr {
    while let ExprKind::Abstract(_, inner) = &expr.kind {
        expr = inner;
    }
    while let ExprKind::Lambda { body, .. } = &expr.kind {
        expr = body;
    }
    expr
}

fn summarize_item(
    module_name: &str,
    expr: &Expr,
    mask: Option<&Vec<bool>>,
    local_summaries: &BTreeMap<String, OwnershipSummary>,
    imported: &dyn Fn(&str, &str) -> Option<OwnershipSummary>,
    foreigns: &BTreeMap<(&str, &str), Option<Retention>>,
) -> OwnershipSummary {
    let params = extract_params(expr);
    let body = peel_lambda_body(expr);
    let mut param_out = Vec::with_capacity(params.len());
    let mut req_caps = BTreeSet::new();

    for (idx, (pname, ty)) in params.iter().enumerate() {
        let non_duplicable = mask.and_then(|m| m.get(idx).copied()).unwrap_or(false)
            || type_is_non_duplicable(ty.as_deref());
        let is_shared_storage = ty
            .as_deref()
            .and_then(flick_ir::StorageLayout::from_type)
            .is_some_and(|l| l.owner == StorageOwner::Shared);
        let Some(pname) = pname.as_deref() else {
            param_out.push(ParamOwnership {
                non_duplicable,
                retention: ParamRetention::RetainedOrShared,
                exclusive_subobjects: Vec::new(),
                read_loan_fields: Vec::new(),
            });
            continue;
        };
        let mut usage = ParamUsage::default();
        let ctx = UsageCtx {
            module_name,
            param: pname,
            closure_depth: 0,
            in_sync_borrow: false,
            local_summaries,
            imported,
            foreigns,
        };
        scan_param_usage(body, ctx, &mut usage);
        req_caps.extend(usage.propagated_caps.iter().copied());

        let retention = if is_shared_storage || usage.access == AccessKind::Escaped {
            ParamRetention::RetainedOrShared
        } else if usage.access == AccessKind::Mutated {
            ParamRetention::ExclusiveWrite
        } else if usage.access == AccessKind::FieldReadOnly && !usage.read_fields.is_empty() {
            ParamRetention::ReadLoanOnly
        } else {
            ParamRetention::ConsumedNoRetain
        };
        let exclusive_subobjects = if matches!(retention, ParamRetention::ExclusiveWrite) {
            vec![SubobjectPath::root()]
        } else {
            Vec::new()
        };
        param_out.push(ParamOwnership {
            non_duplicable,
            retention,
            exclusive_subobjects,
            read_loan_fields: usage.read_fields.into_iter().collect(),
        });
    }

    let result = classify_result(module_name, body, &params, local_summaries, imported);
    OwnershipSummary {
        version: OWNERSHIP_EVIDENCE_VERSION,
        params: param_out,
        result,
        required_capabilities: req_caps.into_iter().collect(),
    }
}

#[derive(Default, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum AccessKind {
    #[default]
    Unused,
    FieldReadOnly,
    Direct,
    Mutated,
    Escaped,
}

#[derive(Default)]
struct ParamUsage {
    access: AccessKind,
    read_fields: BTreeSet<String>,
    propagated_caps: BTreeSet<flick_ir::OwnershipCapability>,
}

impl ParamUsage {
    fn raise(&mut self, next: AccessKind) {
        if next > self.access {
            self.access = next;
        }
    }
}

#[derive(Clone, Copy)]
struct UsageCtx<'a> {
    module_name: &'a str,
    param: &'a str,
    closure_depth: usize,
    in_sync_borrow: bool,
    local_summaries: &'a BTreeMap<String, OwnershipSummary>,
    imported: &'a dyn Fn(&str, &str) -> Option<OwnershipSummary>,
    foreigns: &'a BTreeMap<(&'a str, &'a str), Option<Retention>>,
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

fn scan_param_usage(expr: &Expr, ctx: UsageCtx<'_>, usage: &mut ParamUsage) {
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
        StorageOp::Load { field, .. } => {
            if let Some(recv) = storage.operands.first()
                && matches!(&recv.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == ctx.param)
            {
                usage.read_fields.insert(field.clone());
                usage.raise(AccessKind::FieldReadOnly);
            }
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
                        if *ret != Some(Retention::Call) {
                            usage.raise(AccessKind::Escaped);
                        }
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
                            s.params.get(idx).map(|p| p.retention)
                        }) {
                            Some(ParamRetention::ReadLoanOnly) => {
                                usage.raise(AccessKind::FieldReadOnly);
                            }
                            Some(ParamRetention::ExclusiveWrite) => {
                                usage.raise(AccessKind::Mutated);
                            }
                            Some(ParamRetention::ConsumedNoRetain) => {}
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

fn classify_result(
    module_name: &str,
    body: &Expr,
    params: &[(Option<String>, Option<flick_ir::TypeRef>)],
    local_summaries: &BTreeMap<String, OwnershipSummary>,
    imported: &dyn Fn(&str, &str) -> Option<OwnershipSummary>,
) -> ResultOwnership {
    match &body.kind {
        ExprKind::Block(_, tail) => {
            classify_result(module_name, tail, params, local_summaries, imported)
        }
        ExprKind::Record(_) | ExprKind::Tuple(_) | ExprKind::List(_) => {
            ResultOwnership::FreshExclusive
        }
        ExprKind::Storage(s) if matches!(&s.op, StorageOp::Alloc { owner, .. } if *owner != StorageOwner::Shared) => {
            ResultOwnership::FreshExclusive
        }
        ExprKind::Local(n) | ExprKind::Var(n) => params
            .iter()
            .position(|(p, _)| p.as_deref() == Some(n.as_str()))
            .filter(|&idx| !is_primitive_scalar(params[idx].1.as_deref()))
            .map_or(
                ResultOwnership::SharedOrUnknown,
                ResultOwnership::PassthroughParam,
            ),
        ExprKind::Update(..) | ExprKind::RecordOverlay(..)
            if record_update_parts(body).is_some() =>
        {
            let (base, _) = record_update_parts(body).expect("matched update");
            if let ExprKind::Local(n) | ExprKind::Var(n) = &base.kind
                && let Some(idx) = params
                    .iter()
                    .position(|(p, _)| p.as_deref() == Some(n.as_str()))
            {
                return ResultOwnership::PassthroughParam(idx);
            }
            ResultOwnership::FreshExclusive
        }
        ExprKind::If(_, t, e) => {
            let a = classify_result(module_name, t, params, local_summaries, imported);
            let b = classify_result(module_name, e, params, local_summaries, imported);
            if a == b {
                a
            } else {
                ResultOwnership::SharedOrUnknown
            }
        }
        ExprKind::App { .. } => {
            let (head, args) = app_spine(body);
            let head = peel_dicts(head);
            if let ExprKind::Global { module, name, .. } = &head.kind {
                let summary = if module == module_name {
                    local_summaries.get(name).cloned()
                } else {
                    imported(module, name)
                };
                if let Some(summary) = summary {
                    return match summary.result {
                        ResultOwnership::FreshExclusive => ResultOwnership::FreshExclusive,
                        ResultOwnership::PassthroughParam(arg_idx) => args.get(arg_idx).map_or(
                            ResultOwnership::SharedOrUnknown,
                            |(arg, _)| {
                                classify_result(module_name, arg, params, local_summaries, imported)
                            },
                        ),
                        ResultOwnership::SharedOrUnknown => ResultOwnership::SharedOrUnknown,
                    };
                }
            }
            ResultOwnership::SharedOrUnknown
        }
        _ => ResultOwnership::SharedOrUnknown,
    }
}

fn is_primitive_scalar(ty: Option<&flick_ir::IrType>) -> bool {
    let Some(flick_ir::IrType::Named { module, name, args }) = ty else {
        return false;
    };
    args.is_empty()
        && module == "Prelude"
        && matches!(
            name.as_str(),
            "Int" | "Float" | "Bool" | "Unit" | "Char" | "Ordering"
        )
}
