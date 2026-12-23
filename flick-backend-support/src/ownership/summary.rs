//! Cross-module [`flick_ir::OwnershipSummary`] computation via bounded fixpoint.

mod usage;

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{
    Expr, ExprKind, ItemKind, Module, OWNERSHIP_EVIDENCE_VERSION, OwnershipSummary, ParamOwnership,
    ParamRetention, Pat, ResultOwnership, Retention, StorageOp, StorageOwner, SubobjectPath,
};

use super::{
    app_spine, foreign_retentions, is_primitive_scalar, peel_dicts, record_update_parts,
    type_is_non_duplicable,
};
use usage::{AccessKind, ParamUsage, UsageCtx, scan_param_usage};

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

    let mut settled = false;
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
        settled = !changed;
        if settled {
            break;
        }
    }
    if !settled {
        // each round only learns what one more call away keeps
        for summary in summaries.values_mut() {
            summary.result = ResultOwnership::SharedOrUnknown;
            for param in &mut summary.params {
                param.retention = ParamRetention::RetainedOrShared;
                param.exclusive_subobjects.clear();
                param.read_loan_fields.clear();
            }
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

    let result = match classify_result(module_name, body, &params, local_summaries, imported) {
        ResultOwnership::PassthroughParam(idx)
            if (params[idx].0.as_deref()).is_none_or(|name| whole_uses(body, name) > 1) =>
        {
            ResultOwnership::SharedOrUnknown
        }
        result => result,
    };
    OwnershipSummary {
        version: OWNERSHIP_EVIDENCE_VERSION,
        params: param_out,
        result,
        required_capabilities: req_caps.into_iter().collect(),
    }
}

/// How often one run of `expr` names all of `param`, at most: more than the
/// one that gives it back, and something else may refer to it. A read of a
/// part does not count.
fn whole_uses(expr: &Expr, param: &str) -> usize {
    let is_param =
        |e: &Expr| matches!(&e.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == param);
    let mut uses = 0;
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            _ if is_param(cur) => uses += 1,
            ExprKind::Field(base, _) if is_param(base) => {}
            ExprKind::If(cond, then, other) => {
                stack.push(cond);
                uses += whole_uses(then, param).max(whole_uses(other, param));
            }
            _ => cur.each_child(&mut |child| stack.push(child)),
        }
    }
    uses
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
                if let Some(summary) = summary
                    && args.len() == summary.params.len()
                {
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
