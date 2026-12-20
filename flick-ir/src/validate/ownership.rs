//! Fail-closed validation of [`OwnershipSummary`] and [`OwnershipEvidence`]
//! claims against the actual module IR before any optimizer or backend may
//! enable destructive reuse or elide copies/RC operations.

use std::collections::{BTreeMap, BTreeSet};

use super::Validator;
use super::ownership_safety::{SafetyViolation, ScanCtx, scan_binding_safety};
use crate::{
    Expr, ExprKind, ItemKind, Module, OwnershipEvidence, OwnershipFact, OwnershipSite,
    OwnershipSummary, ParamRetention, Pat, ResultOwnership, Retention, Stmt, StorageOwner,
};

impl Validator<'_> {
    pub(super) fn check_module_ownership(&mut self, module: &Module) {
        let mut values: BTreeMap<&str, &Expr> = BTreeMap::new();
        let mut foreign_retentions: BTreeMap<(&str, &str), Option<Retention>> = BTreeMap::new();
        for item in &module.items {
            match &item.kind {
                ItemKind::Value { name, body, .. } => {
                    values.insert(name.as_str(), body);
                }
                ItemKind::Foreign(f) => {
                    foreign_retentions
                        .insert((module.name.as_str(), f.name.as_str()), f.adapter.retention);
                }
                _ => {}
            }
        }
        for exported in &module.exports.values {
            let Some(summary) = &exported.ownership else {
                continue;
            };
            self.check_ownership_summary(
                &exported.name,
                summary,
                values.get(exported.name.as_str()).copied(),
            );
        }
        for claim in &module.exports.ownership_evidence {
            self.check_ownership_claim(claim, &values, &foreign_retentions);
        }
    }

    fn check_ownership_summary(
        &mut self,
        name: &str,
        summary: &OwnershipSummary,
        body: Option<&Expr>,
    ) {
        if let Err(reason) = summary.validate_shape() {
            self.problems.push(format!(
                "invalid ownership summary on `{}.{name}`: {reason}",
                self.module
            ));
            return;
        }
        let Some(body) = body else {
            self.problems.push(format!(
                "ownership summary names missing value `{}.{name}`",
                self.module
            ));
            return;
        };
        let params = lambda_params(body);
        if summary.params.len() != params.len() {
            self.problems.push(format!(
                "ownership summary on `{}.{name}` declares {} parameters, but IR has {}",
                self.module,
                summary.params.len(),
                params.len()
            ));
            return;
        }
        if let ResultOwnership::PassthroughParam(idx) = summary.result
            && let Some(param) = params.get(idx)
            && param_is_shared_storage(param.ty.as_deref())
        {
            self.problems.push(format!(
                "ownership summary on `{}.{name}` passes through shared storage as exclusive",
                self.module
            ));
        }
        for (idx, (p_sum, p_ir)) in summary.params.iter().zip(&params).enumerate() {
            if p_sum.retention == ParamRetention::ExclusiveWrite
                && param_is_shared_storage(p_ir.ty.as_deref())
            {
                self.problems.push(format!(
                    "ownership summary on `{}.{name}` claims ExclusiveWrite for shared storage parameter {idx}",
                    self.module
                ));
            }
        }
    }

    fn check_ownership_claim(
        &mut self,
        claim: &OwnershipEvidence,
        values: &BTreeMap<&str, &Expr>,
        foreign_retentions: &BTreeMap<(&str, &str), Option<Retention>>,
    ) {
        if let Err(reason) = claim.validate_shape() {
            self.problems.push(format!(
                "invalid ownership evidence in `{}.{}`: {reason}",
                self.module, claim.item
            ));
            return;
        }
        let Some(&body) = values.get(claim.item.as_str()) else {
            self.problems.push(format!(
                "stale ownership evidence references missing item `{}.{}`",
                self.module, claim.item
            ));
            return;
        };
        if !site_exists_in_expr(body, &claim.site) {
            self.problems.push(format!(
                "stale ownership evidence in `{}.{}` does not match any site in IR",
                self.module, claim.item
            ));
            return;
        }
        let binding = match &claim.site {
            OwnershipSite::MoveLocal { binding }
            | OwnershipSite::RecordUpdate { binding, .. }
            | OwnershipSite::AggregateSlot { binding } => Some(binding.as_str()),
            OwnershipSite::Storage { .. } | OwnershipSite::CallArg { .. } => None,
        };
        if let Some(binding) = binding
            && matches!(
                claim.fact,
                OwnershipFact::ExclusiveAllocation { .. } | OwnershipFact::NonDuplicableMove
            )
        {
            let mut safety = BTreeSet::new();
            let ctx = ScanCtx {
                binding,
                closure_depth: 0,
                decl_depth: None,
                in_sync_borrow: false,
                foreign_retentions,
            };
            scan_binding_safety(body, ctx, &mut safety);
            for violation in safety {
                if violation == SafetyViolation::LiveAfterUpdate
                    && !matches!(claim.site, OwnershipSite::RecordUpdate { .. })
                {
                    continue;
                }
                self.problems.push(format!(
                    "corrupt ownership claim on `{}.{}` binding `{binding}`: {}",
                    self.module,
                    claim.item,
                    violation.reason()
                ));
            }
        }
    }
}

fn lambda_params(mut expr: &Expr) -> Vec<&crate::Param> {
    let mut out = Vec::new();
    while let ExprKind::Abstract(_, inner) = &expr.kind {
        expr = inner;
    }
    while let ExprKind::Lambda { params, body } = &expr.kind {
        out.extend(params.iter());
        expr = body;
    }
    out
}

pub(super) fn param_is_shared_storage(ty: Option<&crate::IrType>) -> bool {
    ty.and_then(crate::StorageLayout::from_type)
        .is_some_and(|l| l.owner == StorageOwner::Shared)
}

fn site_exists_in_expr(expr: &Expr, site: &OwnershipSite) -> bool {
    let mut found = false;
    walk_site(expr, site, &mut found);
    found
}

fn walk_site(expr: &Expr, site: &OwnershipSite, found: &mut bool) {
    if *found {
        return;
    }
    match (site, &expr.kind) {
        (OwnershipSite::MoveLocal { binding }, ExprKind::Local(name)) if name == binding => {
            *found = true;
            return;
        }
        (
            OwnershipSite::RecordUpdate { binding, fields },
            ExprKind::Update(..) | ExprKind::RecordOverlay(..),
        ) if record_update_parts(expr).is_some_and(|(base, updates)| {
            matches!(&base.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == binding)
                && fields.iter().all(|f| updates.iter().any(|(u, _)| u == f))
        }) =>
        {
            *found = true;
            return;
        }
        (OwnershipSite::Storage { op, .. }, ExprKind::Storage(storage)) if storage.op == *op => {
            *found = true;
            return;
        }
        (OwnershipSite::AggregateSlot { binding }, ExprKind::Block(stmts, _))
            if stmts.iter().any(|s| match s {
                Stmt::Var { name, .. } => name == binding,
                Stmt::Let { pat, .. } => pat_binds(pat, binding),
                _ => false,
            }) =>
        {
            *found = true;
            return;
        }
        (OwnershipSite::AggregateSlot { binding }, ExprKind::Lambda { params, .. })
            if params.iter().any(|p| pat_binds(&p.pat, binding)) =>
        {
            *found = true;
            return;
        }
        (
            OwnershipSite::CallArg {
                module,
                callee,
                index,
            },
            ExprKind::App { .. },
        ) => {
            let (head, args) = app_spine(expr);
            let head = peel_dicts(head);
            if let ExprKind::Global {
                module: m, name: n, ..
            } = &head.kind
                && m == module
                && n == callee
                && *index < args.len()
            {
                *found = true;
                return;
            }
        }
        _ => {}
    }
    expr.each_child(&mut |child| walk_site(child, site, found));
}

pub(super) fn peel_dicts(mut expr: &Expr) -> &Expr {
    while let ExprKind::Dicts(inner, _) | ExprKind::Lift(inner, _) = &expr.kind {
        expr = inner;
    }
    expr
}

pub(super) fn app_spine(expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args = Vec::new();
    let mut head = expr;
    while let ExprKind::App { func, arg, .. } = &head.kind {
        args.push(&**arg);
        head = func;
    }
    args.reverse();
    (head, args)
}

pub(super) fn record_update_parts(expr: &Expr) -> Option<(&Expr, &[(String, Expr)])> {
    match &expr.kind {
        ExprKind::Update(base, fields) => Some((base, fields.as_slice())),
        ExprKind::RecordOverlay(base, right) => {
            let ExprKind::Record(fields) = &right.kind else {
                return None;
            };
            Some((base, fields.as_slice()))
        }
        _ => None,
    }
}

pub(super) fn pat_binds(pat: &Pat, target: &str) -> bool {
    let mut names = BTreeSet::new();
    collect_pat_names(pat, &mut names);
    names.contains(target)
}

fn collect_pat_names<'a>(pat: &'a Pat, out: &mut BTreeSet<&'a str>) {
    match pat {
        Pat::Bind(name) => {
            out.insert(name.as_str());
        }
        Pat::Tuple(items) | Pat::Con(_, items) | Pat::Or(items) => {
            for p in items {
                collect_pat_names(p, out);
            }
        }
        Pat::List(items, rest) => {
            for p in items {
                collect_pat_names(p, out);
            }
            if let Some(rest) = rest {
                collect_pat_names(rest, out);
            }
        }
        Pat::Record(fields) => {
            for (_, p) in fields {
                collect_pat_names(p, out);
            }
        }
        Pat::As(inner, name) => {
            collect_pat_names(inner, out);
            out.insert(name.as_str());
        }
        Pat::Wild | Pat::Lit(_) => {}
    }
}
