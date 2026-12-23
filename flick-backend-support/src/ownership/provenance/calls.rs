//! Application provenance evaluation, pattern binding, and free-variable collection.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Expr, ExprKind, ParamRetention, Pat, ResultOwnership, Retention, Stmt};

use super::{Analyzer, Env, Provenance, local_name};
use crate::ownership::{
    app_spine, is_cleanup_or_async_global, is_primitive_scalar, is_slice_global, pat_binders,
    peel_dicts,
};

impl Analyzer<'_> {
    pub(super) fn eval_app(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        let (head, args) = app_spine(expr);
        let head = peel_dicts(head);
        // a constructor keeps its fields; what a function keeps of a bare local
        // follows from its summary, below
        let keeps = matches!(head.kind, ExprKind::Con(_));
        let mut operands: Vec<_> = (args.iter())
            .map(|&(arg, _)| (arg, keeps || local_name(arg).is_none()))
            .collect();
        operands.push((head, false));
        let arg_provs: Vec<_> = self
            .eval_operands(&operands, env, live_after, in_sync_borrow)
            .into_iter()
            .map(Provenance::without_parts)
            .collect();
        for &(arg, _) in &args {
            if let Some(name) = local_name(arg) {
                env.forget_parts(name, None);
            }
        }
        match &head.kind {
            ExprKind::Global { module, name, .. } => {
                let scalar = is_primitive_scalar(expr.ty.as_deref());
                self.eval_global_app((module, name), &args, &arg_provs, scalar, env, live_after)
            }
            ExprKind::Con(_) => Provenance::FreshExclusive {
                alloc_id: self.fresh_alloc(),
                fields: BTreeMap::new(),
            },
            _ => {
                for &(arg, _) in &args {
                    if let ExprKind::Local(n) | ExprKind::Var(n) = &arg.kind {
                        if env.is_exclusive(n) {
                            self.plan.stats.declined_unknown_call =
                                self.plan.stats.declined_unknown_call.saturating_add(1);
                        }
                        env.mark_shared(n);
                    }
                }
                Provenance::Unknown
            }
        }
    }

    fn eval_global_app(
        &mut self,
        (module, name): (&str, &str),
        args: &[(&Expr, flick_ir::Stage)],
        arg_provs: &[Provenance],
        scalar_result: bool,
        env: &mut Env,
        live_after: &BTreeSet<String>,
    ) -> Provenance {
        if is_slice_global(module, name) {
            for &(arg, _) in args {
                if let ExprKind::Local(n) | ExprKind::Var(n) = &arg.kind {
                    if env.is_exclusive(n) {
                        self.plan.stats.declined_sliced =
                            self.plan.stats.declined_sliced.saturating_add(1);
                    }
                    env.mark_shared(n);
                }
            }
            return Provenance::Shared;
        }
        if is_cleanup_or_async_global(module, name) {
            for &(arg, _) in args {
                let mut vars = BTreeSet::new();
                collect_free_vars(arg, &mut vars);
                for v in vars {
                    if env.is_exclusive(&v) {
                        self.plan.stats.declined_cleanup =
                            self.plan.stats.declined_cleanup.saturating_add(1);
                    }
                    if env.bindings.contains_key(&v) {
                        env.mark_shared(&v);
                    }
                }
            }
            return Provenance::Unknown;
        }
        if let Some(retention) = self.foreigns.get(&(module, name)) {
            // one kept for the call may still be a part of what the call gives
            let kept = *retention != Some(Retention::Call);
            for &(arg, _) in args {
                if let ExprKind::Local(n) | ExprKind::Var(n) = &arg.kind
                    && (kept || (!scalar_result && live_after.contains(n)))
                {
                    if env.is_exclusive(n) {
                        self.plan.stats.declined_foreign_retain =
                            self.plan.stats.declined_foreign_retain.saturating_add(1);
                    }
                    env.mark_shared(n);
                }
            }
            return Provenance::Unknown;
        }
        // a partial application holds its arguments until the last one comes
        if let Some(summary) = self.summary_for(module, name)
            && args.len() >= summary.params.len()
        {
            for (idx, &(arg, _)) in args.iter().enumerate() {
                let retention = summary
                    .params
                    .get(idx)
                    .map_or(ParamRetention::RetainedOrShared, |p| p.retention);
                if let ExprKind::Local(n) | ExprKind::Var(n) = &arg.kind {
                    match retention {
                        ParamRetention::ReadLoanOnly => {}
                        ParamRetention::ConsumedNoRetain | ParamRetention::ExclusiveWrite => {
                            if live_after.contains(n) {
                                env.mark_shared(n);
                            }
                        }
                        ParamRetention::RetainedOrShared => {
                            if env.is_exclusive(n) {
                                self.plan.stats.declined_shared =
                                    self.plan.stats.declined_shared.saturating_add(1);
                            }
                            env.mark_shared(n);
                        }
                    }
                }
            }
            if args.len() > summary.params.len() {
                return Provenance::Unknown;
            }
            return match summary.result {
                ResultOwnership::FreshExclusive => Provenance::FreshExclusive {
                    alloc_id: self.fresh_alloc(),
                    fields: BTreeMap::new(),
                },
                ResultOwnership::PassthroughParam(i) => match args.get(i) {
                    Some((arg, _)) if local_name(arg).is_some_and(|n| !env.is_exclusive(n)) => {
                        Provenance::Shared
                    }
                    _ => arg_provs.get(i).cloned().unwrap_or(Provenance::Unknown),
                },
                ResultOwnership::SharedOrUnknown => Provenance::Unknown,
            };
        }
        for &(arg, _) in args {
            if let ExprKind::Local(n) | ExprKind::Var(n) = &arg.kind {
                env.mark_shared(n);
            }
        }
        Provenance::Unknown
    }
}

pub(super) fn bind_pattern(
    pat: &Pat,
    value: &Expr,
    prov: Provenance,
    env: &mut Env,
    live_after: &BTreeSet<String>,
) {
    match pat {
        Pat::Bind(name) => {
            env.invalidated.remove(name);
            if let ExprKind::Local(src) | ExprKind::Var(src) = &value.kind {
                if live_after.contains(src) {
                    env.mark_shared(src);
                    env.bindings.insert(name.clone(), Provenance::Shared);
                    return;
                }
                env.alias_of.insert(name.clone(), src.clone());
            }
            env.bindings.insert(name.clone(), prov);
        }
        Pat::Record(fields) => {
            let src_dead = match &value.kind {
                ExprKind::Local(src) | ExprKind::Var(src) => !live_after.contains(src),
                _ => true,
            };
            if let Provenance::FreshExclusive { fields: sub, .. } = prov
                && src_dead
            {
                for (label, p) in fields {
                    let sub_prov = sub.get(label).cloned().unwrap_or(Provenance::Shared);
                    bind_pattern(p, value, sub_prov, env, live_after);
                }
            } else {
                if let Some(src) = local_name(value) {
                    env.forget_parts(src, None);
                }
                for (_, p) in fields {
                    for b in pat_binders(p) {
                        env.bindings.insert(b.to_owned(), Provenance::Shared);
                    }
                }
            }
        }
        _ => {
            if let Pat::As(..) | Pat::Or(_) = pat
                && let Some(src) = local_name(value)
                && live_after.contains(src)
            {
                env.mark_shared(src);
            }
            for b in pat_binders(pat) {
                env.bindings.insert(b.to_owned(), Provenance::Shared);
            }
        }
    }
}

pub(crate) fn collect_free_vars(expr: &Expr, out: &mut BTreeSet<String>) {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Local(n) | ExprKind::Var(n) => {
                out.insert(n.clone());
            }
            ExprKind::Lambda { params, body } => {
                let mut inner = BTreeSet::new();
                collect_free_vars(body, &mut inner);
                for p in params {
                    for b in pat_binders(&p.pat) {
                        inner.remove(b);
                    }
                }
                out.extend(inner);
            }
            ExprKind::Block(stmts, tail) => {
                let mut inner = BTreeSet::new();
                collect_free_vars(tail, &mut inner);
                for stmt in stmts.iter().rev() {
                    match stmt {
                        Stmt::Let { pat, value, .. } => {
                            for b in pat_binders(pat) {
                                inner.remove(b);
                            }
                            collect_free_vars(value, &mut inner);
                        }
                        Stmt::Var { name, value, .. } | Stmt::Fun { name, value, .. } => {
                            inner.remove(name);
                            collect_free_vars(value, &mut inner);
                        }
                        Stmt::Assign(name, value) => {
                            inner.insert(name.clone());
                            collect_free_vars(value, &mut inner);
                        }
                        Stmt::Expr(e) => collect_free_vars(e, &mut inner),
                    }
                }
                out.extend(inner);
            }
            ExprKind::Match(scrut, arms) => {
                stack.push(scrut);
                for arm in arms {
                    let mut inner = BTreeSet::new();
                    if let Some(g) = &arm.guard {
                        collect_free_vars(g, &mut inner);
                    }
                    collect_free_vars(&arm.body, &mut inner);
                    for b in pat_binders(&arm.pat) {
                        inner.remove(b);
                    }
                    out.extend(inner);
                }
            }
            _ => cur.each_child(&mut |c| stack.push(c)),
        }
    }
}
