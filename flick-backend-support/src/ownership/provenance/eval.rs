//! Block, record-update, match, and storage-operation provenance evaluation.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{
    Expr, ExprKind, OWNERSHIP_EVIDENCE_VERSION, OwnershipEvidence, OwnershipFact, OwnershipSite,
    Pat, Stmt, StorageOp, StorageOwner,
};

use super::calls::{bind_pattern, collect_free_vars};
use super::{Analyzer, Env, ExclusiveUpdatePlan, Provenance};
use crate::ownership::{expr_key, pat_binders, root_path};

impl Analyzer<'_> {
    pub(super) fn eval_record(
        &mut self,
        fields: &[(String, Expr)],
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        let mut sub = BTreeMap::new();
        for (i, (label, val)) in fields.iter().enumerate() {
            let mut rest_live = live_after.clone();
            for (_, later) in &fields[i + 1..] {
                collect_free_vars(later, &mut rest_live);
            }
            let prov = self.eval_expr(val, env, &rest_live, in_sync_borrow);
            if let ExprKind::Local(n) | ExprKind::Var(n) = &val.kind
                && rest_live.contains(n)
            {
                env.mark_shared(n);
            }
            sub.insert(label.clone(), prov);
        }
        Provenance::FreshExclusive {
            alloc_id: self.fresh_alloc(),
            fields: sub,
        }
    }

    pub(super) fn eval_seq(
        &mut self,
        items: &[Expr],
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        for (i, item) in items.iter().enumerate() {
            let mut rest_live = live_after.clone();
            for later in &items[i + 1..] {
                collect_free_vars(later, &mut rest_live);
            }
            self.eval_expr(item, env, &rest_live, in_sync_borrow);
            if let ExprKind::Local(n) | ExprKind::Var(n) = &item.kind
                && rest_live.contains(n)
            {
                env.mark_shared(n);
            }
        }
        Provenance::FreshExclusive {
            alloc_id: self.fresh_alloc(),
            fields: BTreeMap::new(),
        }
    }

    pub(super) fn eval_update(
        &mut self,
        expr: &Expr,
        base: &Expr,
        updates: &[(String, Expr)],
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        let base_name = match &base.kind {
            ExprKind::Local(n) | ExprKind::Var(n) => Some(n.as_str()),
            _ => None,
        };
        let mut self_captured = false;
        let mut updated_sub = BTreeMap::new();
        for (i, (label, val)) in updates.iter().enumerate() {
            let mut next_live = live_after.clone();
            for (_, later) in &updates[i + 1..] {
                collect_free_vars(later, &mut next_live);
            }
            if let Some(bn) = base_name
                && matches!(&val.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == bn)
            {
                self_captured = true;
            }
            let p = self.eval_expr(val, env, &next_live, in_sync_borrow);
            updated_sub.insert(label.clone(), p);
        }

        if let Some(name) = base_name {
            let alias_live = live_after.contains(name)
                || env.alias_of.iter().any(|(a, r)| {
                    (r == name && live_after.contains(a)) || (a == name && live_after.contains(r))
                });
            if self_captured || alias_live {
                if env.is_exclusive(name) {
                    self.plan.stats.declined_live_after_update =
                        self.plan.stats.declined_live_after_update.saturating_add(1);
                }
                env.mark_shared(name);
            } else if env.is_exclusive(name) {
                let fields: Vec<String> = updates.iter().map(|(f, _)| f.clone()).collect();
                let fact = OwnershipFact::ExclusiveAllocation { path: root_path() };
                self.plan.exclusive_updates.insert(
                    expr_key(expr),
                    ExclusiveUpdatePlan {
                        binding: name.to_owned(),
                        fields: fields.clone(),
                        path: root_path(),
                        fact: fact.clone(),
                    },
                );
                self.plan.stats.exclusive_updates =
                    self.plan.stats.exclusive_updates.saturating_add(1);
                self.plan.push_evidence(OwnershipEvidence {
                    version: OWNERSHIP_EVIDENCE_VERSION,
                    item: self.item_name.to_owned(),
                    fact,
                    site: OwnershipSite::RecordUpdate {
                        binding: name.to_owned(),
                        fields,
                    },
                    required_capability: None,
                });
                return Provenance::FreshExclusive {
                    alloc_id: self.fresh_alloc(),
                    fields: updated_sub,
                };
            } else {
                self.plan.stats.declined_shared = self.plan.stats.declined_shared.saturating_add(1);
            }
        }
        Provenance::FreshExclusive {
            alloc_id: self.fresh_alloc(),
            fields: updated_sub,
        }
    }

    pub(super) fn eval_block(
        &mut self,
        stmts: &[Stmt],
        tail: &Expr,
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        let mut live_at: Vec<BTreeSet<String>> = vec![BTreeSet::new(); stmts.len() + 1];
        let mut cur = live_after.clone();
        collect_free_vars(tail, &mut cur);
        live_at[stmts.len()].clone_from(&cur);
        for i in (0..stmts.len()).rev() {
            match &stmts[i] {
                Stmt::Let { pat, value, .. } => {
                    for b in pat_binders(pat) {
                        cur.remove(b);
                    }
                    collect_free_vars(value, &mut cur);
                }
                Stmt::Var { name, value, .. } | Stmt::Fun { name, value, .. } => {
                    cur.remove(name);
                    collect_free_vars(value, &mut cur);
                }
                Stmt::Assign(_, value) | Stmt::Expr(value) => {
                    collect_free_vars(value, &mut cur);
                }
            }
            live_at[i].clone_from(&cur);
        }

        for (i, stmt) in stmts.iter().enumerate() {
            let after = &live_at[i + 1];
            match stmt {
                Stmt::Let { pat, value, .. } => {
                    let prov = self.eval_expr(value, env, after, in_sync_borrow);
                    bind_pattern(pat, value, prov, env, after);
                }
                Stmt::Var { name, value, .. } => {
                    let prov = self.eval_expr(value, env, after, in_sync_borrow);
                    env.invalidated.remove(name);
                    env.bindings.insert(name.clone(), prov);
                    if let ExprKind::Local(src) | ExprKind::Var(src) = &value.kind {
                        if after.contains(src) {
                            env.mark_shared(src);
                            env.mark_shared(name);
                        } else {
                            env.alias_of.insert(name.clone(), src.clone());
                        }
                    }
                }
                Stmt::Assign(name, value) => {
                    let prov = self.eval_expr(value, env, after, in_sync_borrow);
                    if !env.invalidated.contains(name) {
                        env.bindings.insert(name.clone(), prov);
                    }
                }
                Stmt::Fun { name, value, .. } => {
                    let mut captured = BTreeSet::new();
                    collect_free_vars(value, &mut captured);
                    captured.remove(name);
                    for cap in captured {
                        if env.bindings.contains_key(&cap) {
                            if env.is_exclusive(&cap) {
                                self.plan.stats.declined_captured =
                                    self.plan.stats.declined_captured.saturating_add(1);
                            }
                            env.mark_shared(&cap);
                        }
                    }
                    let mut fn_env = env.clone();
                    self.eval_expr(value, &mut fn_env, &BTreeSet::new(), false);
                    env.bindings.insert(name.clone(), Provenance::Unknown);
                }
                Stmt::Expr(e) => {
                    self.eval_expr(e, env, after, in_sync_borrow);
                }
            }
        }
        self.eval_expr(tail, env, live_after, in_sync_borrow)
    }

    pub(super) fn eval_match(
        &mut self,
        scrut: &Expr,
        arms: &[flick_ir::Arm],
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        let mut arm_live = live_after.clone();
        for arm in arms {
            if let Some(g) = &arm.guard {
                collect_free_vars(g, &mut arm_live);
            }
            collect_free_vars(&arm.body, &mut arm_live);
        }
        let scrut_prov = self.eval_expr(scrut, env, &arm_live, in_sync_borrow);
        let scrut_name = match &scrut.kind {
            ExprKind::Local(n) | ExprKind::Var(n) => Some(n.as_str()),
            _ => None,
        };
        let mut joined_env: Option<Env> = None;
        let mut joined_prov: Option<Provenance> = None;
        for arm in arms {
            let mut aenv = env.clone();
            if let Some(sn) = scrut_name
                && let Pat::List(_, Some(rest)) = &arm.pat
                && !matches!(rest.as_ref(), Pat::Wild)
            {
                if aenv.is_exclusive(sn) {
                    self.plan.stats.declined_sliced =
                        self.plan.stats.declined_sliced.saturating_add(1);
                }
                aenv.mark_shared(sn);
            }
            let mut body_live = live_after.clone();
            collect_free_vars(&arm.body, &mut body_live);
            bind_pattern(&arm.pat, scrut, scrut_prov.clone(), &mut aenv, &body_live);
            if let Some(g) = &arm.guard {
                self.eval_expr(g, &mut aenv, &body_live, in_sync_borrow);
            }
            let p = self.eval_expr(&arm.body, &mut aenv, live_after, in_sync_borrow);
            joined_env = Some(match joined_env {
                Some(prev) => prev.join(&aenv),
                None => aenv,
            });
            joined_prov = Some(match joined_prov {
                Some(prev) => Provenance::join(&prev, &p),
                None => p,
            });
        }
        if let Some(j) = joined_env {
            *env = j;
        }
        joined_prov.unwrap_or(Provenance::Unknown)
    }

    pub(super) fn eval_storage(
        &mut self,
        storage: &flick_ir::StorageExpr,
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        match &storage.op {
            StorageOp::Alloc { owner, .. } => {
                for op in &storage.operands {
                    self.eval_expr(op, env, live_after, in_sync_borrow);
                }
                if *owner == StorageOwner::Shared {
                    Provenance::Shared
                } else {
                    Provenance::FreshExclusive {
                        alloc_id: self.fresh_alloc(),
                        fields: BTreeMap::new(),
                    }
                }
            }
            StorageOp::Borrow { .. } if storage.operands.len() == 2 => {
                self.eval_expr(&storage.operands[0], env, live_after, in_sync_borrow);
                self.eval_expr(&storage.operands[1], env, live_after, true)
            }
            StorageOp::Transfer if storage.operands.len() == 1 => {
                self.eval_expr(&storage.operands[0], env, live_after, in_sync_borrow)
            }
            _ => {
                for op in &storage.operands {
                    self.eval_expr(op, env, live_after, in_sync_borrow);
                }
                Provenance::Unknown
            }
        }
    }
}
