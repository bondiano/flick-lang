//! Block, record-update, match, and storage-operation provenance evaluation.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{
    Expr, OWNERSHIP_EVIDENCE_VERSION, OwnershipEvidence, OwnershipFact, OwnershipSite, Pat, Stmt,
    StorageOp, StorageOwner,
};

use super::calls::{bind_pattern, collect_free_vars};
use super::{Analyzer, Env, ExclusiveUpdatePlan, Provenance, local_name};
use crate::ownership::{expr_key, pat_binders, root_path};

impl Analyzer<'_> {
    pub(super) fn eval_record(
        &mut self,
        fields: &[(String, Expr)],
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        let parts: Vec<_> = fields.iter().map(|(_, value)| (value, true)).collect();
        let parts = self.eval_operands(&parts, env, live_after, in_sync_borrow);
        let labels = fields.iter().map(|(label, _)| label.clone());
        Provenance::FreshExclusive {
            alloc_id: self.fresh_alloc(),
            fields: labels.zip(parts).collect(),
        }
    }

    pub(super) fn eval_seq(
        &mut self,
        items: &[Expr],
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        let items: Vec<_> = items.iter().map(|item| (item, true)).collect();
        self.eval_operands(&items, env, live_after, in_sync_borrow);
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
        let base_name = local_name(base);
        let was_exclusive = base_name.is_some_and(|name| env.is_exclusive(name));
        let mut values: Vec<_> = updates.iter().map(|(_, value)| (value, true)).collect();
        // the base is read for the other fields once the new values are there
        let mut values_live = live_after.clone();
        if let Some(name) = base_name {
            values_live.insert(name.to_owned());
        } else {
            values.insert(0, (base, true));
        }
        let mut values = self.eval_operands(&values, env, &values_live, in_sync_borrow);
        if base_name.is_none() {
            values.remove(0);
        }
        let labels = updates.iter().map(|(label, _)| label.clone());
        let updated_sub: BTreeMap<_, _> = labels.zip(values).collect();

        if let Some(name) = base_name {
            let alias_live = live_after.contains(name)
                || env.alias_of.iter().any(|(a, r)| {
                    (r == name && live_after.contains(a)) || (a == name && live_after.contains(r))
                });
            if was_exclusive && (alias_live || !env.is_exclusive(name)) {
                self.plan.stats.declined_live_after_update =
                    self.plan.stats.declined_live_after_update.saturating_add(1);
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
                    let prov = self.eval_matched(value, env, after, in_sync_borrow);
                    bind_pattern(pat, value, prov, env, after);
                }
                Stmt::Var { name, value, .. } => {
                    let prov = self.eval_expr(value, env, after, in_sync_borrow);
                    env.invalidated.remove(name);
                    env.bindings.insert(name.clone(), prov);
                    if let Some(src) = local_name(value)
                        && !after.contains(src)
                    {
                        env.alias_of.insert(name.clone(), src.to_owned());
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

    /// Evaluates what a pattern takes apart: [`bind_pattern`] shares a bare
    /// local if a name now stands for all of it.
    fn eval_matched(
        &mut self,
        value: &Expr,
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        if local_name(value).is_some() {
            self.eval_read(value, env, live_after, in_sync_borrow)
        } else {
            self.eval_expr(value, env, live_after, in_sync_borrow)
        }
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
        let scrut_prov = self.eval_matched(scrut, env, &arm_live, in_sync_borrow);
        let scrut_name = local_name(scrut);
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
                // one that fails leaves the subject and its locals to the arms after it
                let mut guard_live = arm_live.clone();
                collect_free_vars(scrut, &mut guard_live);
                self.eval_read(g, &mut aenv, &guard_live, in_sync_borrow);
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
                let parts: Vec<_> = storage.operands.iter().map(|op| (op, true)).collect();
                self.eval_operands(&parts, env, live_after, in_sync_borrow);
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
                let (lent, body) = (&storage.operands[0], &storage.operands[1]);
                self.eval_read(lent, env, live_after, in_sync_borrow);
                // the loan reads it for as long as the callback runs
                let mut lent_live = live_after.clone();
                collect_free_vars(lent, &mut lent_live);
                self.eval_expr(body, env, &lent_live, true)
            }
            StorageOp::Region { .. }
            | StorageOp::RegionParam { .. }
            | StorageOp::AtOnce
            | StorageOp::Transfer => {
                let parts: Vec<_> = storage.operands.iter().map(|op| (op, true)).collect();
                let mut values = self.eval_operands(&parts, env, live_after, in_sync_borrow);
                values.pop().unwrap_or(Provenance::Unknown)
            }
            _ => {
                // the first operand is the storage, which may keep the others
                let parts: Vec<_> = (storage.operands.iter().enumerate())
                    .map(|(i, op)| (op, i > 0))
                    .collect();
                self.eval_operands(&parts, env, live_after, in_sync_borrow);
                Provenance::Unknown
            }
        }
    }
}
