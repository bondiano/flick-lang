//! Escape fixpoint propagation, mixed RC-child finalizer classification, and
//! bounded arena scope materialization (`#2564`).

use std::collections::{BTreeMap, BTreeSet};

use super::analyze::{ChildSource, FnAnalyzer};
use super::{ArenaReport, ArenaScope, ArenaScopeKind, ArenaSkipReason, FnArenaPlan};

impl FnAnalyzer<'_> {
    pub(super) fn finalize(mut self, report: &mut ArenaReport) -> FnArenaPlan {
        self.propagate_escapes();
        report.slice_promotions = report
            .slice_promotions
            .saturating_add(self.slice_promotions);

        let needs_fin = self.classify_finalizers();
        let admitted_scopes = self.apply_cost_thresholds();
        self.build_plan(&admitted_scopes, &needs_fin, report)
    }

    fn propagate_escapes(&mut self) {
        let max_rounds = self
            .locals
            .len()
            .saturating_add(self.candidates.len())
            .clamp(8, 32);
        for _ in 0..max_rounds {
            let mut changed = false;
            changed |= self.propagate_local_escapes();
            changed |= self.propagate_container_escapes();
            if !changed {
                break;
            }
        }
    }

    fn propagate_local_escapes(&mut self) -> bool {
        let mut changed = false;
        for lid in 0..self.locals.len() {
            let self_esc = self.locals[lid].self_escape;
            let field_esc = self.locals[lid].field_escape;
            if let Some(reason) = self_esc {
                if let Some(nid) = self.locals[lid].alloc_node {
                    let cidx = self.cand_index[&nid];
                    if self.candidates[cidx].escape_reason.is_none() {
                        self.candidates[cidx].escape_reason = Some(reason);
                        changed = true;
                    }
                }
                if let Some(list_parent) = self.locals[lid].tail_slice_of
                    && self.locals[list_parent].self_escape.is_none()
                {
                    self.locals[list_parent].self_escape = Some(ArenaSkipReason::EscapesSlice);
                    changed = true;
                }
                let alias_locals = self.locals[lid].alias_locals.clone();
                for (parent_lid, is_field) in alias_locals {
                    changed |= self.mark_local_edge(parent_lid, is_field, reason);
                }
                let alias_allocs = self.locals[lid].alias_allocs.clone();
                for (parent_nid, is_field) in alias_allocs {
                    let cidx = self.cand_index[&parent_nid];
                    if is_field {
                        if self.candidates[cidx].field_escape.is_none() {
                            self.candidates[cidx].field_escape = Some(reason);
                            changed = true;
                        }
                    } else if self.candidates[cidx].escape_reason.is_none() {
                        self.candidates[cidx].escape_reason = Some(reason);
                        changed = true;
                    }
                }
            }
            if let Some(reason) = field_esc {
                let alias_locals = self.locals[lid].alias_locals.clone();
                for (parent_lid, _) in alias_locals {
                    changed |= self.mark_local_edge(parent_lid, true, reason);
                }
                let alias_allocs = self.locals[lid].alias_allocs.clone();
                for (parent_nid, _) in alias_allocs {
                    let cidx = self.cand_index[&parent_nid];
                    if self.candidates[cidx].field_escape.is_none() {
                        self.candidates[cidx].field_escape = Some(reason);
                        changed = true;
                    }
                }
            }
        }
        changed
    }

    fn mark_local_edge(
        &mut self,
        parent_lid: usize,
        is_field: bool,
        reason: ArenaSkipReason,
    ) -> bool {
        if is_field {
            if self.locals[parent_lid].field_escape.is_none() {
                self.locals[parent_lid].field_escape = Some(reason);
                return true;
            }
        } else if self.locals[parent_lid].self_escape.is_none() {
            self.locals[parent_lid].self_escape = Some(reason);
            return true;
        }
        false
    }

    fn propagate_container_escapes(&mut self) -> bool {
        let mut changed = false;
        let mut container_field_esc: BTreeMap<usize, ArenaSkipReason> = BTreeMap::new();
        for l in &self.locals {
            if let Some(nid) = l.alloc_node
                && let Some(r) = l.field_escape.or(l.self_escape)
            {
                container_field_esc.entry(nid).or_insert(r);
            }
        }
        for c in &self.candidates {
            if let Some(r) = c.field_escape.or(c.escape_reason) {
                container_field_esc.entry(c.node_id).or_insert(r);
            }
        }

        for &(child_nid, parent_nid) in &self.container_children {
            let p = &self.candidates[self.cand_index[&parent_nid]];
            let parent_esc = p
                .escape_reason
                .or(p.field_escape)
                .or_else(|| container_field_esc.get(&parent_nid).copied());
            let parent_scope = p.scope_id;
            let cidx = self.cand_index[&child_nid];
            let child_scope = self.candidates[cidx].scope_id;
            let reason = if self.scope_outlives(child_scope, parent_scope) {
                parent_esc
            } else {
                Some(ArenaSkipReason::UnboundedGrowth)
            };
            if let Some(r) = reason
                && self.candidates[cidx].escape_reason.is_none()
            {
                self.candidates[cidx].escape_reason = Some(r);
                changed = true;
            }
        }

        for &(child_lid, parent_nid) in &self.local_stored_in {
            let p = &self.candidates[self.cand_index[&parent_nid]];
            let parent_esc = p
                .escape_reason
                .or(p.field_escape)
                .or_else(|| container_field_esc.get(&parent_nid).copied());
            let parent_scope = p.scope_id;
            let child_scope = self.locals[child_lid].scope_id;
            let reason = if self.scope_outlives(child_scope, parent_scope) {
                parent_esc
            } else {
                Some(ArenaSkipReason::UnboundedGrowth)
            };
            if let Some(r) = reason
                && self.locals[child_lid].self_escape.is_none()
            {
                self.locals[child_lid].self_escape = Some(r);
                changed = true;
            }
        }
        changed
    }

    fn local_is_pure_arena(
        &self,
        lid: usize,
        scope_id: usize,
        non_escaping: &BTreeSet<usize>,
    ) -> bool {
        let info = &self.locals[lid];
        if info.may_be_external {
            return false;
        }
        if let Some(cid) = info.alloc_node {
            return non_escaping.contains(&cid)
                && self.scope_outlives(self.candidates[self.cand_index[&cid]].scope_id, scope_id);
        }
        if info.alias_locals.is_empty() && info.alias_allocs.is_empty() {
            return false;
        }
        let allocs_ok = info.alias_allocs.iter().all(|&(cid, is_field)| {
            !is_field
                && non_escaping.contains(&cid)
                && self.scope_outlives(self.candidates[self.cand_index[&cid]].scope_id, scope_id)
        });
        let locals_ok = info.alias_locals.iter().all(|&(plid, is_field)| {
            !is_field && self.local_is_pure_arena(plid, scope_id, non_escaping)
        });
        allocs_ok && locals_ok
    }

    fn classify_finalizers(&mut self) -> BTreeMap<usize, bool> {
        let mut non_escaping: BTreeSet<usize> = self
            .candidates
            .iter()
            .filter(|c| c.escape_reason.is_none())
            .map(|c| c.node_id)
            .collect();

        let mut needs_fin: BTreeMap<usize, bool> = BTreeMap::new();
        for idx in 0..self.candidates.len() {
            if self.candidates[idx].escape_reason.is_some() {
                continue;
            }
            let scope_id = self.candidates[idx].scope_id;
            let has_external_rc = self.candidates[idx]
                .child_sources
                .iter()
                .any(|cs| match cs {
                    ChildSource::ScalarOrStatic => false,
                    ChildSource::AllocNode(cid) => {
                        !non_escaping.contains(cid)
                            || !self.scope_outlives(
                                self.candidates[self.cand_index[cid]].scope_id,
                                scope_id,
                            )
                    }
                    ChildSource::Local(lid) => {
                        !self.local_is_pure_arena(*lid, scope_id, &non_escaping)
                    }
                    ChildSource::ExternalRc => true,
                });
            if has_external_rc {
                if !self.config.allow_mixed_rc_children || self.candidates[idx].boxed_unknown {
                    self.candidates[idx].escape_reason =
                        Some(ArenaSkipReason::MixedChildNotFinalizable);
                    non_escaping.remove(&self.candidates[idx].node_id);
                } else {
                    needs_fin.insert(self.candidates[idx].node_id, true);
                }
            } else {
                needs_fin.insert(self.candidates[idx].node_id, false);
            }
        }
        needs_fin
    }

    fn apply_cost_thresholds(&mut self) -> BTreeSet<usize> {
        let mut by_scope: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (idx, c) in self.candidates.iter().enumerate() {
            if c.escape_reason.is_none() {
                by_scope.entry(c.scope_id).or_default().push(idx);
            }
        }

        let mut admitted_scopes: BTreeSet<usize> = BTreeSet::new();
        for (&sid, idxs) in &by_scope {
            let min_needed = match self.scopes[sid].0 {
                ArenaScopeKind::Function => self.config.min_function_allocs,
                ArenaScopeKind::LoopIteration { .. } => self.config.min_loop_allocs,
            };
            if idxs.len() >= min_needed {
                admitted_scopes.insert(sid);
            } else {
                for &idx in idxs {
                    self.candidates[idx].escape_reason = Some(ArenaSkipReason::BelowCostThreshold);
                }
            }
        }
        admitted_scopes
    }

    fn build_plan(
        &self,
        admitted_scopes: &BTreeSet<usize>,
        needs_fin: &BTreeMap<usize, bool>,
        report: &mut ArenaReport,
    ) -> FnArenaPlan {
        let mut fn_plan = FnArenaPlan::default();
        let mut scope_remap: BTreeMap<usize, usize> = BTreeMap::new();
        for &sid in admitted_scopes {
            let new_id = fn_plan.scopes.len();
            scope_remap.insert(sid, new_id);
            let kind = self.scopes[sid].0;
            match kind {
                ArenaScopeKind::Function => fn_plan.function_scope = Some(new_id),
                ArenaScopeKind::LoopIteration { loop_node_id } => {
                    fn_plan.loop_scopes.insert(loop_node_id, new_id);
                }
            }
            fn_plan.scopes.push(ArenaScope {
                id: new_id,
                kind,
                initial_slab_bytes: self.config.initial_slab_bytes,
                max_retained_bytes: self.config.max_retained_bytes,
                alloc_nodes: BTreeSet::new(),
                arena_locals: BTreeSet::new(),
                finalizable_nodes: BTreeSet::new(),
            });
        }

        // Only mark a binding name in `arena_locals` if it is never shadowed
        // by a non-arena binding in the same function.
        let mut non_arena_names: BTreeSet<String> = BTreeSet::new();
        for l in &self.locals {
            let is_admitted_direct = l.alloc_node.is_some_and(|nid| {
                self.candidates[self.cand_index[&nid]]
                    .escape_reason
                    .is_none()
            });
            if !is_admitted_direct {
                non_arena_names.insert(l.name.clone());
            }
        }

        for c in &self.candidates {
            if let Some(reason) = c.escape_reason {
                report.record_skip(
                    self.sym,
                    c.node_id,
                    c.binding.clone(),
                    c.kind,
                    c.span,
                    reason,
                );
                continue;
            }
            let new_sid = scope_remap[&c.scope_id];
            let fin = needs_fin.get(&c.node_id).copied().unwrap_or(false);
            let uses = c.bound_local.map_or(1, |lid| self.locals[lid].uses.max(1));
            let omitted_rc = 1 + uses.saturating_sub(1) * 2;
            fn_plan.scopes[new_sid].alloc_nodes.insert(c.node_id);
            if fin {
                fn_plan.scopes[new_sid].finalizable_nodes.insert(c.node_id);
            }
            if let Some(ref bname) = c.binding
                && !non_arena_names.contains(bname)
            {
                fn_plan.scopes[new_sid].arena_locals.insert(bname.clone());
            }
            fn_plan.site_to_scope.insert(c.node_id, (new_sid, fin));
            report.record_admit(
                self.sym,
                c.node_id,
                c.binding.clone(),
                c.kind,
                c.span,
                new_sid,
                fin,
                omitted_rc,
            );
        }

        fn_plan
    }
}
