//! Entailment cache lookup, trace guarding, and post-solve insertion on
//! [`Checker`].

use std::rc::Rc;

use super::super::{ClosedGivens, Outcome};
use super::remap::remap_skolems;
use super::template::{ContextSummary, ScopedKey, ScopedProbe, TemplateDict};
use super::walk::{
    collect_cacheable_skolems, dict_nodes_within_limit, has_error_site_or_lambda,
    is_cacheable_type, is_strictly_ground,
};
use super::{GroundEntry, MAX_GOAL_NODES, ScopedEntry};
use crate::types::Checker;
use crate::types::classes::capability::capability_class;
use crate::types::classes::{Dict, RECORD_CLASSES, assumes, which};
use crate::types::lang::{self, Lang};
use crate::types::ty::Type;

enum TraceScope {
    Root,
    Nested(usize),
}

struct GroundTraceGuard {
    is_ownership: bool,
    scope: TraceScope,
    prev_tainted: bool,
    ctx_summary: Rc<ContextSummary>,
}

struct EntailCacheState {
    start_env_gen: u64,
    ground_trace: Option<GroundTraceGuard>,
    scoped_probe: Option<ScopedProbe>,
}

/// Compact heap-allocated cache guard kept across a recursive `entail_one`
/// call so debug stack frames remain small under deep recursion.
pub(in crate::types::classes::solve) struct EntailCacheGuard(Box<EntailCacheState>);

pub(in crate::types::classes::solve) enum EntailCacheBegin {
    Hit(Outcome),
    Miss(Option<EntailCacheGuard>),
}

impl Checker<'_> {
    /// Checks the ground and scoped solver caches before running entailment,
    /// returning either an immediate hit or compact boxed state for post-solve
    /// insertion and ground-trace cleanup.
    #[inline(never)]
    pub(in crate::types::classes::solve) fn begin_entail_cache(
        &mut self,
        c: &Type,
        class: (&str, &str),
        givens: &ClosedGivens,
        chain_len: usize,
        start_depth: u32,
    ) -> EntailCacheBegin {
        #[cfg(test)]
        if self.classes.cache.is_disabled() {
            return EntailCacheBegin::Miss(None);
        }
        let (module, name) = class;
        let is_all_fields = lang::is(Lang::AllFields, module, name);
        let is_default_class = lang::is(Lang::DefaultClass, module, name);
        let start_env_gen = self.env.generation;
        self.classes.cache.sync_entail_generation(start_env_gen);
        let is_ownership = Self::is_ownership_class(module, name).is_some()
            || capability_class(module, name).is_some();
        let is_detached =
            lang::is(Lang::Detached, module, name) || lang::is(Lang::NoControl, module, name);
        let is_record_prim = which(&RECORD_CLASSES, module, name).is_some();
        let is_ground = !is_all_fields && !is_default_class && is_strictly_ground(c);
        let ground_eligible = is_ground
            && self.classes.excluding.is_none()
            && self.store.equalities.is_empty()
            && self.store.row_equalities.is_empty()
            && self.cx.regions.storage_blocks.is_empty();
        let ctx_summary = ground_eligible.then(|| givens.context_summary()).flatten();

        if let Some(ctx) = ctx_summary.as_ref()
            && let Some(dict) = self.try_ground_hit(c, ctx, chain_len, start_depth)
        {
            return EntailCacheBegin::Hit(Outcome::Solved(dict));
        }

        let scoped_probe = if !is_ownership && !is_detached && !is_record_prim {
            self.prepare_scoped_probe(c, givens)
        } else {
            None
        };
        if let Some(probe) = scoped_probe.as_ref() {
            if let Some(dict) = self.try_scoped_hit(probe, chain_len, start_depth) {
                return EntailCacheBegin::Hit(Outcome::Solved(dict));
            }
            #[cfg(any(test, not(target_arch = "wasm32")))]
            self.record_scoped_miss();
        } else {
            #[cfg(any(test, not(target_arch = "wasm32")))]
            self.record_ground_miss_or_bypass(
                is_ground,
                ground_eligible,
                ctx_summary.as_deref(),
                givens,
            );
        }

        let ground_trace =
            ctx_summary.map(|ctx| self.start_ground_trace(module, name, is_ownership, ctx));
        if ground_trace.is_none() && scoped_probe.is_none() {
            return EntailCacheBegin::Miss(None);
        }
        EntailCacheBegin::Miss(Some(EntailCacheGuard(Box::new(EntailCacheState {
            start_env_gen,
            ground_trace,
            scoped_probe,
        }))))
    }

    fn try_ground_hit(
        &mut self,
        c: &Type,
        ctx: &ContextSummary,
        chain_len: usize,
        start_depth: u32,
    ) -> Option<Dict> {
        let entry = self.classes.cache.get_ground(c)?;
        if chain_len.saturating_add(entry.sub_depth as usize) > self.options.limits.depth as usize {
            return None;
        }
        if !entry.is_ownership && ctx.touches_any_class(&entry.classes_used) {
            return None;
        }
        let dict = entry.dict.clone();
        let sub_depth = entry.sub_depth;
        let used = self
            .classes
            .ground_class_trace
            .is_some()
            .then(|| entry.classes_used.clone());
        self.classes.derivation_max_depth = self
            .classes
            .derivation_max_depth
            .max(start_depth.saturating_add(sub_depth));
        if let (Some(trace), Some(used)) = (self.classes.ground_class_trace.as_mut(), used) {
            for class_key in used {
                if !trace.contains(&class_key) {
                    trace.push(class_key);
                }
            }
        }
        #[cfg(test)]
        self.classes.cache.record_ground_hit();
        #[cfg(not(target_arch = "wasm32"))]
        if self.classes.stats.enabled {
            self.classes.stats.cache_hits = self.classes.stats.cache_hits.saturating_add(1);
        }
        Some(dict)
    }

    fn try_scoped_hit(
        &mut self,
        probe: &ScopedProbe,
        chain_len: usize,
        start_depth: u32,
    ) -> Option<Dict> {
        let entry = self.classes.cache.get_scoped(&probe.key)?;
        if chain_len.saturating_add(entry.sub_depth as usize) > self.options.limits.depth as usize {
            return None;
        }
        let dict = entry.template.instantiate(probe.leaves());
        let sub_depth = entry.sub_depth;
        self.classes.derivation_max_depth = self
            .classes
            .derivation_max_depth
            .max(start_depth.saturating_add(sub_depth));
        if self.classes.ground_class_trace.is_some() {
            self.classes.ground_trace_tainted = true;
        }
        #[cfg(any(test, not(target_arch = "wasm32")))]
        self.classes.cache.record_scoped_hit();
        #[cfg(not(target_arch = "wasm32"))]
        if self.classes.stats.enabled {
            self.classes.stats.cache_hits = self.classes.stats.cache_hits.saturating_add(1);
        }
        Some(dict)
    }

    #[cfg(any(test, not(target_arch = "wasm32")))]
    fn record_scoped_miss(&mut self) {
        self.classes.cache.record_scoped_miss();
        #[cfg(not(target_arch = "wasm32"))]
        if self.classes.stats.enabled {
            self.classes.stats.cache_misses = self.classes.stats.cache_misses.saturating_add(1);
        }
    }

    #[cfg(any(test, not(target_arch = "wasm32")))]
    fn record_ground_miss_or_bypass(
        &mut self,
        is_ground: bool,
        ground_eligible: bool,
        ctx_summary: Option<&ContextSummary>,
        givens: &ClosedGivens,
    ) {
        let has_quant = !givens.quant.is_empty();
        if ground_eligible {
            if has_quant && ctx_summary.is_none() {
                #[cfg(not(target_arch = "wasm32"))]
                if self.classes.stats.enabled {
                    self.classes.stats.cache_bypassed_quant =
                        self.classes.stats.cache_bypassed_quant.saturating_add(1);
                }
            } else {
                #[cfg(test)]
                self.classes.cache.record_ground_miss();
                #[cfg(not(target_arch = "wasm32"))]
                if self.classes.stats.enabled {
                    self.classes.stats.cache_misses =
                        self.classes.stats.cache_misses.saturating_add(1);
                }
            }
        } else if is_ground && self.classes.excluding.is_none() && has_quant {
            #[cfg(not(target_arch = "wasm32"))]
            if self.classes.stats.enabled {
                self.classes.stats.cache_bypassed_quant =
                    self.classes.stats.cache_bypassed_quant.saturating_add(1);
            }
        }
    }

    fn start_ground_trace(
        &mut self,
        module: &str,
        name: &str,
        is_ownership: bool,
        ctx_summary: Rc<ContextSummary>,
    ) -> GroundTraceGuard {
        let prev_tainted = self.classes.ground_trace_tainted;
        self.classes.ground_trace_tainted = false;
        let scope = if let Some(trace) = self.classes.ground_class_trace.as_mut() {
            let start = trace.len();
            let class_key = (module.to_owned(), name.to_owned());
            if !trace.contains(&class_key) {
                trace.push(class_key);
            }
            TraceScope::Nested(start)
        } else {
            self.classes.ground_class_trace = Some(vec![(module.to_owned(), name.to_owned())]);
            TraceScope::Root
        };
        GroundTraceGuard {
            is_ownership,
            scope,
            prev_tainted,
            ctx_summary,
        }
    }

    /// Restores ground-trace state and inserts eligible `Outcome::Solved`
    /// derivations into [`GroundCache`] or [`ScopedCache`].
    #[inline(never)]
    pub(in crate::types::classes::solve) fn finish_entail_cache(
        &mut self,
        c: &Type,
        class: (&str, &str),
        guard: EntailCacheGuard,
        start_depth: u32,
        outcome: &Outcome,
    ) {
        let EntailCacheState {
            start_env_gen,
            ground_trace,
            scoped_probe,
        } = *guard.0;
        let (module, name) = class;
        let ground_result = ground_trace.map(|guard| {
            let local_tainted = self.classes.ground_trace_tainted;
            self.classes.ground_trace_tainted = guard.prev_tainted || local_tainted;
            let used = match guard.scope {
                TraceScope::Root => self.classes.ground_class_trace.take().unwrap_or_default(),
                TraceScope::Nested(start) => {
                    self.classes
                        .ground_class_trace
                        .as_ref()
                        .map_or_else(Vec::new, |trace| {
                            let mut slice = trace[start..].to_vec();
                            let class_key = (module.to_owned(), name.to_owned());
                            if !slice.contains(&class_key) {
                                slice.push(class_key);
                            }
                            slice
                        })
                }
            };
            (guard.is_ownership, guard.ctx_summary, used, local_tainted)
        });

        if let Outcome::Solved(dict) = outcome
            && self.env.generation == start_env_gen
        {
            let sub_depth = self
                .classes
                .derivation_max_depth
                .saturating_sub(start_depth);
            let mut inserted_ground = false;
            if let Some((is_ownership, ctx, classes_used, local_tainted)) = ground_result
                && !local_tainted
                && !assumes(dict)
                && !has_error_site_or_lambda(dict)
                && dict_nodes_within_limit(dict)
                && (is_ownership || !ctx.touches_any_class(&classes_used))
            {
                if !self.classes.cache.contains_ground(c)
                    && self.classes.cache.insert_ground(
                        c.clone(),
                        GroundEntry {
                            dict: dict.clone(),
                            sub_depth,
                            is_ownership,
                            classes_used,
                        },
                    )
                {
                    #[cfg(not(target_arch = "wasm32"))]
                    if self.classes.stats.enabled {
                        self.classes.stats.cache_inserts =
                            self.classes.stats.cache_inserts.saturating_add(1);
                    }
                }
                inserted_ground = true;
            }
            if !inserted_ground
                && let Some(probe) = scoped_probe
                && let Some(template) =
                    TemplateDict::abstract_result(dict, probe.leaves(), probe.q_given_names())
                && self.classes.cache.insert_scoped(
                    probe.key,
                    ScopedEntry {
                        template,
                        sub_depth,
                    },
                )
            {
                #[cfg(not(target_arch = "wasm32"))]
                if self.classes.stats.enabled {
                    self.classes.stats.cache_inserts =
                        self.classes.stats.cache_inserts.saturating_add(1);
                }
            }
        }
    }

    /// Builds a [`ScopedProbe`] for `c` under `givens` if all soundness and
    /// boundedness preconditions hold.
    fn prepare_scoped_probe(&self, c: &Type, givens: &ClosedGivens) -> Option<ScopedProbe> {
        if !self.store.row_equalities.is_empty() || !self.cx.regions.storage_blocks.is_empty() {
            return None;
        }
        let summary = givens.context_summary()?;
        let mut goal_budget = MAX_GOAL_NODES;
        if self.store.equalities.is_empty() {
            let mut goal_skolems = summary.skolems.clone();
            let goal = remap_skolems(c, &mut goal_skolems, &mut goal_budget)?;
            let skolem_excess_levels = self.skolem_excess_levels(&goal_skolems);
            return Some(ScopedProbe {
                key: ScopedKey {
                    context_hash: summary.alpha_hash,
                    goal,
                    excluding: self.classes.excluding.clone(),
                    equalities: Vec::new(),
                    store_level: 0,
                    skolem_excess_levels,
                    context: Rc::clone(&summary.alpha),
                },
                summary,
            });
        }
        let mut goal_skolems = summary.skolems.clone();
        if !collect_cacheable_skolems(c, &mut goal_skolems, &mut goal_budget) {
            return None;
        }
        let mut eq_budget = MAX_GOAL_NODES;
        let mut equalities = Vec::with_capacity(self.store.equalities.len());
        for eq in &self.store.equalities {
            if !is_cacheable_type(&eq.ty, &mut eq_budget) {
                return None;
            }
            equalities.push((eq.skolem, eq.ty.clone(), eq.level));
        }
        let skolem_excess_levels = self.skolem_excess_levels(&goal_skolems);
        let (context_hash, context) = summary.exact_context(givens);
        Some(ScopedProbe {
            key: ScopedKey {
                context_hash,
                goal: c.clone(),
                excluding: self.classes.excluding.clone(),
                equalities,
                store_level: self.store.level,
                skolem_excess_levels,
                context,
            },
            summary,
        })
    }

    fn skolem_excess_levels(&self, skolems: &[u32]) -> Vec<u32> {
        let level = self.store.level;
        skolems
            .iter()
            .map(|&id| self.store.skolem_level(id).saturating_sub(level))
            .collect()
    }
}
