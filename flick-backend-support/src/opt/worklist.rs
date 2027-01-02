//! Deterministic dirty-body worklist and per-body pass eligibility flags (#2554).
//!
//! Tracks exact changed items across simplification rounds, propagates dirty
//! status along in-module reverse references (including mutually recursive
//! groups and instance consumers), and caches cheap structural eligibility
//! flags so costly AST rewrites skip ineligible bodies in O(1).

use std::collections::HashMap;

use flick_ir::{Dict, Expr, ExprKind, Item, ItemKind, Lang, Module};

use crate::Known;

/// Cheap structural eligibility flags for one item body.
///
/// Always recomputed whenever a rewrite mutates the body; `BodyEligibility::ALL`
/// provides a safe conservative fallback if eligibility is ever unknown.
#[allow(
    clippy::struct_excessive_bools,
    reason = "compact orthogonal structural eligibility flags per body"
)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct BodyEligibility {
    pub(super) has_method_or_dicts: bool,
    pub(super) has_app: bool,
    pub(super) has_match: bool,
    pub(super) has_generate: bool,
    pub(super) has_lazy: bool,
    pub(super) has_shape: bool,
    pub(super) has_collection: bool,
}

impl BodyEligibility {
    #[allow(
        dead_code,
        reason = "conservative fallback when eligibility is unknown"
    )]
    pub(super) const ALL: Self = Self {
        has_method_or_dicts: true,
        has_app: true,
        has_match: true,
        has_generate: true,
        has_lazy: true,
        has_shape: true,
        has_collection: true,
    };

    /// Computes exact eligibility flags for `expr` in one iterative preorder walk.
    pub(super) fn scan(expr: &Expr, lang: &Known<'_>) -> Self {
        let mut flags = Self {
            has_method_or_dicts: false,
            has_app: false,
            has_match: false,
            has_generate: false,
            has_lazy: false,
            has_shape: false,
            has_collection: false,
        };
        let mut stack = vec![expr];
        while let Some(cur) = stack.pop() {
            match &cur.kind {
                ExprKind::Method { .. } | ExprKind::Dicts(..) => {
                    flags.has_method_or_dicts = true;
                }
                ExprKind::App { .. } => {
                    flags.has_app = true;
                    flags.has_shape = true;
                }
                ExprKind::Match(..) => {
                    flags.has_match = true;
                }
                ExprKind::Generate { .. } => {
                    flags.has_generate = true;
                    flags.has_collection = true;
                }
                ExprKind::Block(..) | ExprKind::Field(..) => {
                    flags.has_shape = true;
                }
                ExprKind::Global { module, name, .. } => {
                    if lang.is(Lang::LazyMake, module, name)
                        || lang.is(Lang::LazyDone, module, name)
                    {
                        flags.has_lazy = true;
                    }
                    if is_collection_global(module, name, lang) {
                        flags.has_collection = true;
                    }
                }
                _ => {}
            }
            cur.each_child(&mut |child| stack.push(child));
        }
        flags
    }
}

fn is_collection_global(module: &str, name: &str, lang: &Known<'_>) -> bool {
    matches!(
        module,
        "List"
            | "List.Core"
            | "List.Search"
            | "List.Transform"
            | "Seq"
            | "Flick.Seq"
            | "Bytes"
            | "Chunk"
            | "Chunk.Core"
            | "Buffer"
            | "OwnedArray"
            | "OwnedArray.Core"
    ) || [
        Lang::SeqFrom,
        Lang::SeqRange,
        Lang::SeqRangeTo,
        Lang::SeqMap,
        Lang::SeqFilter,
        Lang::SeqFlatMap,
        Lang::SeqTake,
        Lang::SeqToList,
        Lang::SeqCollect,
        Lang::ListMap,
        Lang::ListFilter,
        Lang::ListRange,
        Lang::ListFilterMap,
        Lang::ListTake,
        Lang::ListReverse,
        Lang::ListSort,
        Lang::ListFoldLeft,
        Lang::ListLength,
        Lang::ListSum,
        Lang::ListAll,
        Lang::ListAny,
        Lang::ListCountBy,
        Lang::ListGet,
        Lang::ListGetProven,
        Lang::ListZip,
        Lang::ListZipWith,
        Lang::BytesLength,
        Lang::BytesGetProven,
        Lang::ChunkSize,
        Lang::ChunkGetProven,
        Lang::BufferLength,
        Lang::BufferGetProven,
    ]
    .into_iter()
    .any(|role| lang.is(role, module, name))
}

/// Deterministic work counters observed by the optimizer worklist (#2554).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct WorklistStats {
    /// Item bodies visited in the main inlining/simplification pass.
    pub round_items_visited: usize,
    /// Item bodies skipped because neither they nor any transitive callee changed.
    pub round_items_skipped: usize,
    /// Item bodies re-simplified after concrete evaluation.
    pub eval_items_resimplified: usize,
    /// Modules that the last round still changed.
    pub modules_unsettled: usize,
    /// Bodies with calls left to inline when a round took its last step.
    pub bodies_out_of_steps: usize,
}

/// Expands `seed` (indices of items modified since the previous round) to the
/// deterministic transitive closure of in-module consumers, including mutually
/// recursive groups and consumers of modified class instances.
pub(super) fn expand_dirty_consumers(module: &Module, seed: &[bool]) -> Vec<bool> {
    let n = module.items.len();
    if n == 0 || seed.iter().all(|&b| !b) {
        return vec![false; n];
    }

    let mut active = seed.to_vec();
    let mod_name = module.name.as_str();

    // Reverse edges: referenced in-module binding name -> sorted caller item indices.
    let mut callers_by_name: HashMap<String, Vec<usize>> = HashMap::new();
    let mut uses_methods = vec![false; n];
    for (idx, item) in module.items.iter().enumerate() {
        let mut refs = Vec::new();
        let mut method_use = false;
        collect_in_module_refs(item, mod_name, &mut refs, &mut method_use);
        uses_methods[idx] = method_use;
        refs.sort_unstable();
        refs.dedup();
        for name in refs {
            callers_by_name.entry(name).or_default().push(idx);
        }
    }

    let mut queue: Vec<usize> = active
        .iter()
        .enumerate()
        .filter_map(|(i, &dirty)| dirty.then_some(i))
        .collect();
    let mut instances_dirty = false;

    while let Some(idx) = queue.pop() {
        let item = &module.items[idx];
        match &item.kind {
            ItemKind::Value { name, .. } => {
                enqueue_callers(name, &callers_by_name, &mut active, &mut queue);
            }
            ItemKind::Destructure { pattern, .. } => {
                let mut binders = Vec::new();
                pattern.binders(&mut binders);
                for name in binders {
                    enqueue_callers(name, &callers_by_name, &mut active, &mut queue);
                }
            }
            ItemKind::Instance { info, .. } => {
                enqueue_callers(&info.name, &callers_by_name, &mut active, &mut queue);
                if !instances_dirty {
                    instances_dirty = true;
                    for (caller, &uses_m) in uses_methods.iter().enumerate() {
                        if uses_m && !active[caller] {
                            active[caller] = true;
                            queue.push(caller);
                        }
                    }
                }
            }
            ItemKind::Foreign(_) | ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
        }
    }

    active
}

fn enqueue_callers(
    name: &str,
    callers_by_name: &HashMap<String, Vec<usize>>,
    active: &mut [bool],
    queue: &mut Vec<usize>,
) {
    if let Some(callers) = callers_by_name.get(name) {
        for &caller in callers {
            if !active[caller] {
                active[caller] = true;
                queue.push(caller);
            }
        }
    }
}

fn collect_in_module_refs(
    item: &Item,
    mod_name: &str,
    out: &mut Vec<String>,
    uses_methods: &mut bool,
) {
    let visit_dict = |d: &Dict, out: &mut Vec<String>| {
        d.each_global(&mut |_, m, n| {
            if m == mod_name {
                out.push(n.to_owned());
            }
        });
    };
    if let ItemKind::Instance { info, .. } = &item.kind {
        for (_, d) in &info.supers {
            visit_dict(d, out);
        }
        if let Some((dicts, _)) = &info.derived {
            for d in dicts {
                visit_dict(d, out);
            }
        }
        for (_, _, extra) in &info.defaults {
            for d in extra {
                visit_dict(d, out);
            }
        }
    }
    item.each_body(&mut |body| {
        let mut stack = vec![body];
        while let Some(cur) = stack.pop() {
            match &cur.kind {
                ExprKind::Global { module, name, .. } if module == mod_name => {
                    out.push(name.clone());
                }
                ExprKind::Method { dict, .. } => {
                    *uses_methods = true;
                    visit_dict(dict, out);
                }
                ExprKind::Dicts(_, dicts) => {
                    *uses_methods = true;
                    for d in dicts {
                        visit_dict(d, out);
                    }
                }
                _ => {}
            }
            cur.each_child(&mut |child| stack.push(child));
        }
    });
}
