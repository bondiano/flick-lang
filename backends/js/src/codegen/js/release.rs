//! What the release profile adds to code generation: worker functions for
//! known full applications (`add$2`, `sort$2`, `contains$3`), uncurried
//! callback workers (`fold_left$u3`), and constants for the methods of
//! canonical instances that the module calls through them.

use std::collections::HashMap;

use super::foreign;
use super::names;
use crate::codegen::{EffectBridge, Worker};
use crate::ir::{Expr, ExprKind, Item, ItemKind, Stage};

// A worker may require an additional curried wrapper and export.
fn allows_worker(item: &Item) -> bool {
    !matches!(
        item.optimize_mode(),
        Some(flick_ir::OptimizeMode::None | flick_ir::OptimizeMode::Size)
    )
}

/// The name and worker shape `name$n` a top-level `item` exports in release
/// when the module exports it: a function of at least one value parameter and
/// at least two JS parameters total (`dicts + arity >= 2`, or one and the
/// typed array of `layout`) whose value stages before the last are pure.
pub fn exported_worker<'a>(
    item: &'a Item,
    layout: &dyn Fn(&str) -> Option<usize>,
) -> Option<(&'a str, Worker)> {
    if !allows_worker(item) {
        return None;
    }
    let (name, dicts, arity, before_last_pure, raw_callbacks) = match &item.kind {
        ItemKind::Value {
            name, dicts, body, ..
        } => match &body.kind {
            ExprKind::Lambda { params, .. } => (
                name,
                dicts.len(),
                params.len(),
                params.iter().rev().skip(1).all(|p| p.stage == Stage::Pure),
                None,
            ),
            _ => return None,
        },
        ItemKind::Foreign(f) if f.taken() == f.stages.len() => (
            &f.name,
            f.dicts,
            f.stages.len(),
            f.stages.iter().rev().skip(1).all(|&r| !r),
            foreign::plain_with_callbacks(f).then(|| f.adapter.callbacks.clone()),
        ),
        _ => return None,
    };
    let layout = layout(name);
    let total = dicts + arity + usize::from(layout.is_some());
    (arity >= 1 && total >= 2 && before_last_pure).then_some((
        name.as_str(),
        Worker {
            dicts,
            arity,
            raw_callbacks,
            layout,
        },
    ))
}

/// Like [`exported_worker`], with target-aware filtering of `raw_callbacks` so
/// bridged foreigns on `rt` never expose an unbridged `$u<n>` worker (#1070).
pub fn exported_worker_for<'a>(
    item: &'a Item,
    layout: &dyn Fn(&str) -> Option<usize>,
    rt: bool,
    bridge: EffectBridge,
    foreign_spec: &dyn Fn(&str) -> String,
) -> Option<(&'a str, Worker)> {
    let (name, mut worker) = exported_worker(item, layout)?;
    if worker.raw_callbacks.is_some()
        && let ItemKind::Foreign(f) = &item.kind
        && !foreign::unbridged_callback_foreign(f, rt, bridge, foreign_spec)
    {
        worker.raw_callbacks = None;
    }
    Some((name, worker))
}

/// Functions whose value stages before the last are pure, taking their
/// dictionaries and parameters directly, that the module applies fully
/// somewhere or exports with a worker (`exported_worker`): such a call goes to
/// a worker with all dictionaries and arguments, without intermediate closures.
/// Maps name -> `(dicts, arity, curried_needed)`.
pub(super) fn workers(
    module: &str,
    items: &[Item],
    takes_layout: &dyn Fn(&str) -> bool,
    exported: &dyn Fn(&str) -> bool,
    exported_shape: &dyn Fn(&str) -> Option<(usize, usize)>,
) -> HashMap<String, (usize, usize, bool)> {
    let mut calls = HashMap::new();
    for item in items {
        item.each_body(&mut |e| count_calls(e, module, &mut calls));
    }
    items
        .iter()
        .filter_map(|item| {
            let (name, dicts, arity) = worker_candidate(item, takes_layout)?;
            let by_shape = calls.get(name);
            let refs = by_shape.map_or(0, |b| b.values().sum::<usize>());
            let full = by_shape.and_then(|b| b.get(&(dicts, arity))).copied();
            let exported_matches = exported_shape(name) == Some((dicts, arity));
            if full.is_none() && !exported_matches {
                return None;
            }
            let full = full.unwrap_or(0);
            Some((
                name.to_owned(),
                (dicts, arity, exported(name) || refs > full),
            ))
        })
        .collect()
}

fn worker_candidate<'a>(
    item: &'a Item,
    takes_layout: &dyn Fn(&str) -> bool,
) -> Option<(&'a str, usize, usize)> {
    if !allows_worker(item) {
        return None;
    }
    let (name, dicts, arity, before_last_pure) = match &item.kind {
        ItemKind::Value {
            name, dicts, body, ..
        } => match &body.kind {
            ExprKind::Lambda { params, .. } => (
                name.as_str(),
                dicts.len(),
                params.len(),
                params.iter().rev().skip(1).all(|p| p.stage == Stage::Pure),
            ),
            _ => return None,
        },
        ItemKind::Foreign(f) if f.taken() == f.stages.len() => (
            f.name.as_str(),
            f.dicts,
            f.stages.len(),
            f.stages.iter().rev().skip(1).all(|&r| !r),
        ),
        _ => return None,
    };
    let total = dicts + arity + usize::from(takes_layout(name));
    (arity >= 1 && total >= 2 && before_last_pure).then_some((name, dicts, arity))
}

/// For each value of `module`, how often it is named with each `(dicts, args)`
/// count applied, evaluated left to right.
fn count_calls<'a>(
    e: &'a Expr,
    module: &str,
    out: &mut HashMap<&'a str, HashMap<(usize, usize), usize>>,
) {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        let mut head = cur;
        let mut n = 0;
        while let ExprKind::App {
            func,
            arg_first: false,
            ..
        } = &head.kind
        {
            head = func;
            n += 1;
        }
        let (d, target) = match &head.kind {
            ExprKind::Dicts(inner, dicts) => (dicts.len(), &**inner),
            _ => (0, head),
        };
        if let ExprKind::Global {
            module: m, name, ..
        } = &target.kind
            && m == module
        {
            *out.entry(name.as_str())
                .or_default()
                .entry((d, n))
                .or_default() += 1;
            // the spine is counted: only its arguments remain to visit
            let mut node = cur;
            while let ExprKind::App { func, arg, .. } = &node.kind {
                stack.push(arg);
                node = func;
            }
            continue;
        }
        cur.each_child(&mut |c| stack.push(c));
    }
}

/// The methods of `item` that in release are each a constant
/// `<instance>$<method>` the module exports, which a canonical use calls
/// directly, in this module or an importer.
pub fn direct_methods(item: &Item) -> Vec<(&str, &str)> {
    match &item.kind {
        ItemKind::Instance { info, methods }
            if info.context.is_empty()
                || info.defaults.is_empty()
                    && methods
                        .iter()
                        .all(|(_, m)| matches!(m.kind, ExprKind::Lambda { .. })) =>
        {
            methods
                .iter()
                .map(|(method, _)| (info.name.as_str(), method.as_str()))
                .collect()
        }
        _ => Vec::new(),
    }
}

/// The constant of each direct method of the module's instances (see
/// [`direct_methods`]), by instance and method.
pub(super) fn direct_constants(items: &[Item]) -> HashMap<(String, String), String> {
    items
        .iter()
        .flat_map(direct_methods)
        .map(|(instance, method)| {
            let constant = format!("{}${method}", names::instance(instance));
            ((instance.to_owned(), method.to_owned()), constant)
        })
        .collect()
}
