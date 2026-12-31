//! Environment-aware pruning for builds and test runs.
//!
//! After preflight proves no reachable root depends on an unavailable module,
//! facade, or missing Effect-adapter binding, this pass drops gated-out modules
//! and backward-taints dead items in surviving modules that reference them so
//! backends never emit unavailable modules or top-level static imports to them.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use flick_backend_support::ownership::reconcile_module_ownership;
use flick_ir::Namespace as IrNamespace;

use super::builtin::shared;
use super::facades::{FacadeUse, build_iface_map, item_facade_uses, module_facade_uses};
use super::gated::needs_adapter;
use super::locals::{deferred_local, reachable_block_stmts};
use super::refs::{Reference, collect_expr_references, collect_item_references};
use crate::iface::Namespace;
use crate::ir::{Expr, ExprKind, Item, ItemKind, reach};
use crate::parallel::parallel;
use crate::project::builtins::builtin_preflight_of;
use crate::project::environment::ResolvedEnvironment;
use crate::project::{Compilation, Compiled};
use crate::source::SourceMap;
use crate::types::builtins_of;

/// Returns a pruned copy of `compilation` for its resolved environment (or a
/// straight clone when no environment was resolved).
pub(crate) fn prune_compilation(
    compilation: &Compilation,
    sources: &SourceMap,
    by_class: bool,
) -> Compilation {
    let Some(env) = &compilation.environment else {
        return compilation.clone();
    };
    prune_compilation_for_env(compilation, sources, by_class, env)
}

/// Returns a pruned copy of `compilation` for an explicit `ResolvedEnvironment`.
pub(crate) fn prune_compilation_for_env(
    compilation: &Compilation,
    sources: &SourceMap,
    by_class: bool,
    env: &ResolvedEnvironment,
) -> Compilation {
    let unavailable = collect_unavailable_modules(compilation, env, by_class);
    let check_adapter = env.tags.contains("js")
        && !env.tags.contains("effect")
        && !env.tags.contains("effect-adapter");

    // Collect facade accesses for surviving user modules that might reference an
    // unavailable re-exporting facade.
    let facade_uses: HashMap<String, Vec<FacadeUse>> = if unavailable.is_empty() {
        HashMap::new()
    } else {
        let iface_map = build_iface_map(compilation, by_class);
        compilation
            .modules
            .iter()
            .filter(|m| !unavailable.contains(&m.name))
            .map(|m| (m.name.clone(), module_facade_uses(m, sources, &iface_map)))
            .collect()
    };

    let (tainted_keys, tainted_items) = compute_tainted(
        compilation,
        by_class,
        check_adapter,
        &unavailable,
        &facade_uses,
    );

    let kept: Vec<usize> = (compilation.modules.iter().enumerate())
        .filter(|(_, m)| !unavailable.contains(&m.name))
        .map(|(at, _)| at)
        .collect();
    let modules = parallel(&kept, |at| {
        let mut module = compilation.modules[at].clone();
        prune_module(&mut module, &unavailable, &tainted_keys, &tainted_items);
        module
    });
    compilation.with_modules(modules)
}

fn collect_unavailable_modules(
    compilation: &Compilation,
    env: &ResolvedEnvironment,
    by_class: bool,
) -> HashSet<String> {
    let mut unavailable = HashSet::new();
    for builtin in builtins_of(by_class) {
        if let Some(cond) = &builtin.when
            && !env.matches(cond)
        {
            unavailable.insert(builtin.module.clone());
        }
    }
    for compiled in &compilation.modules {
        let own_ok = compiled
            .interface
            .when
            .as_deref()
            .is_none_or(|cond| env.matches(cond));
        let pkg_cond = match &compiled.package {
            Some(pkg) => compilation.package_when.get(pkg).map(String::as_str),
            None => compilation
                .own_package_when
                .as_ref()
                .map(|(_, c)| c.as_str()),
        };
        let pkg_ok = pkg_cond.is_none_or(|cond| env.matches(cond));
        if !own_ok || !pkg_ok {
            unavailable.insert(compiled.name.clone());
        }
    }
    unavailable
}

/// Computes the fixed-point set of tainted `(module, name)` keys (across both
/// user and built-in modules) and tainted `(module_name, item_idx)` pairs in
/// surviving user modules.
fn compute_tainted(
    compilation: &Compilation,
    by_class: bool,
    check_adapter: bool,
    unavailable: &HashSet<String>,
    facade_uses: &HashMap<String, Vec<FacadeUse>>,
) -> (HashSet<reach::Key>, HashSet<(String, usize)>) {
    let mut tainted_keys: HashSet<reach::Key> = HashSet::new();
    let mut tainted_items: HashSet<(String, usize)> = HashSet::new();
    let builtins = builtin_preflight_of(by_class);

    // Seed adapter-only foreign items when running on JS `rt` without the adapter.
    if check_adapter {
        for compiled in &compilation.modules {
            if unavailable.contains(&compiled.name) {
                continue;
            }
            for (idx, item) in compiled.ir.items.iter().enumerate() {
                if let ItemKind::Foreign(foreign) = &item.kind
                    && needs_adapter(foreign)
                {
                    tainted_items.insert((compiled.name.clone(), idx));
                    for name in reach::defined(item) {
                        tainted_keys.insert((compiled.name.clone(), name));
                    }
                }
            }
        }
        for at in builtins.available(unavailable) {
            if builtins.needs_adapter(at) {
                tainted_keys.extend(builtins.defined(at));
            }
        }
    }

    // Fixed-point backward taint propagation: any item referencing an unavailable
    // module/facade or a tainted item becomes tainted itself. Each item's
    // references are collected once, and a tainted item is not looked at again.
    let all: Vec<usize> = (0..compilation.modules.len()).collect();
    let mut user = parallel(&all, |at| {
        let c = &compilation.modules[at];
        let available = !unavailable.contains(&c.name);
        let items = if available { &c.ir.items[..] } else { &[] };
        (items.iter())
            .map(|item| {
                let mut refs = Vec::new();
                collect_item_references(item, true, None, 0, None, &mut refs);
                (refs, false)
            })
            .collect::<Vec<_>>()
    });
    let mut untainted = builtins.available(unavailable);
    for (compiled, items) in compilation.modules.iter().zip(&mut user) {
        for (idx, (_, tainted)) in items.iter_mut().enumerate() {
            *tainted = tainted_items.contains(&(compiled.name.clone(), idx));
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for (compiled, items) in compilation.modules.iter().zip(&mut user) {
            let mod_facades = facade_uses
                .get(&compiled.name)
                .map_or(&[][..], Vec::as_slice);
            for (idx, (refs, tainted)) in items.iter_mut().enumerate() {
                let item = &compiled.ir.items[idx];
                if !*tainted && item_is_tainted(item, refs, mod_facades, unavailable, &tainted_keys)
                {
                    *tainted = true;
                    tainted_items.insert((compiled.name.clone(), idx));
                    for name in reach::defined(item) {
                        tainted_keys.insert((compiled.name.clone(), name));
                    }
                    changed = true;
                }
            }
        }
        let mut known: HashSet<_> = tainted_keys.iter().map(shared).collect();
        untainted.retain(|&at| {
            let tainted = builtins.is_tainted(at, unavailable, &known);
            if tainted {
                for key in builtins.defined(at) {
                    known.insert(shared(&key));
                    changed |= tainted_keys.insert(key);
                }
            }
            !tainted
        });
    }

    (tainted_keys, tainted_items)
}

fn item_is_tainted(
    item: &flick_ir::Item,
    refs: &[Reference],
    mod_facades: &[FacadeUse],
    unavailable: &HashSet<String>,
    tainted_keys: &HashSet<reach::Key>,
) -> bool {
    if item_facade_uses(mod_facades, item)
        .into_iter()
        .any(|u| u.facades.iter().any(|f| unavailable.contains(f)))
    {
        return true;
    }
    refs.iter().any(|r| match r {
        Reference::Value { key, .. } => unavailable.contains(&key.0) || tainted_keys.contains(key),
        Reference::ModuleOnly { module, .. } => unavailable.contains(module),
    })
}

fn strip_tainted_dead_locals(
    item: &mut Item,
    unavailable: &HashSet<String>,
    tainted_keys: &HashSet<reach::Key>,
) {
    fn walk(expr: &mut Expr, unavailable: &HashSet<String>, tainted_keys: &HashSet<reach::Key>) {
        if let ExprKind::Block(stmts, result) = &mut expr.kind {
            let active = reachable_block_stmts(stmts, result);
            let mut keep = Vec::with_capacity(stmts.len());
            for (stmt, is_active) in stmts.iter().zip(active) {
                if !is_active && let Some((_, _, value)) = deferred_local(stmt) {
                    let mut refs = Vec::new();
                    collect_expr_references(value, &|s| Some(s), 0, None, &mut refs);
                    let tainted = refs.into_iter().any(|r| match r {
                        Reference::Value { key, .. } => {
                            unavailable.contains(&key.0) || tainted_keys.contains(&key)
                        }
                        Reference::ModuleOnly { module, .. } => unavailable.contains(&module),
                    });
                    if tainted {
                        keep.push(false);
                        continue;
                    }
                }
                keep.push(true);
            }
            let mut idx = 0usize;
            stmts.retain(|_| {
                let k = keep[idx];
                idx += 1;
                k
            });
        }
        expr.each_child_mut(&mut |child| walk(child, unavailable, tainted_keys));
    }

    match &mut item.kind {
        ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => {
            walk(body, unavailable, tainted_keys);
        }
        ItemKind::Instance { methods, .. } => {
            for (_, body) in methods {
                walk(body, unavailable, tainted_keys);
            }
        }
        ItemKind::Foreign(foreign) => {
            if let Some(catch) = &mut foreign.catch {
                walk(catch, unavailable, tainted_keys);
            }
        }
        ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
    }
}

fn prune_module(
    module: &mut Compiled,
    unavailable: &HashSet<String>,
    tainted_keys: &HashSet<reach::Key>,
    tainted_items: &HashSet<(String, usize)>,
) {
    let mod_name = module.name.clone();
    let ir = Arc::make_mut(&mut module.ir);
    let mut idx = 0usize;
    ir.items.retain(|_| {
        let keep = !tainted_items.contains(&(mod_name.clone(), idx));
        idx += 1;
        keep
    });
    if !unavailable.is_empty() || !tainted_keys.is_empty() {
        for item in &mut ir.items {
            strip_tainted_dead_locals(item, unavailable, tainted_keys);
        }
    }
    module.imports.retain(|imp| !unavailable.contains(imp));
    ir.labels
        .retain(|name, _| !tainted_keys.contains(&(mod_name.clone(), name.clone())));
    for prefix in &mut ir.initialization.prefixes {
        prefix
            .bindings
            .retain(|name| !tainted_keys.contains(&(mod_name.clone(), name.clone())));
    }
    ir.initialization
        .prefixes
        .retain(|p| !p.bindings.is_empty());

    // Drop exports & re-exports pointing at unavailable modules, unavailable
    // facades, or tainted items.
    let interface = Arc::make_mut(&mut module.interface);
    interface.exports.retain(|export| {
        if unavailable.contains(&export.entity.module)
            || export.via.iter().any(|v| unavailable.contains(v))
        {
            return false;
        }
        if export.entity.namespace == Namespace::Value
            && tainted_keys.contains(&(export.entity.module.clone(), export.entity.name.clone()))
        {
            return false;
        }
        true
    });
    ir.exports
        .values
        .retain(|e| !tainted_keys.contains(&(mod_name.clone(), e.name.clone())));
    reconcile_module_ownership(ir);
    ir.exports.reexports.retain(|re| {
        if unavailable.contains(&re.module) {
            return false;
        }
        if re.namespace == IrNamespace::Value
            && tainted_keys.contains(&(re.module.clone(), re.name.clone()))
        {
            return false;
        }
        module.interface.exports.iter().any(|e| {
            e.entity.module == re.module
                && e.entity.name == re.name
                && matches!(
                    (e.entity.namespace, re.namespace),
                    (Namespace::Value, IrNamespace::Value)
                        | (Namespace::Type, IrNamespace::Type)
                        | (Namespace::Constructor, IrNamespace::Constructor)
                )
        })
    });
}
