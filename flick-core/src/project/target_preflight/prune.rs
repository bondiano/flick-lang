//! Environment-aware pruning for builds and test runs.
//!
//! After preflight proves no reachable root depends on an unavailable module,
//! facade, or missing Effect-adapter binding, this pass drops gated-out modules
//! and backward-taints dead items in surviving modules that reference them so
//! backends never emit unavailable modules or top-level static imports to them.

use flick_backend_support::ownership::reconcile_module_ownership;
use flick_ir::{Namespace as IrNamespace, Reexport};

use super::locals::{deferred_local, reachable_block_stmts};
use super::refs::{Reference, collect_expr_references};
use super::taint::Taint;
use crate::iface::Namespace;
use crate::ir::{Expr, ExprKind, Item, ItemKind};
use crate::parallel::parallel;
use crate::project::environment::ResolvedEnvironment;
use crate::project::{Compilation, Compiled};
use crate::source::SourceMap;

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
    let taint = Taint::of(compilation, sources, by_class, env);
    let kept: Vec<usize> = (compilation.modules.iter().enumerate())
        .filter(|(_, m)| !taint.unavailable.contains(&m.name))
        .map(|(at, _)| at)
        .collect();
    let modules = parallel(&kept, |at| {
        let mut module = compilation.modules[at].clone();
        module.imports.retain(|m| !taint.unavailable.contains(m));
        if is_touched(at, &module, &taint) {
            prune_module(at, &mut module, &taint);
        } else if cfg!(test) {
            let mut pruned = module.clone();
            prune_module(at, &mut pruned, &taint);
            assert_eq!(format!("{:?}", module.ir), format!("{:?}", pruned.ir));
        }
        module
    });
    compilation.with_modules(modules)
}

/// Whether pruning changes the module at `at`: most name nothing the
/// environment lacks, and keep their IR as it is, shared.
fn is_touched(at: usize, module: &Compiled, taint: &Taint) -> bool {
    let items = &module.ir.uses().items;
    (items.iter().enumerate()).any(|(i, item)| taint.has_item(at, i) || taint.any(&item.dead))
        || (module.interface.outline().exports.iter()).any(|export| taint.has_export(export))
        || (module.ir.exports().reexports.iter()).any(|reexport| leads_out(reexport, taint))
}

fn leads_out(reexport: &Reexport, taint: &Taint) -> bool {
    taint.unavailable.contains(&reexport.module)
        || reexport.namespace == IrNamespace::Value
            && taint.has_name(&reexport.module, &reexport.name)
}

fn strip_tainted_dead_locals(item: &mut Item, taint: &Taint) {
    fn walk(expr: &mut Expr, taint: &Taint) {
        if let ExprKind::Block(stmts, result) = &mut expr.kind {
            let active = reachable_block_stmts(stmts, result);
            let mut keep = Vec::with_capacity(stmts.len());
            for (stmt, is_active) in stmts.iter().zip(active) {
                if !is_active && let Some((_, _, value)) = deferred_local(stmt) {
                    let mut refs = Vec::new();
                    collect_expr_references(value, &|s| Some(s), 0, None, &mut refs);
                    let tainted = refs.into_iter().any(|r| match r {
                        Reference::Value { key, .. } => {
                            taint.unavailable.contains(&key.0) || taint.has_name(&key.0, &key.1)
                        }
                        Reference::ModuleOnly { module, .. } => taint.unavailable.contains(&module),
                        Reference::Constructor { module, symbol, .. } => {
                            taint.unavailable.contains(&module)
                                || taint.unsupported.contains(symbol.as_str())
                        }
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
        expr.each_child_mut(&mut |child| walk(child, taint));
    }

    match &mut item.kind {
        ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => {
            walk(body, taint);
        }
        ItemKind::Instance { methods, .. } => {
            for (_, body) in methods {
                walk(body, taint);
            }
        }
        ItemKind::Foreign(foreign) => {
            if let Some(catch) = &mut foreign.catch {
                walk(catch, taint);
            }
        }
        ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
    }
}

fn prune_module(at: usize, module: &mut Compiled, taint: &Taint) {
    let name = module.name.clone();
    let ir = module.ir.make_mut();
    let mut idx = 0usize;
    ir.items.retain(|_| {
        let keep = !taint.has_item(at, idx);
        idx += 1;
        keep
    });
    for item in &mut ir.items {
        strip_tainted_dead_locals(item, taint);
    }
    ir.labels.retain(|label, _| !taint.has_name(&name, label));
    for prefix in &mut ir.initialization.prefixes {
        (prefix.bindings).retain(|binding| !taint.has_name(&name, binding));
    }
    ir.initialization
        .prefixes
        .retain(|p| !p.bindings.is_empty());

    // Drop exports & re-exports pointing at unavailable modules, unavailable
    // facades, or tainted items.
    let interface = module.interface.make_mut();
    interface.exports.retain(|export| !taint.has_export(export));
    ir.exports
        .values
        .retain(|e| !taint.has_name(&name, &e.name));
    reconcile_module_ownership(ir);
    ir.exports.reexports.retain(|re| {
        !leads_out(re, taint)
            && module.interface.exports.iter().any(|e| {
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
