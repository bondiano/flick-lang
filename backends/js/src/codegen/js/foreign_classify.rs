//! Classification of `foreign` bindings for release-mode direct calls,
//! uncurried multi-argument callback workers, and native-sync `rt` calls.

use std::collections::HashMap;

use flick_ir::Shape;

use super::foreign::copies;
use super::host_bytes::converts_bytes;
use crate::codegen::{EffectBridge, Options, Resolved, SyncCalls};
use crate::effects::{
    belongs_to, bindings, requires_adapter, runtime_specifier, selected_on_kernel,
};
use crate::ir::{Binding, ExprKind, Foreign, ForeignMode, Item, ItemKind, Module, Stage};

/// Whether the JS function itself can stand for `f` in release: a pure
/// import called with its arguments as they are and returning its result.
/// On Flick's runtime, only data crosses an import the bridge may convert.
fn plain(f: &Foreign) -> bool {
    let info = &f.adapter;
    f.mode == ForeignMode::Pure
        && !matches!(f.binding, Binding::Global { .. })
        && f.dicts == 0
        && f.catch.is_none()
        && !f.stages.is_empty()
        && f.stages.iter().all(|&runtime| !runtime)
        && f.arity == f.stages.len()
        && f.taken() == f.arity
        && info.words.is_empty()
        && info.optional.is_empty()
        && info.callbacks.iter().all(|c| matches!(c, None | Some(1)))
        && !(info.result.nullable || info.result.unit)
        && copies(f).is_none()
        && !converts_bytes(f)
}

/// Whether `f` is plain except for one or more multi-argument pure callbacks
/// (#1070): calling `$f_name` directly is valid whenever those callback
/// arguments are uncurried to their JS arities.
pub(super) fn plain_with_callbacks(f: &Foreign) -> bool {
    let info = &f.adapter;
    f.mode == ForeignMode::Pure
        && !matches!(f.binding, Binding::Global { .. })
        && f.dicts == 0
        && f.catch.is_none()
        && !f.stages.is_empty()
        && f.stages.iter().all(|&runtime| !runtime)
        && f.arity == f.stages.len()
        && f.taken() == f.arity
        && info.words.is_empty()
        && info.optional.is_empty()
        && info
            .callbacks
            .iter()
            .any(|c| matches!(c, Some(n) if *n >= 2))
        && !(info.result.nullable || info.result.unit)
        && copies(f).is_none()
        && !converts_bytes(f)
}

/// Whether `f` is unbridged on the active runtime and can expose a direct
/// uncurried-callback worker `$u<n>` = `$f_name` (#1070).
pub(super) fn unbridged_callback_foreign(
    f: &Foreign,
    rt: bool,
    bridge: EffectBridge,
    foreign_spec: &dyn Fn(&str) -> String,
) -> bool {
    if !plain_with_callbacks(f) {
        return false;
    }
    if !rt {
        return true;
    }
    let data = f.adapter.shapes.iter().all(Shape::is_data) && f.adapter.result_shape.is_data();
    match &f.binding {
        Binding::Module { from, name } => {
            let spec = foreign_spec(from);
            (data || belongs_to(&spec, bindings::OWNED_PREFIX))
                && !belongs_to(&spec, bindings::ADAPTER_PREFIX)
                && (bridge.available() || !requires_adapter(&spec, name, false))
                && selected_on_kernel(&spec, name, bridge)
        }
        Binding::Inline(_) => data,
        Binding::Global { .. } => false,
    }
}

/// Pure foreigns with multi-arg pure callbacks that can be called uncurried
/// directly through `$f_name` (#1070): name -> `(arity, alias, callbacks)`.
pub(super) fn plain_callback_foreigns(
    items: &[Item],
    module: &str,
    options: &Options<'_>,
) -> HashMap<String, (usize, String, Vec<Option<usize>>)> {
    items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Foreign(f)
                if unbridged_callback_foreign(f, options.rt, options.effect_bridge, &|spec| {
                    options.foreign(module, spec)
                }) =>
            {
                Some((
                    f.name.clone(),
                    (
                        f.stages.len(),
                        format!("$f_{}", f.name),
                        f.adapter.callbacks.clone(),
                    ),
                ))
            }
            _ => None,
        })
        .collect()
}

/// The plain foreigns of a module (see [`plain`]), by name, with their arity
/// and import alias: a full application calls the import.
pub(super) fn plain_foreigns(
    items: &[Item],
    module: &str,
    options: &Options<'_>,
) -> HashMap<String, (usize, String)> {
    items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Foreign(f) if plain(f) => {
                if options.rt {
                    let data = f.adapter.shapes.iter().all(Shape::is_data)
                        && f.adapter.result_shape.is_data();
                    match &f.binding {
                        Binding::Module { from, name } => {
                            let spec = options.foreign(module, from);
                            // the runtime's own exports take every value as it is
                            if !(data || belongs_to(&spec, bindings::OWNED_PREFIX))
                                || belongs_to(&spec, bindings::ADAPTER_PREFIX)
                                || (!options.effect_bridge.available()
                                    && requires_adapter(&spec, name, false))
                                || !selected_on_kernel(&spec, name, options.effect_bridge)
                            {
                                return None;
                            }
                        }
                        Binding::Inline(_) => {
                            if !data {
                                return None;
                            }
                        }
                        Binding::Global { .. } => return None,
                    }
                }
                Some((f.name.clone(), (f.stages.len(), format!("$f_{}", f.name))))
            }
            _ => None,
        })
        .collect()
}

/// A function whose full call at a Sync stage may give its value at once, with
/// its dictionaries and arity. One of the runtime names the binding by its
/// specifier and export, and the bridge of the program decides.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SyncCandidate {
    pub name: String,
    pub dicts: usize,
    pub arity: usize,
    pub binding: Option<(String, String)>,
}

impl SyncCandidate {
    /// Whether the call gives a plain value under `bridge`.
    pub fn holds(&self, bridge: EffectBridge) -> bool {
        self.binding.as_ref().is_none_or(|(spec, name)| {
            (bridge.available() || !requires_adapter(spec, name, false))
                && selected_on_kernel(spec, name, bridge)
        })
    }
}

/// The candidates of `module` on `rt`: the functions of Flick, which run what
/// they call themselves, and the runtime's own `ForeignMode::Sync` bindings.
pub fn sync_candidates(module: &Module, resolved: &[Resolved]) -> Vec<SyncCandidate> {
    (module.items.iter())
        .filter_map(|item| sync_candidate(&module.name, item, resolved))
        .collect()
}

/// What `item` of `module` is a candidate as.
pub fn sync_candidate(module: &str, item: &Item, resolved: &[Resolved]) -> Option<SyncCandidate> {
    match &item.kind {
        ItemKind::Value {
            name, dicts, body, ..
        } => {
            if let ExprKind::Lambda { params, .. } = &body.kind
                && let Some((last, before)) = params.split_last()
                && last.stage == Stage::Sync
                && before.iter().all(|p| p.stage == Stage::Pure)
            {
                return Some(SyncCandidate {
                    name: name.clone(),
                    dicts: dicts.len(),
                    arity: params.len(),
                    binding: None,
                });
            }
            None
        }
        ItemKind::Foreign(f)
            if f.mode == ForeignMode::Sync
                && f.taken() == f.stages.len()
                && f.stages.iter().rev().skip(1).all(|&r| !r) =>
        {
            let binding = match &f.binding {
                Binding::Global { .. } => None,
                Binding::Module { from, name } => {
                    let spec = resolved
                        .iter()
                        .find(|r| r.module == module && r.spec == *from)
                        .map_or_else(|| runtime_specifier(true, from), |r| r.specifier.clone());
                    if !belongs_to(&spec, bindings::OWNED_PREFIX)
                        || belongs_to(&spec, bindings::ADAPTER_PREFIX)
                    {
                        return None;
                    }
                    Some((spec, name.clone()))
                }
                Binding::Inline(_) => return None,
            };
            Some(SyncCandidate {
                name: f.name.clone(),
                dicts: f.dicts,
                arity: f.stages.len(),
                binding,
            })
        }
        _ => None,
    }
}

/// The functions of `modules` whose full call at a Sync stage, without an
/// explicit `Within` owner, returns a plain JS value on `rt` and never a `Run`
/// or an `Instruction`: those of Flick, which run what they call themselves,
/// and the runtime's own `ForeignMode::Sync` bindings that do not cross the
/// Effect bridge.
pub fn collect_sync_calls(
    modules: &[Module],
    resolved: &[Resolved],
    rt: bool,
    bridge: EffectBridge,
) -> SyncCalls {
    if !rt {
        return HashMap::new();
    }
    let calls = modules.iter().flat_map(|module| {
        (sync_candidates(module, resolved).into_iter())
            .filter(|candidate| candidate.holds(bridge))
            .map(|c| ((module.name.clone(), c.name), (c.dicts, c.arity)))
    });
    calls.collect()
}
