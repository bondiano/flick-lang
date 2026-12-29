//! The exports of a module as its IR gives them to the backend: its own
//! values, with the stages of a Sync one and the summary of a projection,
//! and what it exports of others.

use std::mem;

#[cfg(not(target_arch = "wasm32"))]
use flick_backend_support::ownership::ModuleOwnershipPlan;
use flick_ir::{
    Exported, Exports, InlineHint, Item, ItemKind, Module, Namespace as IrNamespace, NoAlloc,
    Projection, Reexport,
};

use crate::iface::{Decl, Interface, Namespace};
use crate::types::{Type, Typing};

/// The exports `interface` lists for `module`, whose code tells which of
/// its values are projections.
pub fn exports(module: &Module, interface: &Interface) -> Exports {
    let mut out = Exports::default();
    #[cfg(not(target_arch = "wasm32"))]
    let plan = ModuleOwnershipPlan::for_module(module, &|_, _| None);
    for export in &interface.exports {
        let entity = &export.entity;
        if entity.module == module.name {
            if entity.namespace == Namespace::Value {
                let sync = export.scheme.as_ref().and_then(sync_stages);
                let name = entity.name.clone();
                let projection = projection(module, &name);
                #[cfg(not(target_arch = "wasm32"))]
                let ownership = {
                    let has_value = module.items.iter().any(
                        |item| matches!(&item.kind, ItemKind::Value { name: n, .. } if n == &name),
                    );
                    has_value
                        .then(|| {
                            plan.summaries.get(&name).cloned().or_else(|| {
                                interface
                                    .abi
                                    .as_ref()
                                    .and_then(|abi| abi.values.iter().find(|v| v.name == name))
                                    .and_then(|v| v.ownership.clone())
                            })
                        })
                        .flatten()
                };
                #[cfg(target_arch = "wasm32")]
                let ownership = None;
                out.values.push(Exported {
                    name,
                    sync,
                    projection,
                    ownership,
                });
            }
            continue;
        }
        let namespace = match entity.namespace {
            _ if matches!(export.decl, Decl::Method | Decl::Blocked) => continue,
            Namespace::Value => IrNamespace::Value,
            Namespace::Constructor => IrNamespace::Constructor,
            Namespace::Type => IrNamespace::Type,
        };
        out.reexports.push(Reexport {
            module: entity.module.clone(),
            namespace,
            name: entity.name.clone(),
        });
    }
    for (_, helpers) in &interface.pure_impls {
        for (helper, scheme) in helpers {
            if out.values.iter().any(|v| &v.name == helper) {
                continue;
            }
            let sync = sync_stages(scheme);
            let projection = projection(module, helper);
            #[cfg(not(target_arch = "wasm32"))]
            let ownership = {
                let has_value = module.items.iter().any(
                    |item| matches!(&item.kind, ItemKind::Value { name: n, .. } if n == helper),
                );
                has_value
                    .then(|| plan.summaries.get(helper).cloned())
                    .flatten()
            };
            #[cfg(target_arch = "wasm32")]
            let ownership = None;
            out.values.push(Exported {
                name: helper.clone(),
                sync,
                projection,
                ownership,
            });
        }
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        out.ownership_evidence = plan.evidence;
    }
    out
}

/// Populates `module.exports.values` and `module.exports.reexports` from
/// `interface` while preserving any `@export "name"` entries already lowered
/// into `module.exports.host`.
#[inline]
pub fn fill_exports(module: &mut Module, interface: &Interface) {
    let mut out = exports(module, interface);
    out.no_alloc = mem::take(&mut module.exports.no_alloc);
    #[cfg(not(target_arch = "wasm32"))]
    {
        out.host = mem::take(&mut module.exports.host);
        keep_lowered_evidence(&mut out, module);
    }
    module.exports = out;
}

/// Keeps in `out` the ownership evidence the lowering of `module` recorded
/// for its values, such as which loans are shared: [`exports`] does not
/// derive it again.
#[cfg(not(target_arch = "wasm32"))]
pub fn keep_lowered_evidence(out: &mut Exports, module: &Module) {
    for ev in &module.exports.ownership_evidence {
        let exists = module
            .items
            .iter()
            .any(|item| matches!(&item.kind, ItemKind::Value { name, .. } if name == &ev.item));
        if exists && !out.ownership_evidence.contains(ev) {
            out.ownership_evidence.push(ev.clone());
        }
    }
}

/// Builds the initial `Exports` table for a lowered module, keeping only
/// `@export "name"` entries whose binding exists in `items`.
pub(super) fn host_exports(typing: &Typing, items: &[Item]) -> Exports {
    #[cfg(not(target_arch = "wasm32"))]
    {
        let host = typing
            .host_exports
            .iter()
            .filter(|export| {
                items.iter().any(|item| match &item.kind {
                    ItemKind::Value { name, .. } => name == &export.name,
                    ItemKind::Foreign(f) => f.name == export.name,
                    _ => false,
                })
            })
            .cloned()
            .collect();
        Exports {
            host,
            no_alloc: no_alloc(typing, items),
            ..Exports::default()
        }
    }
    #[cfg(target_arch = "wasm32")]
    {
        Exports {
            no_alloc: no_alloc(typing, items),
            ..Exports::default()
        }
    }
}

/// The `@no_alloc` demands of the functions in `items`. One whose `@native`
/// binding was selected keeps it: the host's code has to be confirmed too.
fn no_alloc(typing: &Typing, items: &[Item]) -> Vec<NoAlloc> {
    (typing.function_marks.no_alloc.iter())
        .filter(|demand| {
            items.iter().any(|item| match &item.kind {
                ItemKind::Value { name, .. } => *name == demand.item,
                ItemKind::Foreign(f) => f.name == demand.item,
                _ => false,
            })
        })
        .cloned()
        .collect()
}

/// The summary of the value `name` of `module` when it is a projection
/// that takes no dictionaries, which other modules read in place of a call.
fn projection(module: &Module, name: &str) -> Option<Projection> {
    module.items.iter().find_map(|item| match &item.kind {
        ItemKind::Value {
            name: n,
            type_params,
            dicts,
            inline,
            body,
            ..
        } if n == name
            && dicts.is_empty()
            && item.allows_optimization()
            && *inline != Some(InlineHint::Never) =>
        {
            Projection::of(type_params, body)
        }
        _ => None,
    })
}

/// The supplied arrows of an exported value whose last stage is Sync and
/// reads services: a stage of local state alone needs none and runs at once.
fn sync_stages(scheme: &Type) -> Option<usize> {
    let mut ty = scheme;
    let mut stages = 0;
    loop {
        match ty {
            Type::Forall { body, .. } => ty = body,
            Type::Captured { ty: inner, .. } | Type::Bounded { ty: inner, .. } => ty = inner,
            Type::Fun {
                param,
                effects,
                result,
                ..
            } => {
                if effects.is_none() && matches!(param.as_ref(), Type::Erased(_)) {
                    ty = result;
                    continue;
                }
                stages += 1;
                match effects {
                    None => ty = result,
                    Some(effects) => {
                        return (effects.sync && effects.local_arrow().is_none()).then_some(stages);
                    }
                }
            }
            _ => return None,
        }
    }
}

#[cfg(test)]
mod tests {
    use flick_ir::{Exported, Namespace, Reexport};

    use crate::ir::tests::lower_text;
    use crate::sort::sort_dyn;

    #[test]
    fn a_module_lists_its_own_values_and_what_it_exports_of_others() {
        let text = "module App exposing (Enum, count, plain, doubled, scaled, wait)\n\n\
                    import Enum exposing (Enum)\n\n@sync reader\nservice Read =\n  value : Float -> Float\n\n\
                    count : Float\nlet count = 0\n\n\
                    plain : Float -> Float -> Float\nlet plain a b = a + b\n\n\
                    doubled : Unit ->{Read} Float\nlet doubled () = Read.value count * 2\n\n\
                    scaled : Float -> Unit ->{Read} Float\n\
                    let scaled by () = Read.value count * by\n\n\
                    wait : Float ->{Async;} Float\nlet wait n = n\n\n\
                    hidden : Unit ->{Read} Float\nlet hidden () = Read.value count\n";
        let exports = lower_text("App", text).expect("lowers").exports;
        let mut values = exports.values;
        sort_dyn(&mut values, &mut |a, b| a.name.cmp(&b.name));
        let value = |name: &str, sync| Exported {
            name: name.to_owned(),
            sync,
            projection: None,
            ownership: None,
        };
        // only a function whose last stage is Sync counts its arrows; what
        // the module keeps to itself is not listed
        assert_eq!(
            values,
            [
                value("count", None),
                value("doubled", Some(1)),
                value("plain", None),
                value("scaled", Some(2)),
                value("wait", None),
            ]
        );
        assert_eq!(
            exports.reexports,
            [Reexport {
                module: "Enum".to_owned(),
                namespace: Namespace::Type,
                name: "Enum".to_owned(),
            }]
        );
    }

    /// A stage of local state alone reads no services: a pure caller in
    /// another module runs it at once, so it is not a Sync export.
    #[test]
    fn a_local_function_is_not_a_sync_export() {
        let text = "module App exposing (Cell, cell, bump)\n\n\
                    type alias Cell = { mut value : Int }\n\n\
                    cell : Int ->{mut s} Local s Cell\nlet cell n = { value = n }\n\n\
                    bump : Local s Cell -> Unit ->{mut s} Unit\n\
                    let bump c () = c.value = c.value + 1\n";
        let exports = lower_text("App", text).expect("lowers").exports;
        assert!(
            exports.values.iter().all(|v| v.sync.is_none()),
            "{:?}",
            exports.values
        );
        assert_eq!(exports.values.len(), 2);
    }

    /// An exported projection, the accessor or the explicit `fun` alike,
    /// carries its summary; a function that computes, or a projection the
    /// module keeps to itself, does not.
    #[test]
    fn an_exported_projection_carries_its_summary() {
        let text = "module App exposing (User, city, also, label)\n\n\
                    type alias User = { name : String; address : { city : String } }\n\n\
                    city : User -> String\nlet city = .address.city\n\n\
                    also : User -> String\nlet also = fun u -> u.address.city\n\n\
                    label : User -> String\nlet label u = u.name ++ \"!\"\n\n\
                    hidden : User -> String\nlet hidden = .name\n";
        let exports = lower_text("App", text).expect("lowers").exports;
        let summary = |name: &str| {
            let value = exports.values.iter().find(|e| e.name == name);
            value.expect("exported").projection.clone()
        };
        for name in ["city", "also"] {
            let summary = summary(name).expect("a projection");
            assert_eq!(summary.version, flick_ir::PROJECTION_VERSION);
            assert_eq!(summary.path, ["address", "city"], "{name}");
            assert!(
                summary.param.is_some() && summary.result.is_some(),
                "{summary:?}"
            );
        }
        assert_eq!(summary("label"), None);
        assert!(exports.values.iter().all(|e| e.name != "hidden"));
    }
}
