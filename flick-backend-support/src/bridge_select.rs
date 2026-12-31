//! One owner for opaque web and stream values throughout a build. Native
//! HTTP and streams stay free of Effect until a reachable binding needs
//! the adapter's implementation.

use std::collections::{HashMap, HashSet};

use flick_ir::{Expr, ExprKind, Item, ItemKind, Module};

use crate::EffectBridge;
use crate::effects::{
    on_kernel_with_bridge, rt_specifier, stream_binding, stream_family, web_family,
};

/// The adapter families an item needs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Needs {
    pub web: bool,
    pub stream: bool,
    /// It crosses between the two families.
    pub web_stream: bool,
}

/// An item as the choice of the bridge reads it: of the IR, or what a plan
/// kept of one.
pub trait BridgeItem {
    fn needs(&self) -> Needs;
    /// The name others reach it by.
    fn name(&self) -> Option<&str>;
    /// The top-level names its code names, in the order it names them.
    fn globals(&self, out: &mut Vec<(String, String)>);
}

impl BridgeItem for Item {
    fn needs(&self) -> Needs {
        Needs {
            web: needs_web_adapter(self),
            stream: needs_stream_adapter(self),
            web_stream: is_web_stream_binding(self),
        }
    }

    fn name(&self) -> Option<&str> {
        match &self.kind {
            ItemKind::Value { name, .. } | ItemKind::Service { name, .. } => Some(name),
            ItemKind::Foreign(foreign) => Some(&foreign.name),
            _ => None,
        }
    }

    fn globals(&self, out: &mut Vec<(String, String)>) {
        self.each_body(&mut |e| globals(e, out));
    }
}

/// Choose the [`EffectBridge`] ownership level for `modules` given `builtins`,
/// `available` (whether the adapter package is declared/available), and extra
/// entry-runner `(module, name)` roots.
pub fn select<'a>(
    modules: impl Iterator<Item = &'a Module>,
    builtins: impl Iterator<Item = &'a Module>,
    available: EffectBridge,
    pending: Vec<(String, String)>,
) -> EffectBridge {
    let items = |module: &'a Module| (module.name.as_str(), module.items.as_slice());
    select_items(modules.map(items), builtins.map(items), available, pending)
}

/// [`select`] over the items of each module, by its name.
pub fn select_items<'a, I: BridgeItem + 'a>(
    modules: impl Iterator<Item = (&'a str, &'a [I])>,
    builtins: impl Iterator<Item = (&'a str, &'a [I])>,
    available: EffectBridge,
    mut pending: Vec<(String, String)>,
) -> EffectBridge {
    if available != EffectBridge::Available {
        return available;
    }
    let (mut web, mut stream, mut web_stream) = (false, false, false);
    let mut scan = |item: &I| {
        let needs = item.needs();
        web |= needs.web;
        stream |= needs.stream;
        web_stream |= needs.web_stream;
        web && stream
    };
    // Include all exports of source libraries as well as the entry modules:
    // opaque values passed between them must share an implementation.
    for (_, items) in modules {
        for item in items {
            item.globals(&mut pending);
            if scan(item) {
                return EffectBridge::owning(true, true);
            }
        }
    }
    let mut definitions = HashMap::new();
    for (module, items) in builtins {
        for item in items {
            if let Some(name) = item.name() {
                definitions.insert((module.to_owned(), name.to_owned()), item);
            }
        }
    }
    let mut seen = HashSet::new();
    while let Some(key) = pending.pop() {
        if !seen.insert(key.clone()) {
            continue;
        }
        let Some(item) = definitions.get(&key) else {
            continue;
        };
        if scan(item) {
            return EffectBridge::owning(true, true);
        }
        item.globals(&mut pending);
    }
    if web_stream && (web || stream) {
        web = true;
        stream = true;
    }
    EffectBridge::owning(web, stream)
}

/// A reachable web binding only the adapter has: an Http one, an RPC server,
/// a stream or a transport of its own. Requests, responses and procedures
/// then cross to it as its values.
fn needs_web_adapter(item: &Item) -> bool {
    let ItemKind::Foreign(foreign) = &item.kind else {
        return false;
    };
    let Some((source, export)) = foreign.binding.module_export() else {
        return false;
    };
    web_family(source)
        && !rt_specifier(source).is_some_and(|spec| on_kernel_with_bridge(&spec, export, true))
}

/// A reachable stream binding only the adapter has: an adapter-only `Stream`,
/// `Channel`, or `Sink` binding, or a binding in another package (such as
/// `SubscriptionRef.changes`, `ChildProcess.stdout`, or `Http.Multipart.parts`)
/// that produces or consumes an adapter stream.
fn needs_stream_adapter(item: &Item) -> bool {
    let ItemKind::Foreign(foreign) = &item.kind else {
        return false;
    };
    let Some((source, export)) = foreign.binding.module_export() else {
        return false;
    };
    (stream_family(source) || stream_binding(source, export))
        && !rt_specifier(source).is_some_and(|spec| on_kernel_with_bridge(&spec, export, true))
}

/// Whether `item` is a binding that crosses between the web family and the
/// stream family (e.g. `Http.ServerResponse.stream`, `Http.ClientResponse.stream`).
/// Whenever either family runs in the adapter, both must agree on the stream ABI.
fn is_web_stream_binding(item: &Item) -> bool {
    let ItemKind::Foreign(foreign) = &item.kind else {
        return false;
    };
    let Some((source, export)) = foreign.binding.module_export() else {
        return false;
    };
    web_family(source) && stream_binding(source, export)
}

fn globals(expr: &Expr, pending: &mut Vec<(String, String)>) {
    if let ExprKind::Global { module, name, .. } = &expr.kind {
        pending.push((module.clone(), name.clone()));
    }
    expr.each_child(&mut |child| globals(child, pending));
}
