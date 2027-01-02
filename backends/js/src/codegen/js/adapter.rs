//! Adapter-only stubs on Flick's own runtime (`rt`) when `@flick-lang/effect-ts`
//! is absent. Built-in modules may define top-level values (such as
//! `FileSystem.node = node_of FileSystem`) whose initializers reach an
//! adapter-only foreign binding. Deferring them to pure lazy stubs lets a
//! module load cleanly when those values are unused, while keeping build-time
//! `FLICK-P064` checks and bundler tree-shaking intact.

use std::collections::HashMap;

use super::Gen;
use super::doc::Js;
use crate::codegen::{EffectBridge, Resolved};
use crate::effects::{bindings, requires_adapter, runtime_specifier};
use crate::ir::{Binding, Expr, ExprKind, Foreign, ForeignMode, Item, ItemKind, Module};

#[cfg(test)]
#[path = "adapter_tests.rs"]
mod tests;

/// Resolves the runtime specifier of `from` in `module`, matching [`crate::codegen::Options::foreign`].
fn foreign_spec(module: &str, from: &str, resolved: &[Resolved]) -> String {
    resolved
        .iter()
        .find(|r| r.module == module && r.spec == from)
        .map_or_else(|| runtime_specifier(true, from), |r| r.specifier.clone())
}

/// Diagnostic message when `f` in `module` needs the optional Effect adapter on `rt`.
pub(super) fn foreign_missing_message(
    module: &str,
    f: &Foreign,
    resolved: &[Resolved],
) -> Option<String> {
    let Binding::Module { from, name } = &f.binding else {
        return None;
    };
    let spec = foreign_spec(module, from, resolved);
    requires_adapter(&spec, name, f.mode == ForeignMode::Effect).then(|| {
        format!(
            "`{spec}` `{name}` requires the optional `{}` adapter",
            bindings::ADAPTER_PREFIX
        )
    })
}

/// An item that may need a stub: a binding only the adapter has, with the
/// message of its stub, or a value and the top-level names it reaches, in the
/// order its body names them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StubItem {
    Missing(String, String),
    Reaches(String, Vec<(String, String)>),
}

/// The items of `module` that may need a stub.
pub fn stub_items(module: &Module, resolved: &[Resolved]) -> Vec<StubItem> {
    let stub = |item: &Item| match &item.kind {
        ItemKind::Foreign(f) => foreign_missing_message(&module.name, f, resolved)
            .map(|message| StubItem::Missing(f.name.clone(), message)),
        ItemKind::Value { name, body, .. } => {
            let mut names = Vec::new();
            globals(body, &mut names);
            Some(StubItem::Reaches(name.clone(), names))
        }
        _ => None,
    };
    module.items.iter().filter_map(stub).collect()
}

/// Every `(module, item)` that is a binding only the adapter has or whose
/// body reaches one, mapped to its error message.
pub fn adapter_stubs(modules: &[(&str, Vec<StubItem>)]) -> HashMap<(String, String), String> {
    let mut stubs = HashMap::new();
    let mut pending = Vec::new();
    for (module, items) in modules {
        for item in items {
            match item {
                StubItem::Missing(name, message) => {
                    stubs.insert(((*module).to_owned(), name.clone()), message.clone());
                }
                StubItem::Reaches(name, names) => {
                    pending.push((((*module).to_owned(), name.clone()), names));
                }
            }
        }
    }
    let mut changed = !stubs.is_empty();
    while changed {
        changed = false;
        for (key, names) in &pending {
            if !stubs.contains_key(key)
                && let Some(message) = names.iter().find_map(|name| stubs.get(name)).cloned()
            {
                stubs.insert(key.clone(), message);
                changed = true;
            }
        }
    }
    stubs
}

/// Collects every `(module, item)` across `modules` that is an adapter-only
/// foreign binding or whose body reaches one, mapped to its error message.
pub fn collect_adapter_stubs(
    modules: &[Module],
    resolved: &[Resolved],
    rt: bool,
    effect_bridge: EffectBridge,
) -> HashMap<(String, String), String> {
    if !rt || effect_bridge.available() {
        return HashMap::new();
    }
    let modules: Vec<_> = (modules.iter())
        .map(|module| (module.name.as_str(), stub_items(module, resolved)))
        .collect();
    adapter_stubs(&modules)
}

/// The top-level names `expr` names, in that order, each once.
fn globals(expr: &Expr, out: &mut Vec<(String, String)>) {
    if let ExprKind::Global { module, name, .. } = &expr.kind
        && !out.iter().any(|(m, n)| m == module && n == name)
    {
        out.push((module.clone(), name.clone()));
    }
    expr.each_child(&mut |child| globals(child, out));
}

impl<'d> Gen<'_, 'd> {
    /// Emits a pure lazy value stub that never runs at module load time,
    /// tree-shakes cleanly in browser bundles, and throws `message` on any
    /// call, property access, or prototype check (`instanceof`).
    pub(super) fn missing_adapter_value(&self, message: &str) -> Js<'d> {
        let literal = serde_json::to_string(message).expect("a diagnostic string serializes");
        let code = if self.options.typescript() {
            format!(
                "(/*#__PURE__*/ (() => {{ const $m = (): never => {{ throw new Error({literal}); }}; return new Proxy($m, {{ get: $m, set: $m, has: $m, getPrototypeOf: $m }}); }})() as any)"
            )
        } else {
            format!(
                "(() => {{ const $m = () => {{ throw new Error({literal}); }}; return new Proxy($m, {{ get: $m, set: $m, has: $m, getPrototypeOf: $m }}); }})()"
            )
        };
        self.leaf(&code)
    }

    /// Emits a throwing function stub for an unavailable adapter-only binding.
    pub(super) fn missing_adapter_fn(&self, message: &str) -> String {
        let literal = serde_json::to_string(message).expect("a diagnostic string serializes");
        let missing = format!("(() => {{ throw new Error({literal}); }})");
        if self.options.typescript() {
            format!("({missing} as any)")
        } else {
            missing
        }
    }

    /// Returns a deferred stub for a top-level non-function value whose
    /// initializer reaches an adapter-only binding on `rt` without the adapter.
    pub(super) fn adapter_value_stub(
        &self,
        name: &str,
        dicts: &[String],
        body: &Expr,
    ) -> Option<Js<'d>> {
        if !self.kernel
            || self.options.effect_bridge.available()
            || !dicts.is_empty()
            || matches!(body.kind, ExprKind::Lambda { .. })
        {
            return None;
        }
        if !self.options.builtins.contains(&self.module) && !self.has_local_missing_adapter {
            return None;
        }
        let message = self.lookup_adapter_stub(name)?;
        Some(self.missing_adapter_value(message))
    }

    fn lookup_adapter_stub(&self, name: &str) -> Option<&str> {
        let key = (self.module.to_owned(), name.to_owned());
        if let Some(stubs) = self.options.adapter_stubs {
            stubs.get(&key).map(String::as_str)
        } else {
            self.local_adapter_stubs.get(&key).map(String::as_str)
        }
    }
}
