//! Linking plugins to a program, before anything runs: each `foreign …
//! from "plugin:<id>" "<name>"` must name a loaded plugin and a function of
//! it of the binding's kind, and the binding, which carries the function's
//! name, must have the declared signature in the program's interfaces.

use std::sync::Arc;
use std::sync::atomic::Ordering;

use flick_core::iface::{Interface, Namespace};
use flick_core::ir::ForeignMode;
use flick_core::ir::memory::{Block, Exit, ForeignCallSpec, Instruction, Operation, Program};
use flick_core::types::show_type;

use flick_vm_core::plugins_abi::PluginInvoker;
use flick_vm_core::plugins_buffers::BufferHost;

use super::value_abi::{from_plugin, to_plugin};
use super::{Loaded, PluginError, PluginValue, Plugins, plugin_of};
use crate::reference::{Error, Heap, Value};

/// Plugins linked to one program; the tiers run it with them.
#[derive(Debug, Clone)]
pub struct Linked(pub(crate) Arc<Plugins>);

impl Linked {
    /// The loaded plugins, for their counters.
    #[must_use]
    pub fn plugins(&self) -> &Plugins {
        &self.0
    }

    /// Returns a type-erased [`PluginInvoker`] handle for lower VM crates.
    #[cfg_attr(
        target_arch = "wasm32",
        expect(clippy::arc_with_non_send_sync, reason = "wasm32 runs one thread")
    )]
    pub(crate) fn as_invoker(&self) -> Arc<dyn PluginInvoker> {
        Arc::new(self.clone())
    }

    /// Calls a function of `plugin` across the component boundary with
    /// copies of `args`, which stay the caller's: their bytes are copied
    /// into buffers moved to the call, and the result's out of the plugin,
    /// into `heap`.
    pub(crate) fn call(
        &self,
        heap: &mut Heap,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[Value],
    ) -> Result<Value, Error> {
        let loaded = self.loaded(plugin, name, intrinsic)?;
        let mut values = Vec::with_capacity(args.len());
        for arg in args {
            if let Err(err) = to_plugin(heap, arg, &*loaded.buffers, &mut values) {
                // the buffers adopted for the call end with it
                for value in values {
                    if let PluginValue::OwnedBytes(buffer) = value {
                        loaded.buffers.discard(buffer.handle);
                    }
                }
                return Err(err);
            }
        }
        for len in values.iter().filter_map(PluginValue::payload_len) {
            self.0.copies.add(1, len);
        }
        let result = self.invoke_loaded(loaded, plugin, name, intrinsic, &values)?;
        from_plugin(heap, result, &*loaded.buffers)
    }

    /// The loaded `plugin`, which must declare `name`: a pass may write
    /// calls the link never saw, and only declared ones cross.
    fn loaded(&self, plugin: &str, name: &str, intrinsic: bool) -> Result<&Loaded, Error> {
        let loaded = self
            .0
            .find(plugin)
            .ok_or_else(|| Error::Plugin(format!("`{plugin}` is not loaded")))?;
        let declared = if intrinsic {
            &loaded.descriptor.intrinsics
        } else {
            &loaded.descriptor.host_functions
        };
        if declared.iter().any(|f| f.name == name) {
            Ok(loaded)
        } else {
            Err(Error::Plugin(format!("`{plugin}` declares no `{name}`")))
        }
    }

    fn invoke_loaded(
        &self,
        loaded: &Loaded,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[PluginValue],
    ) -> Result<PluginValue, Error> {
        loaded.buffers.release_discarded()?;
        self.0.boundary_calls.fetch_add(1, Ordering::Relaxed);
        let result = if intrinsic {
            loaded.host.invoke_intrinsic(name, args)
        } else {
            loaded.host.invoke_host_function(name, args)
        };
        result.map_err(|reason| Error::Plugin(format!("`{plugin}`: `{name}` failed: {reason}")))
    }
}

impl PluginInvoker for Linked {
    fn call(
        &self,
        heap: &mut Heap,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[Value],
    ) -> Result<Value, Error> {
        Self::call(self, heap, plugin, name, intrinsic, args)
    }

    fn buffers(
        &self,
        plugin: &str,
        name: &str,
        intrinsic: bool,
    ) -> Result<Arc<dyn BufferHost>, Error> {
        let loaded = self.loaded(plugin, name, intrinsic)?;
        Ok(Arc::clone(&loaded.buffers) as Arc<dyn BufferHost>)
    }

    fn invoke(
        &self,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[PluginValue],
    ) -> Result<PluginValue, Error> {
        let loaded = self.loaded(plugin, name, intrinsic)?;
        self.invoke_loaded(loaded, plugin, name, intrinsic, args)
    }

    fn copied(&self, len: usize) {
        self.0.copies.add(1, len);
    }
}

impl Plugins {
    /// Links these plugins to `program`, whose modules' interfaces are
    /// `interfaces`.
    ///
    /// # Errors
    /// The first binding that names an unknown plugin or function, or whose
    /// type differs from the plugin's signature, named.
    #[cfg_attr(
        target_arch = "wasm32",
        expect(clippy::arc_with_non_send_sync, reason = "wasm32 runs one thread")
    )]
    pub fn link(self, program: &Program, interfaces: &[Interface]) -> Result<Linked, PluginError> {
        Arc::new(self).link_shared(program, interfaces)
    }

    /// Links this shared plugin registry to `program`, keeping the same live
    /// component instances across repeated reloads in a persistent session.
    ///
    /// # Errors
    /// The first binding that names an unknown plugin or function, or whose
    /// type differs from the plugin's signature, named.
    pub fn link_shared(
        self: &Arc<Self>,
        program: &Program,
        interfaces: &[Interface],
    ) -> Result<Linked, PluginError> {
        let mut specs = Vec::new();
        for function in program.functions.values() {
            foreign_calls(&function.body, &mut specs);
        }
        for spec in specs {
            if let Some(plugin) = plugin_of(spec.from.as_deref()) {
                self.check(plugin, spec, interfaces)?;
            }
        }
        Ok(Linked(Arc::clone(self)))
    }

    fn check(
        &self,
        plugin: &str,
        spec: &ForeignCallSpec,
        interfaces: &[Interface],
    ) -> Result<(), PluginError> {
        let binding = format!("{}.{}", spec.module, spec.name);
        let unbound = |reason: String| PluginError::Unbound {
            plugin: plugin.to_owned(),
            binding: binding.clone(),
            reason,
        };
        if spec.dicts != 0 || spec.has_catch {
            return Err(unbound(
                "takes a class dictionary or a `catch`, which no plugin function does".to_owned(),
            ));
        }
        let loaded = self
            .find(plugin)
            .ok_or_else(|| unbound("names a plugin that is not loaded".to_owned()))?;
        let (kind, functions) = if spec.mode == ForeignMode::Pure {
            ("intrinsic", &loaded.descriptor.intrinsics)
        } else {
            ("host function", &loaded.descriptor.host_functions)
        };
        let declared = functions
            .iter()
            .find(|f| f.name == spec.name)
            .ok_or_else(|| unbound(format!("names no {kind} `{}` of the plugin", spec.name)))?;
        let scheme = interfaces
            .iter()
            .find(|i| i.module == spec.module)
            .and_then(|i| i.find(Namespace::Value, &spec.name))
            .and_then(|export| export.scheme.as_ref())
            .ok_or_else(|| {
                unbound(format!(
                    "is not exported by `{}`, so its type is not checked against the {kind}",
                    spec.module
                ))
            })?;
        let program = show_type(scheme);
        if same_signature(&program, &declared.signature) {
            Ok(())
        } else {
            Err(PluginError::Signature {
                plugin: plugin.to_owned(),
                binding,
                declared: declared.signature.clone(),
                program,
            })
        }
    }
}

/// Types as the compiler shows them, ignoring spacing; empty and sealed
/// impurity rows (`->{}`, `->{Alloc}`, `->{State}`, `->{IO}`) normalize to
/// plain arrows, as a host function's runtime impurity is not part of a
/// plugin's ABI signature.
fn same_signature(program: &str, declared: &str) -> bool {
    let normal = |s: &str| {
        let mut compact: String = s.split_whitespace().collect();
        for row in [
            "->{Prelude.Alloc}",
            "->{Prelude.State}",
            "->{Prelude.IO}",
            "->{Alloc}",
            "->{State}",
            "->{IO}",
            "->{}",
        ] {
            compact = compact.replace(row, "->");
        }
        compact
    };
    normal(program) == normal(declared)
}

fn foreign_calls<'a>(block: &'a Block, out: &mut Vec<&'a ForeignCallSpec>) {
    for instruction in &block.instructions {
        if let Instruction::Let {
            value: Operation::ForeignCall { spec, .. },
            ..
        } = instruction
        {
            out.push(spec);
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        foreign_calls(then_, out);
        foreign_calls(else_, out);
    }
}

#[cfg(test)]
mod tests {
    use super::same_signature;

    #[test]
    fn signatures_compare_without_spacing_or_an_empty_row() {
        assert!(same_signature("String ->{} String", "String -> String"));
        assert!(same_signature("String ->{IO} String", "String -> String"));
        assert!(same_signature(
            "String ->{State} String",
            "String -> String"
        ));
        assert!(same_signature(
            "String ->{Alloc} String",
            "String -> String"
        ));
        assert!(same_signature("Unit ->{Prelude.IO} Int", "Unit -> Int"));
        assert!(same_signature("Int -> Int -> Int", "Int->Int ->  Int"));
        assert!(!same_signature("Int -> Int", "Int -> String"));
        assert!(!same_signature(
            "String ->{Async} String",
            "String -> String"
        ));
    }
}
