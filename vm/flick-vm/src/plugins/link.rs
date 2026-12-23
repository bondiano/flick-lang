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

use flick_vm_core::plugins_abi::{PluginCallOutcome, PluginInvoker, PluginPollOutcome};
use flick_vm_core::plugins_buffers::BufferHost;
use flick_vm_core::plugins_host::PluginHostBridge;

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

    pub(crate) fn call_async(
        &self,
        heap: &mut Heap,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[Value],
    ) -> Result<PluginCallOutcome<Value>, Error> {
        let loaded = self.loaded(plugin, name, intrinsic)?;
        let mut values = Vec::with_capacity(args.len());
        for arg in args {
            if let Err(err) = to_plugin(heap, arg, &*loaded.buffers, &mut values) {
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
        match self.invoke_loaded_async(loaded, plugin, name, intrinsic, &values)? {
            PluginCallOutcome::Ready(result) => {
                from_plugin(heap, result, &*loaded.buffers).map(PluginCallOutcome::Ready)
            }
            PluginCallOutcome::Suspend(task_id) => Ok(PluginCallOutcome::Suspend(task_id)),
        }
    }

    pub(crate) fn poll_task_value(
        &self,
        heap: &mut Heap,
        plugin: &str,
        name: &str,
        task_id: u64,
    ) -> Result<PluginPollOutcome<Value>, Error> {
        let loaded = self.loaded(plugin, name, false)?;
        match self.poll_loaded_task(loaded, plugin, name, task_id)? {
            PluginPollOutcome::Pending(next_id) => Ok(PluginPollOutcome::Pending(next_id)),
            PluginPollOutcome::Ready(result) => {
                from_plugin(heap, result, &*loaded.buffers).map(PluginPollOutcome::Ready)
            }
        }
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

    fn invoke_loaded_async(
        &self,
        loaded: &Loaded,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[PluginValue],
    ) -> Result<PluginCallOutcome<PluginValue>, Error> {
        loaded.buffers.release_discarded()?;
        self.0.boundary_calls.fetch_add(1, Ordering::Relaxed);
        let result = if intrinsic {
            loaded
                .host
                .invoke_intrinsic(name, args)
                .map(PluginCallOutcome::Ready)
        } else {
            loaded.host.invoke_host_function_async(name, args)
        };
        result.map_err(|reason| Error::Plugin(format!("`{plugin}`: `{name}` failed: {reason}")))
    }

    fn poll_loaded_task(
        &self,
        loaded: &Loaded,
        plugin: &str,
        name: &str,
        task_id: u64,
    ) -> Result<PluginPollOutcome<PluginValue>, Error> {
        loaded.buffers.release_discarded()?;
        self.0.boundary_calls.fetch_add(1, Ordering::Relaxed);
        loaded
            .host
            .poll_task(task_id)
            .map_err(|reason| Error::Plugin(format!("`{plugin}`: `{name}` failed: {reason}")))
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

    fn call_async(
        &self,
        heap: &mut Heap,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[Value],
    ) -> Result<PluginCallOutcome<Value>, Error> {
        Self::call_async(self, heap, plugin, name, intrinsic, args)
    }

    fn poll_task_value(
        &self,
        heap: &mut Heap,
        plugin: &str,
        name: &str,
        task_id: u64,
    ) -> Result<PluginPollOutcome<Value>, Error> {
        Self::poll_task_value(self, heap, plugin, name, task_id)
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

    fn invoke_async(
        &self,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[PluginValue],
    ) -> Result<PluginCallOutcome<PluginValue>, Error> {
        let loaded = self.loaded(plugin, name, intrinsic)?;
        self.invoke_loaded_async(loaded, plugin, name, intrinsic, args)
    }

    fn poll_task(
        &self,
        plugin: &str,
        name: &str,
        task_id: u64,
    ) -> Result<PluginPollOutcome<PluginValue>, Error> {
        let loaded = self.loaded(plugin, name, false)?;
        self.poll_loaded_task(loaded, plugin, name, task_id)
    }

    fn cancel_task(&self, plugin: &str, task_id: u64) {
        if let Some(loaded) = self.0.find(plugin) {
            loaded.host.cancel_task(task_id);
        }
    }

    fn bind_host_bridge(&self, bridge: Option<Arc<dyn PluginHostBridge>>) {
        for loaded in &self.0.loaded {
            loaded.host.bind_host_bridge(bridge.clone());
        }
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
        let allow_async = spec.mode != ForeignMode::Pure;
        if same_signature(&program, &declared.signature, allow_async) {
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
/// impurity rows (`->{}`, `->{Alloc}`, `->{State}`, `->{IO}`, and for host
/// functions `->{Async}` or comma-separated combinations) normalize to plain
/// arrows, as a host function's runtime impurity is not part of a plugin's
/// value ABI signature.
fn same_signature(program: &str, declared: &str, allow_async: bool) -> bool {
    normalize_signature(program, allow_async) == normalize_signature(declared, allow_async)
}

fn normalize_signature(sig: &str, allow_async: bool) -> String {
    let compact: String = sig.split_whitespace().collect();
    let bytes = compact.as_bytes();
    let mut out = String::with_capacity(compact.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"->{")
            && let Some(rel_end) = bytes[i + 3..].iter().position(|&b| b == b'}')
        {
            let row = &compact[i + 3..i + 3 + rel_end];
            if super::value_abi::is_allowed_effect_row(row, allow_async) {
                out.push_str("->");
                i += 4 + rel_end;
                continue;
            }
        }
        let ch = compact[i..].chars().next().expect("valid utf-8");
        out.push(ch);
        i += ch.len_utf8();
    }
    out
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
        assert!(same_signature(
            "String ->{} String",
            "String -> String",
            false
        ));
        assert!(same_signature(
            "String ->{IO} String",
            "String -> String",
            true
        ));
        assert!(same_signature(
            "String ->{State} String",
            "String -> String",
            true
        ));
        assert!(same_signature(
            "String ->{Alloc} String",
            "String -> String",
            true
        ));
        assert!(same_signature(
            "Unit ->{Prelude.IO} Int",
            "Unit -> Int",
            true
        ));
        assert!(same_signature(
            "Int -> Int -> Int",
            "Int->Int ->  Int",
            false
        ));
        assert!(!same_signature("Int -> Int", "Int -> String", true));
        // Host functions permit Async and combined IO/Async rows; pure intrinsics refuse Async.
        assert!(same_signature(
            "String ->{Async} String",
            "String -> String",
            true
        ));
        assert!(same_signature(
            "Int64 ->{IO, Async} String",
            "Int64 ->{Async} String",
            true
        ));
        assert!(!same_signature(
            "String ->{Async} String",
            "String -> String",
            false
        ));
        assert!(!same_signature(
            "String ->{CustomEffect} String",
            "String -> String",
            true
        ));
    }
}
