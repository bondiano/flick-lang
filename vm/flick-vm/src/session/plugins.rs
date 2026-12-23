//! Persistent `[package] vm-plugin` state owned by a [`VmSession`] so REPL and
//! `--attach` sessions keep one live plugin instance per session across reloads.

use std::collections::BTreeMap;
use std::sync::Arc;

use flick_core::iface::Interface;

use super::VmSession;
use super::hotswap_types::HotSwapError;
#[cfg(feature = "native-regions")]
use crate::engine::native::compile_prepared_with_hot;
use crate::engine::native::{Prepared as NativePrepared, compile_prepared};
use crate::engine::opcode::Prepared as BytecodePrepared;
use crate::image::BundledVmPlugin;
use crate::plugins::{Linked, PluginError, Plugins};

/// Live VM plugins loaded once per session and re-linked against the session's
/// accumulated memory-IR program whenever modules load or reload.
pub(crate) struct SessionVmPlugins {
    pub(crate) plugins: Arc<Plugins>,
    pub(crate) packages: Vec<(String, String)>,
    pub(crate) bundled: Vec<BundledVmPlugin>,
    pub(crate) linked: Option<Linked>,
}

fn plugin_of(error: &PluginError) -> Option<&str> {
    match error {
        PluginError::Unbound { plugin, .. } | PluginError::Signature { plugin, .. } => Some(plugin),
        _ => None,
    }
}

impl VmSession {
    /// Installs loaded VM plugins on this session (keeping one live component
    /// instance per plugin across reloads) and remembers their bundled bytes
    /// for `.fvm` image saves.
    pub fn install_vm_plugins(
        &mut self,
        plugins: Plugins,
        packages: Vec<(String, String)>,
        bundled: Vec<BundledVmPlugin>,
    ) {
        self.vm_plugins = Some(SessionVmPlugins {
            plugins: Arc::new(plugins),
            packages,
            bundled,
            linked: None,
        });
    }

    /// Re-links installed VM plugins against the session's current program and
    /// registered module declarations without re-instantiating any component.
    ///
    /// # Errors
    /// Returns an error message naming the owning package when a plugin binding
    /// cannot be linked against the installed plugins.
    pub fn relink_vm_plugins(&mut self) -> Result<(), String> {
        self.relink_vm_plugins_with(&[])
    }

    /// Re-links installed VM plugins against the session's current program
    /// plus `extra_interfaces` (used during staged hot-swap / project load
    /// before interfaces are committed) without re-instantiating any component.
    pub fn relink_vm_plugins_with(&mut self, extra_interfaces: &[Interface]) -> Result<(), String> {
        let Some(state) = self.vm_plugins.as_mut() else {
            return Ok(());
        };
        let mut by_name: BTreeMap<&str, &Interface> = BTreeMap::new();
        for (name, iface) in &self.modules {
            by_name.insert(name.as_str(), iface);
        }
        for (name, iface) in &self.module_declarations {
            by_name.insert(name.as_str(), iface);
        }
        for iface in extra_interfaces {
            by_name.insert(iface.module.as_str(), iface);
        }
        let interfaces: Vec<Interface> = by_name.into_values().cloned().collect();
        let linked = state
            .plugins
            .link_shared(self.program.program(), &interfaces)
            .map_err(|err| {
                let package = state
                    .packages
                    .iter()
                    .find(|(id, _)| plugin_of(&err) == Some(id.as_str()))
                    .map(|(_, pkg)| pkg.as_str());
                match package {
                    Some(pkg) => format!("package `{pkg}`: {err}"),
                    None => err.to_string(),
                }
            })?;
        self.persistent.plugins = Some(linked.as_invoker());
        state.linked = Some(linked);
        self.engine_cache.clear();
        self.native_cache.clear();
        Ok(())
    }

    pub(crate) fn linked_vm_plugins(&self) -> Option<&Linked> {
        self.vm_plugins.as_ref().and_then(|s| s.linked.as_ref())
    }

    pub(crate) fn bundled_vm_plugins(&self) -> &[BundledVmPlugin] {
        self.vm_plugins
            .as_ref()
            .map_or(&[], |s| s.bundled.as_slice())
    }

    #[cfg_attr(not(feature = "native-regions"), allow(clippy::unused_self))]
    pub(crate) fn compile_native_prepared(
        &self,
        bytecode: BytecodePrepared,
    ) -> Result<NativePrepared, HotSwapError> {
        #[cfg(feature = "native-regions")]
        if let Some(linked) = self.linked_vm_plugins() {
            return compile_prepared_with_hot(bytecode, &linked.plugins().hot())
                .map_err(|e| HotSwapError::InvalidIr(e.to_string()));
        }
        compile_prepared(bytecode).map_err(|e| HotSwapError::InvalidIr(e.to_string()))
    }
}
