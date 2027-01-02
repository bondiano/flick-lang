//! [`EmbeddedVm`]: lifecycle, image loading, host registration, and export lookup.

use std::path::Path;
use std::{fs, io};

use flick_core::iface::Namespace;
use flick_core::ir::memory::Name;
use flick_core::types::{Type, show_type};

use super::device::{MEMORY, Manifest};
use super::error::{
    CallHandle, EmbedError, ExportedFunction, HostCallContext, HostCallOutcome, HostTaskId,
};
use super::host::HostRegistry;
use super::signature::{collect_image_host_bindings, decompose_function_type};
use super::value::EmbedValue;
use crate::image::{HeapInventory, LoadReport, VmImage};
use crate::memory_log::MemoryLog;
use crate::quickbin::VmExecTier;
use crate::reference::{HostMode, SuspendedSessionEval, list_pending_embed_host_tasks};
use crate::sandbox::{CapabilitySet, ResourceLimits, SandboxConfig, verify_image_bytes};
use crate::session::VmSession;
use flick_vm_core::StorageBytes;

pub(super) struct ActiveEmbedCall {
    #[expect(dead_code, reason = "retained for call handle identity tracking")]
    pub(super) handle: CallHandle,
    pub(super) suspended: Option<Box<SuspendedSessionEval>>,
    #[expect(dead_code, reason = "retained for post-call type inspection")]
    pub(super) return_type: Type,
}

/// Safe Rust embedding handle wrapping a sandboxed [`VmSession`], registered
/// host callbacks, and a host-owned non-blocking fiber scheduler.
pub struct EmbeddedVm {
    pub(super) session: VmSession,
    pub(super) host_registry: HostRegistry,
    // Qualified entry whose static graph checks passed for this VM. Invalidate
    // before changing the linked program, sandbox or available host bindings.
    pub(super) checked_entry: Option<Name>,
    pub(super) active_call: Option<ActiveEmbedCall>,
    pub(super) next_call_id: u64,
    pub(super) last_stdout: String,
    pub(super) last_stderr: String,
}

impl EmbeddedVm {
    /// Creates a new embedded VM governed by `sandbox`.
    #[must_use]
    pub fn new(sandbox: SandboxConfig) -> Self {
        Self::with_host_mode(HostMode::LiveOs, sandbox)
    }

    /// Creates a new embedded VM with an explicit [`HostMode`] and [`SandboxConfig`].
    #[must_use]
    pub fn with_host_mode(host_mode: HostMode, sandbox: SandboxConfig) -> Self {
        Self {
            session: VmSession::with_sandbox(host_mode, sandbox),
            host_registry: HostRegistry::new(),
            checked_entry: None,
            active_call: None,
            next_call_id: 1,
            last_stdout: String::new(),
            last_stderr: String::new(),
        }
    }

    /// Returns the active [`SandboxConfig`].
    #[must_use]
    pub const fn sandbox(&self) -> &SandboxConfig {
        self.session.sandbox()
    }

    /// Replaces the active [`SandboxConfig`] for subsequent loads and calls.
    pub fn set_sandbox(&mut self, sandbox: SandboxConfig) {
        self.checked_entry = None;
        self.session.set_sandbox(sandbox);
    }

    /// Returns the granted [`CapabilitySet`].
    #[must_use]
    pub const fn capabilities(&self) -> CapabilitySet {
        self.session.capabilities()
    }

    /// Returns the active [`ResourceLimits`].
    #[must_use]
    pub const fn limits(&self) -> &ResourceLimits {
        self.session.limits()
    }

    /// Returns the currently live counted-heap byte usage.
    #[must_use]
    pub const fn heap_live_bytes(&self) -> usize {
        self.session.heap_live_bytes()
    }

    /// The most each part of this VM's storage took since it was made, which
    /// the sandbox's `heap_bytes` does not count.
    #[must_use]
    pub fn storage(&self) -> StorageBytes {
        self.session.storage()
    }

    /// What this VM took so far, for `flick build --memory-report`: `path` is
    /// the built file it runs.
    ///
    /// # Errors
    /// When the file cannot be read.
    pub fn memory_log(&self, path: &Path) -> io::Result<MemoryLog> {
        let allocations = self.session.heap.stats().allocations;
        // calls of an embedder run on Reference
        MemoryLog::new(path, VmExecTier::Reference, self.storage(), allocations)
    }

    /// Returns the per-drop work budget configured on this VM (`None` = eager).
    #[must_use]
    pub const fn drop_budget(&self) -> Option<usize> {
        self.session.drop_budget()
    }

    /// Configures a bounded per-drop work budget so large cascades defer work
    /// to [`Self::drain_drops`] between frames.
    pub const fn set_drop_budget(&mut self, budget: Option<usize>) {
        self.session.set_drop_budget(budget);
    }

    /// Returns the number of queued deferred drop items waiting to be drained.
    #[must_use]
    pub const fn pending_drop_count(&self) -> usize {
        self.session.pending_drop_count()
    }

    /// Drains up to `budget` queued deferred drop items (frame-boundary hook).
    pub fn drain_drops(&mut self, budget: usize) -> Result<usize, EmbedError> {
        self.session
            .drain_drops(budget)
            .map_err(|err| EmbedError::Vm(err.to_string()))
    }

    /// Returns stdout captured during the most recent completed call.
    #[must_use]
    pub fn last_stdout(&self) -> &str {
        &self.last_stdout
    }

    /// Returns stderr captured during the most recent completed call.
    #[must_use]
    pub fn last_stderr(&self) -> &str {
        &self.last_stderr
    }

    /// Returns `true` while a cooperative call started by [`Self::start_call`] is active.
    #[must_use]
    pub const fn has_active_call(&self) -> bool {
        self.active_call.is_some()
    }

    /// Returns all currently parked [`HostTaskId`]s in deterministic ascending order.
    #[must_use]
    pub fn pending_host_tasks(&self) -> Vec<HostTaskId> {
        self.active_call
            .as_ref()
            .and_then(|c| c.suspended.as_deref())
            .map_or_default(list_pending_embed_host_tasks)
            .into_iter()
            .map(HostTaskId::new)
            .collect()
    }

    /// Registers a synchronous or suspending host callback for
    /// `foreign … from "<from>" "<name>"`.
    ///
    /// If an image declaring `(from, name)` is already loaded, validates
    /// `signature` against the image's closed Flick type before mutating the
    /// registry.
    pub fn register_host_fn<F>(
        &mut self,
        from: impl Into<String>,
        name: impl Into<String>,
        signature: impl Into<String>,
        callback: F,
    ) -> Result<(), EmbedError>
    where
        F: FnMut(&mut HostCallContext<'_>, &[EmbedValue]) -> Result<HostCallOutcome, String>
            + 'static,
    {
        self.checked_entry = None;
        self.host_registry
            .register(from.into(), name.into(), signature.into(), callback)
    }

    /// Calls `listener` when a program gives up waiting for a host task, before
    /// the program goes on: a device that works for the task has to stop, as
    /// the program may now give its memory back. An answer to that task fails
    /// with [`EmbedError::UnknownHostTask`].
    pub fn on_host_task_cancelled(&mut self, listener: impl FnMut(HostTaskId) + 'static) {
        self.host_registry.on_cancel = Some(Box::new(listener));
    }

    /// Lets programs call the services of `manifest` and no others. Fails when
    /// a function of one of them is not registered or has another type, and
    /// then changes nothing. The VM itself answers for the memory.
    pub fn set_manifest(&mut self, manifest: Manifest) -> Result<(), EmbedError> {
        if self.active_call.is_some() {
            return Err(EmbedError::HostError(
                "cannot set a manifest while a call is in progress".to_owned(),
            ));
        }
        let mut services = manifest.services;
        services.retain(|service| *service != MEMORY);
        self.host_registry.check_registered(&services)?;
        if let Some(memory) = manifest.memory {
            for &(name, signature) in MEMORY.functions {
                let memory = memory.clone();
                self.register_host_fn(MEMORY.namespace, name, signature, move |_, args| {
                    memory.call(name, args).map(Into::into)
                })?;
            }
            services.push(MEMORY);
        }
        self.checked_entry = None;
        self.host_registry.offer(&services);
        Ok(())
    }

    /// Verifies, validates host-binding signatures, and links `image` into this VM.
    pub fn load_image(&mut self, image: &VmImage) -> Result<LoadReport, EmbedError> {
        self.load(image, None)
    }

    /// [`Self::load_image`] for the export `entry`: the capabilities checked
    /// are those `entry` reaches, not those of the image's `main`.
    pub fn load_image_for_entry(
        &mut self,
        image: &VmImage,
        entry: &Name,
    ) -> Result<LoadReport, EmbedError> {
        self.load(image, Some(entry))
    }

    fn load(&mut self, image: &VmImage, entry: Option<&Name>) -> Result<LoadReport, EmbedError> {
        if self.active_call.is_some() {
            return Err(EmbedError::HostError(
                "cannot load an image while a call is in progress".to_owned(),
            ));
        }
        let host_bindings = collect_image_host_bindings(image, &self.session.modules);
        self.host_registry.validate_image_bindings(&host_bindings)?;
        self.checked_entry = None;
        let report = match entry {
            Some(entry) => self.session.load_image_for_entry(image, entry),
            None => self.session.load_image(image),
        }
        .map_err(EmbedError::from)?;
        self.host_registry.add_required_bindings(host_bindings);
        Ok(report)
    }

    /// Verifies, decodes, and links raw `.fvm` image bytes into this VM.
    pub fn load_image_bytes(&mut self, bytes: &[u8]) -> Result<LoadReport, EmbedError> {
        let image = verify_image_bytes(bytes).map_err(EmbedError::from)?;
        self.load_image(&image)
    }

    /// Reads, verifies, decodes, and links a `.fvm` image file from disk.
    pub fn load_image_file(&mut self, path: impl AsRef<Path>) -> Result<LoadReport, EmbedError> {
        let path_ref = path.as_ref();
        let bytes = fs::read(path_ref)
            .map_err(|err| EmbedError::Io(format!("{}: {err}", path_ref.display())))?;
        self.load_image_bytes(&bytes)
    }

    /// Looks up an exported callable function or `Eff` task by module and name.
    pub fn lookup_export(&self, module: &str, name: &str) -> Result<ExportedFunction, EmbedError> {
        let Some(iface) = self.session.module_interface(module) else {
            return Err(EmbedError::MissingExport {
                module: module.to_owned(),
                name: name.to_owned(),
            });
        };
        let Some(export) = iface.find(Namespace::Value, name) else {
            return Err(EmbedError::MissingExport {
                module: module.to_owned(),
                name: name.to_owned(),
            });
        };
        let global_name = Name::new(module, name);
        if !self
            .session
            .program
            .program()
            .globals
            .iter()
            .any(|g| g.name == global_name)
        {
            return Err(EmbedError::MissingExport {
                module: module.to_owned(),
                name: name.to_owned(),
            });
        }
        let Some(scheme) = export.scheme.as_ref() else {
            return Err(EmbedError::NotAFunction {
                module: module.to_owned(),
                name: name.to_owned(),
                actual: "<untyped>".to_owned(),
            });
        };
        let display_type = show_type(scheme);
        let Some(sig) = decompose_function_type(scheme, &self.session.modules) else {
            return Err(EmbedError::NotAFunction {
                module: module.to_owned(),
                name: name.to_owned(),
                actual: display_type,
            });
        };
        if sig.has_constraints {
            return Err(EmbedError::NotAFunction {
                module: module.to_owned(),
                name: name.to_owned(),
                actual: format!("{display_type} (constrained class export)"),
            });
        }
        Ok(ExportedFunction {
            module: module.to_owned(),
            name: name.to_owned(),
            scheme: scheme.clone(),
            display_type,
            params: sig.params,
            return_type: sig.return_type,
            returns_eff: sig.returns_eff,
        })
    }

    /// The live heap slots of this VM, by module.
    #[must_use]
    pub fn heap_inventory(&self) -> HeapInventory {
        self.session.heap_inventory()
    }

    /// Abandons any active call, releases all persistent heap roots, and
    /// verifies zero leaked heap slots.
    pub fn shutdown(&mut self) -> Result<(), EmbedError> {
        self.checked_entry = None;
        let abandon_res = self.abandon_call();
        let session_res = self.session.shutdown().map_err(EmbedError::Vm);
        abandon_res.and(session_res)
    }
}

impl Drop for EmbeddedVm {
    fn drop(&mut self) {
        let _ = self.shutdown();
    }
}
