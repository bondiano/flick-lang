//! Runtime admission is independent of the sandbox. Image decoding only checks
//! the declared requirements against code, so a compiler can inspect an image
//! for a different distribution.

use std::slice;

use flick_core::ir::memory::Name;

use super::{ImageError, VmImage};
use crate::runtime::Runtime;
#[cfg(not(target_arch = "wasm32"))]
use crate::runtime::Service;
use crate::runtime::requirements::{MissingService, Requirement, requirements_with_codes};
use crate::session::VmSession;

impl VmImage {
    // With no entry, a library or a saved session makes all its globals available.
    // Include the root layer initialized by the main protocol and any live
    // closures whose code need no longer be reachable from an initializer.
    fn service_roots(&self, entry: Option<&Name>) -> Option<Vec<Name>> {
        self.entries_service_roots(entry.map(slice::from_ref))
    }

    fn entries_service_roots(&self, entries: Option<&[Name]>) -> Option<Vec<Name>> {
        entries.map(|entries| (entries.iter()).chain(self.root_layer()).cloned().collect())
    }

    /// The requirements of the declared entry (or exported program slice).
    /// References to separately saved modules are resolved on session load.
    #[must_use]
    pub fn requirements(&self) -> Vec<Requirement> {
        requirements_with_codes(
            self.program(),
            self.service_roots(self.entry()).as_deref(),
            &self.heap.referenced_codes(),
        )
    }

    /// Checks the entry actually being launched, including an entry override.
    pub fn check_runtime(&self, runtime: Runtime, entry: &Name) -> Result<(), MissingService> {
        runtime.check_with_codes(
            self.program(),
            self.service_roots(Some(entry)).as_deref(),
            &self.heap.referenced_codes(),
        )
    }

    /// The JS bridge is only available to live, unrestricted Reference runs.
    #[cfg(not(target_arch = "wasm32"))]
    #[must_use]
    pub fn needs_bridge(&self, entry: &Name) -> bool {
        requirements_with_codes(
            self.program(),
            self.service_roots(Some(entry)).as_deref(),
            &self.heap.referenced_codes(),
        )
        .iter()
        .any(|req| req.service == Service::HostBridge)
    }

    pub(super) fn check_compiled_runtime(&self, entry: &Name) -> Result<(), ImageError> {
        self.check_runtime(Runtime::compiled(), entry)
            .map_err(|err| ImageError::Vm(err.to_string()))
    }

    pub(super) fn check_linked_runtime(
        &self,
        session: &VmSession,
        entries: Option<&[Name]>,
    ) -> Result<(), ImageError> {
        session
            .runtime()
            .check_linked_with_codes(
                self.program(),
                session.program.program(),
                self.entries_service_roots(entries).as_deref(),
                &self.heap.referenced_codes(),
            )
            .map_err(|err| ImageError::Vm(err.to_string()))
    }
}
