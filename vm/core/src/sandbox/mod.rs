//! Lightweight capability sandboxing and host-owned resource limits shared
//! across all Flick VM tiers.

pub mod capabilities;
mod capabilities_host;
mod capabilities_scan;
pub mod limits;

use std::{error, fmt};

use flick_core::ir::memory::MemorySpan;

pub use capabilities::{
    Capability, CapabilitySet, ParseCapabilityError, check_program_capabilities,
    is_embed_host_module, missing_host_service_capability, required_capability_for_effect,
    required_capability_for_foreign_call, required_capability_for_host_primitive,
    required_capability_for_host_service, window_requires_graphics,
};
pub use capabilities_scan::visit_reachable_operations;
#[cfg(not(target_arch = "wasm32"))]
pub use limits::SystemWallClock;
pub use limits::{
    LimitKind, MockWallClock, ResourceLimits, SandboxConfig, WallClock, WallDeadline,
    default_wall_clock,
};

/// Maximum executable native-region code arena size (64 MiB).
pub const NATIVE_REGION_ARENA_LIMIT: usize = 64 * 1024 * 1024;

/// Error returned when static program capability scanning encounters an
/// operation not granted by the active [`CapabilitySet`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapabilityDeniedError {
    pub capability: Capability,
    pub binding: String,
    pub span: Option<MemorySpan>,
}

impl fmt::Display for CapabilityDeniedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.span {
            Some(span) => write!(
                f,
                "capability `{}` denied for `{}` (file {}, bytes {}..{})",
                self.capability, self.binding, span.file, span.start, span.end
            ),
            None => write!(
                f,
                "capability `{}` denied for `{}`",
                self.capability, self.binding
            ),
        }
    }
}

impl error::Error for CapabilityDeniedError {}
