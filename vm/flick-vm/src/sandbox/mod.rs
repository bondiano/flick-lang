//! Capability sandboxing, resource limits, and bytecode/image verification for
//! `flick-vm`.

mod verify_cbor;
pub mod verify_image;

use std::{error, fmt};

use flick_core::ir::memory::{MemorySpan, Name, Program};

#[cfg(not(target_arch = "wasm32"))]
pub use flick_vm_core::sandbox::SystemWallClock;
pub use flick_vm_core::sandbox::capabilities;
pub use flick_vm_core::sandbox::limits;
pub use flick_vm_core::sandbox::{
    Capability, CapabilityDeniedError, CapabilitySet, LimitKind, MockWallClock, ResourceLimits,
    SandboxConfig, WallClock, WallDeadline, default_wall_clock, is_embed_host_module,
    required_capability_for_effect, required_capability_for_foreign_call,
    required_capability_for_host_primitive, required_capability_for_host_service,
};
pub(crate) use flick_vm_core::sandbox::{needed_capabilities, note_capabilities};
pub use flick_vm_engine::bytecode_fuzz;
pub use flick_vm_engine::verify_bytecode::{self, BytecodeVerifyError, verify_bytecode};
pub(crate) use verify_image::verify_image_contents;
pub use verify_image::{
    ImageVerifyError, MAX_CBOR_DEPTH, MAX_IMAGE_BYTES, verify_cbor_budget, verify_image,
    verify_image_bytes,
};

use flick_vm_core::sandbox as core_sandbox;

/// Checks static program capabilities against `granted`, returning [`SandboxError`].
pub fn check_program_capabilities(
    program: &Program,
    entries: Option<&[Name]>,
    granted: CapabilitySet,
) -> Result<(), SandboxError> {
    core_sandbox::check_program_capabilities(program, entries, granted).map_err(SandboxError::from)
}

/// Structured error raised when a sandbox policy or verifier rejects a program,
/// bytecode image, or VM image.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SandboxError {
    /// A linked or executed program required a capability not granted by the
    /// active [`CapabilitySet`].
    CapabilityDenied {
        capability: Capability,
        binding: String,
        span: Option<MemorySpan>,
    },
    /// Engine register bytecode failed structural verification.
    BytecodeVerification(BytecodeVerifyError),
    /// A `VmImage` failed structural or security verification.
    ImageVerification(ImageVerifyError),
}

impl SandboxError {
    /// Returns the source span associated with a capability denial, if known.
    #[must_use]
    pub const fn span(&self) -> Option<MemorySpan> {
        match self {
            Self::CapabilityDenied { span, .. } => *span,
            Self::BytecodeVerification(_) | Self::ImageVerification(_) => None,
        }
    }
}

impl fmt::Display for SandboxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CapabilityDenied {
                capability,
                binding,
                span: Some(span),
            } => write!(
                f,
                "capability `{capability}` denied for `{binding}` (file {}, bytes {}..{})",
                span.file, span.start, span.end
            ),
            Self::CapabilityDenied {
                capability,
                binding,
                span: None,
            } => write!(f, "capability `{capability}` denied for `{binding}`"),
            Self::BytecodeVerification(err) => write!(f, "bytecode verification failed: {err}"),
            Self::ImageVerification(err) => write!(f, "image verification failed: {err}"),
        }
    }
}

impl error::Error for SandboxError {
    fn source(&self) -> Option<&(dyn error::Error + 'static)> {
        match self {
            Self::CapabilityDenied { .. } => None,
            Self::BytecodeVerification(err) => Some(err),
            Self::ImageVerification(err) => Some(err),
        }
    }
}

impl From<CapabilityDeniedError> for SandboxError {
    fn from(err: CapabilityDeniedError) -> Self {
        Self::CapabilityDenied {
            capability: err.capability,
            binding: err.binding,
            span: err.span,
        }
    }
}

impl From<BytecodeVerifyError> for SandboxError {
    fn from(err: BytecodeVerifyError) -> Self {
        Self::BytecodeVerification(err)
    }
}

impl From<ImageVerifyError> for SandboxError {
    fn from(err: ImageVerifyError) -> Self {
        Self::ImageVerification(err)
    }
}
