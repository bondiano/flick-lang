//! Opaque handle wrappers, atomic live-handle tracking, C-string helpers, and
//! error-to-status mapping.

use std::ffi::{CStr, CString, c_char};
use std::mem;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use flick_vm::embed::{EmbedError, EmbedValue, EmbeddedVm, ExportedFunction};
use flick_vm::sandbox::{LimitKind, SandboxConfig};

use crate::FlickStatus;

pub(crate) static GLOBAL_LIVE_HANDLES: AtomicUsize = AtomicUsize::new(0);

/// Opaque configuration handle (`flick_config_t`).
pub struct FlickConfig {
    pub(crate) inner: SandboxConfig,
}

impl FlickConfig {
    pub(crate) fn new() -> Self {
        GLOBAL_LIVE_HANDLES.fetch_add(1, Ordering::AcqRel);
        Self {
            inner: SandboxConfig::untrusted(),
        }
    }
}

impl Drop for FlickConfig {
    fn drop(&mut self) {
        GLOBAL_LIVE_HANDLES.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Opaque embedded VM handle (`flick_vm_t`).
pub struct FlickVm {
    pub(crate) inner: EmbeddedVm,
    pub(crate) last_error: CString,
    pub(crate) child_handles: Arc<AtomicUsize>,
}

impl FlickVm {
    pub(crate) fn new(config: SandboxConfig) -> Self {
        GLOBAL_LIVE_HANDLES.fetch_add(1, Ordering::AcqRel);
        Self {
            inner: EmbeddedVm::new(config),
            last_error: CString::default(),
            child_handles: Arc::new(AtomicUsize::new(0)),
        }
    }

    pub(crate) fn clear_error(&mut self) {
        self.last_error = CString::default();
    }

    pub(crate) fn set_error(&mut self, msg: impl AsRef<str>) {
        self.last_error = c_string_lossy(msg.as_ref());
    }

    pub(crate) fn record_embed_error(&mut self, err: &EmbedError) -> FlickStatus {
        self.set_error(err.to_string());
        embed_error_to_status(err)
    }
}

impl Drop for FlickVm {
    fn drop(&mut self) {
        GLOBAL_LIVE_HANDLES.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Opaque exported function handle (`flick_fn_t`).
pub struct FlickFn {
    pub(crate) export: ExportedFunction,
    pub(crate) type_cstr: CString,
    vm_handles: Arc<AtomicUsize>,
}

impl FlickFn {
    pub(crate) fn new(export: ExportedFunction, vm_handles: Arc<AtomicUsize>) -> Self {
        let type_cstr = c_string_lossy(&export.display_type);
        GLOBAL_LIVE_HANDLES.fetch_add(1, Ordering::AcqRel);
        vm_handles.fetch_add(1, Ordering::AcqRel);
        Self {
            export,
            type_cstr,
            vm_handles,
        }
    }
}

impl Drop for FlickFn {
    fn drop(&mut self) {
        self.vm_handles.fetch_sub(1, Ordering::AcqRel);
        GLOBAL_LIVE_HANDLES.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Opaque embedder value handle (`flick_val_t`).
pub struct FlickVal {
    pub(crate) value: EmbedValue,
    /// NUL-terminated copy for `flick_val_as_string` / `flick_val_variant_tag`.
    pub(crate) text_nul: Vec<u8>,
    tracked: bool,
    vm_handles: Option<Arc<AtomicUsize>>,
}

impl FlickVal {
    pub(crate) fn owned(value: EmbedValue, vm_handles: Option<Arc<AtomicUsize>>) -> Self {
        let text_nul = build_text_nul(&value);
        GLOBAL_LIVE_HANDLES.fetch_add(1, Ordering::AcqRel);
        if let Some(counter) = &vm_handles {
            counter.fetch_add(1, Ordering::AcqRel);
        }
        Self {
            value,
            text_nul,
            tracked: true,
            vm_handles,
        }
    }

    /// Creates a stack-local borrowed view for host-callback `argv` elements.
    /// Does not modify live-handle counters and must never be freed by callers.
    pub(crate) fn borrowed(value: EmbedValue) -> Self {
        let text_nul = build_text_nul(&value);
        Self {
            value,
            text_nul,
            tracked: false,
            vm_handles: None,
        }
    }

    pub(crate) fn into_owned_box(
        value: EmbedValue,
        vm_handles: Option<Arc<AtomicUsize>>,
    ) -> *mut Self {
        Box::into_raw(Box::new(Self::owned(value, vm_handles)))
    }

    pub(crate) fn take_value(&mut self) -> EmbedValue {
        mem::replace(&mut self.value, EmbedValue::Unit)
    }
}

impl Drop for FlickVal {
    fn drop(&mut self) {
        if self.tracked {
            if let Some(counter) = &self.vm_handles {
                counter.fetch_sub(1, Ordering::AcqRel);
            }
            GLOBAL_LIVE_HANDLES.fetch_sub(1, Ordering::AcqRel);
        }
    }
}

fn build_text_nul(value: &EmbedValue) -> Vec<u8> {
    match value {
        EmbedValue::String(s) | EmbedValue::Variant { tag: s, .. } => {
            let mut bytes = Vec::with_capacity(s.len() + 1);
            bytes.extend_from_slice(s.as_bytes());
            bytes.push(0);
            bytes
        }
        _ => Vec::new(),
    }
}

pub(crate) fn c_string_lossy(text: &str) -> CString {
    CString::new(text).unwrap_or_else(|_| {
        let sanitized: Vec<u8> = text
            .as_bytes()
            .iter()
            .map(|&b| if b == 0 { b'?' } else { b })
            .collect();
        CString::new(sanitized).unwrap_or_default()
    })
}

/// Reads a NUL-terminated UTF-8 C string pointer.
///
/// # Safety
/// If `ptr` is non-null, it must point to a valid NUL-terminated byte sequence
/// readable for the duration of the call.
pub(crate) unsafe fn read_c_str<'a>(ptr: *const c_char) -> Result<&'a str, FlickStatus> {
    if ptr.is_null() {
        return Err(FlickStatus::ErrInvalidArg);
    }
    // SAFETY: Caller guarantees `ptr` is non-null and NUL-terminated.
    let cstr = unsafe { CStr::from_ptr(ptr) };
    cstr.to_str().map_err(|_| FlickStatus::ErrInvalidArg)
}

pub(crate) const fn limit_kind_to_status(kind: LimitKind) -> FlickStatus {
    match kind {
        LimitKind::Fuel => FlickStatus::ErrLimitFuel,
        LimitKind::HeapMemory => FlickStatus::ErrLimitHeap,
        LimitKind::WallTime => FlickStatus::ErrLimitWallTime,
        LimitKind::StackDepth => FlickStatus::ErrLimitStack,
    }
}

pub(crate) const fn embed_error_to_status(err: &EmbedError) -> FlickStatus {
    match err {
        EmbedError::Image(_) | EmbedError::Io(_) => FlickStatus::ErrImage,
        EmbedError::Sandbox(_) | EmbedError::CapabilityDenied { .. } => {
            FlickStatus::ErrCapabilityDenied
        }
        EmbedError::LimitExceeded(kind) => limit_kind_to_status(*kind),
        EmbedError::MissingExport { .. } | EmbedError::NotAFunction { .. } => {
            FlickStatus::ErrMissingExport
        }
        EmbedError::SignatureMismatch { .. } => FlickStatus::ErrSignatureMismatch,
        EmbedError::UnboundHostFunction { .. }
        | EmbedError::MissingService { .. }
        | EmbedError::IncompleteService { .. }
        | EmbedError::UnknownHostTask(_)
        | EmbedError::StaleLease => FlickStatus::ErrInvalidArg,
        EmbedError::ArityMismatch { .. } | EmbedError::TypeMismatch { .. } => {
            FlickStatus::ErrTypeMismatch
        }
        EmbedError::HostError(_) | EmbedError::Vm(_) => FlickStatus::ErrInternal,
    }
}
