//! Capability-gated host service bridge exposed to `flick:vm-plugin@0.2.0`
//! Wasm components during a VM run.

use std::fmt;

use crate::plugins_abi::HostBound;
use crate::sandbox::Capability;

/// Required at both component link time and execution time. An embedding
/// may reuse linked plugins with a more restrictive execution sandbox.
pub const DOCUMENT_CAPABILITIES: [Capability; 4] = [
    Capability::Window,
    Capability::Input,
    Capability::Graphics,
    Capability::Process,
];

/// Physical dimensions of a native host window in pixels.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PluginWindowSize {
    pub width: u32,
    pub height: u32,
}

/// One keyboard, pointer, or window lifecycle event delivered from a host
/// window to a VM plugin importing `flick:vm-plugin/host-input@0.2.0`.
#[derive(Debug, Clone, PartialEq)]
pub enum PluginInputEvent {
    KeyDown {
        key: String,
        repeat: bool,
    },
    KeyUp(String),
    PointerMove {
        x: f64,
        y: f64,
    },
    PointerDown(String),
    PointerUp(String),
    Resized {
        width: u32,
        height: u32,
    },
    ScaleChanged(f64),
    CloseRequested,
    Redraw,
    Overflow {
        keys: Vec<String>,
        buttons: Vec<String>,
    },
}

/// Window-specific bridge registered by `flick-vm-host` (or a headless test
/// double) while a native window is open in the VM session.
pub trait PluginWindowBridge: fmt::Debug + HostBound {
    fn window_id(&self) -> i64;
    fn is_ready(&self) -> Result<bool, String>;
    fn size(&self) -> Result<PluginWindowSize, String>;
    fn surface_format(&self) -> Result<Option<String>, String>;
    fn request_redraw(&self) -> Result<(), String>;
    fn poll_input_event(&self) -> Result<Option<PluginInputEvent>, String>;
}

/// Active VM session bridge backing the capability-gated host imports of
/// `flick:vm-plugin@0.2.0` (`host-clock`, `host-tasks`, `host-window`,
/// `host-input`, `host-graphics`).
pub trait PluginHostBridge: fmt::Debug + HostBound {
    fn monotonic_nanos(&self) -> u64;
    fn wall_millis(&self) -> i64;

    fn alloc_task_key(&self) -> u64;
    fn wake_task_key(&self, key: u64);
    fn task_key_version(&self, key: u64) -> u64;
    fn park_on_task_key(
        &self,
        key: u64,
        seen_version: u64,
        deadline_ns: Option<u64>,
    ) -> Option<u64>;
    fn park_until(&self, deadline_ns: u64) -> u64;
    fn cancel_task_wait(&self, task_id: u64);

    fn allows_native_documents(&self) -> bool {
        false
    }

    fn active_window(&self) -> Option<i64> {
        None
    }

    fn window_is_ready(&self, _window_id: i64) -> Result<bool, String> {
        Err("no active window in this VM session".to_owned())
    }

    fn window_size(&self, _window_id: i64) -> Result<PluginWindowSize, String> {
        Err("no active window in this VM session".to_owned())
    }

    fn window_surface_format(&self, _window_id: i64) -> Result<Option<String>, String> {
        Err("no active window in this VM session".to_owned())
    }

    fn window_request_redraw(&self, _window_id: i64) -> Result<(), String> {
        Err("no active window in this VM session".to_owned())
    }

    fn window_ready_version(&self, _window_id: i64) -> u64 {
        0
    }

    fn park_until_window_ready(
        &self,
        _window_id: i64,
        _seen_version: u64,
        _deadline_ns: Option<u64>,
    ) -> Option<u64> {
        None
    }

    fn poll_input_event(&self, _window_id: i64) -> Result<Option<PluginInputEvent>, String> {
        Err("no active window in this VM session".to_owned())
    }

    fn input_version(&self, _window_id: i64) -> u64 {
        0
    }

    fn park_until_input(
        &self,
        _window_id: i64,
        _seen_version: u64,
        _deadline_ns: Option<u64>,
    ) -> Option<u64> {
        None
    }

    fn active_gpu_devices(&self) -> Vec<i64> {
        Vec::new()
    }

    fn gpu_submission_version(&self, _device_id: i64, _seq: u64) -> u64 {
        0
    }

    fn park_until_gpu_submission(
        &self,
        _device_id: i64,
        _seq: u64,
        _seen_version: u64,
        _deadline_ns: Option<u64>,
    ) -> Option<u64> {
        None
    }
}
