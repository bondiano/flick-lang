//! Live VM session bridge implementing [`PluginHostBridge`] over
//! [`HostWakeHub`], session clocks, active native window handles, and GPU
//! device lists.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use flick_vm_core::plugins_host::DOCUMENT_CAPABILITIES;
use flick_vm_core::sandbox::CapabilitySet;
use flick_vm_core::{PluginHostBridge, PluginInputEvent, PluginWindowBridge, PluginWindowSize};

use super::wake::{HostWaitAction, HostWakeHub, HostWakeKey};
use super::{HostMode, MILLIS};

/// Thread-safe bridge owned by [`super::HostServices`] and bound to linked
/// `flick:vm-plugin@0.2.0` components while a VM session runs.
#[derive(Debug)]
pub struct SessionPluginBridge {
    wake_hub: Arc<HostWakeHub>,
    live_clock: AtomicBool,
    document_grants: AtomicBool,
    virtual_now_ns: AtomicU64,
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    monotonic_start: Instant,
    window: Mutex<Option<Arc<dyn PluginWindowBridge>>>,
    gpu_devices: Mutex<Vec<i64>>,
}

impl SessionPluginBridge {
    #[must_use]
    pub fn new(
        wake_hub: Arc<HostWakeHub>,
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))] monotonic_start: Instant,
    ) -> Self {
        Self {
            wake_hub,
            live_clock: AtomicBool::new(false),
            document_grants: AtomicBool::new(false),
            virtual_now_ns: AtomicU64::new(0),
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            monotonic_start,
            window: Mutex::new(None),
            gpu_devices: Mutex::new(Vec::new()),
        }
    }

    #[must_use]
    pub const fn wake_hub(&self) -> &Arc<HostWakeHub> {
        &self.wake_hub
    }

    /// Synchronizes the session's clock mode and latest virtual monotonic time.
    pub fn sync_clock(&self, mode: HostMode, virtual_now_ns: u64) {
        self.live_clock
            .store(mode == HostMode::LiveOs, Ordering::Relaxed);
        self.virtual_now_ns.store(virtual_now_ns, Ordering::Relaxed);
    }

    /// Apply this run's sandbox before handing the bridge to a component.
    pub fn set_document_grants(&self, capabilities: CapabilitySet) {
        self.document_grants.store(
            DOCUMENT_CAPABILITIES
                .iter()
                .all(|cap| capabilities.contains(*cap)),
            Ordering::Relaxed,
        );
    }

    /// Installs or replaces the active window bridge (called when a native
    /// window opens or in headless tests injecting synthetic window input).
    pub fn set_window(&self, window: Option<Arc<dyn PluginWindowBridge>>) {
        *self.window.lock().unwrap_or_else(PoisonError::into_inner) = window;
    }

    /// Clears the active window bridge only if its window ID matches `id`.
    pub fn clear_window_if(&self, id: i64) {
        let mut slot = self.window.lock().unwrap_or_else(PoisonError::into_inner);
        if slot.as_ref().is_some_and(|w| w.window_id() == id) {
            *slot = None;
        }
    }

    /// Records a newly opened GPU device handle ID.
    pub fn add_gpu_device(&self, id: i64) {
        let mut devices = self
            .gpu_devices
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if !devices.contains(&id) {
            devices.push(id);
        }
    }

    /// Removes a closed GPU device handle ID.
    pub fn remove_gpu_device(&self, id: i64) {
        self.gpu_devices
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .retain(|&existing| existing != id);
    }

    fn window_for(&self, window_id: i64) -> Result<Arc<dyn PluginWindowBridge>, String> {
        let guard = self.window.lock().unwrap_or_else(PoisonError::into_inner);
        match guard.as_ref() {
            Some(win) if win.window_id() == window_id => Ok(Arc::clone(win)),
            _ => Err(format!("window `{window_id}` is closed or unknown")),
        }
    }
}

impl PluginHostBridge for SessionPluginBridge {
    fn allows_native_documents(&self) -> bool {
        cfg!(all(feature = "native-host", not(target_arch = "wasm32")))
            && self.live_clock.load(Ordering::Relaxed)
            && self.document_grants.load(Ordering::Relaxed)
    }

    fn monotonic_nanos(&self) -> u64 {
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        if self.live_clock.load(Ordering::Relaxed) {
            return u64::try_from(self.monotonic_start.elapsed().as_nanos()).unwrap_or(u64::MAX);
        }
        self.virtual_now_ns.load(Ordering::Relaxed)
    }

    fn wall_millis(&self) -> i64 {
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        if self.live_clock.load(Ordering::Relaxed)
            && let Ok(dur) = SystemTime::now().duration_since(UNIX_EPOCH)
        {
            return i64::try_from(dur.as_millis()).unwrap_or(i64::MAX);
        }
        #[expect(
            clippy::cast_possible_truncation,
            reason = "MILLIS is exact integer 1_750_000_000_000"
        )]
        {
            MILLIS as i64
        }
    }

    fn alloc_task_key(&self) -> u64 {
        self.wake_hub.alloc_external_key()
    }

    fn wake_task_key(&self, key: u64) {
        self.wake_hub.notify(HostWakeKey::External(key));
    }

    fn task_key_version(&self, key: u64) -> u64 {
        self.wake_hub.version(HostWakeKey::External(key))
    }

    fn park_on_task_key(
        &self,
        key: u64,
        seen_version: u64,
        deadline_ns: Option<u64>,
    ) -> Option<u64> {
        match self.wake_hub.register_if_unchanged(
            HostWakeKey::External(key),
            seen_version,
            deadline_ns,
        ) {
            HostWaitAction::Ready => None,
            HostWaitAction::Park(id) => Some(id),
        }
    }

    fn park_until(&self, deadline_ns: u64) -> u64 {
        self.wake_hub.register_deadline(deadline_ns)
    }

    fn cancel_task_wait(&self, task_id: u64) {
        self.wake_hub.cancel(task_id);
    }

    fn active_window(&self) -> Option<i64> {
        self.window
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .map(|w| w.window_id())
    }

    fn window_is_ready(&self, window_id: i64) -> Result<bool, String> {
        self.window_for(window_id)?.is_ready()
    }

    fn window_size(&self, window_id: i64) -> Result<PluginWindowSize, String> {
        self.window_for(window_id)?.size()
    }

    fn window_surface_format(&self, window_id: i64) -> Result<Option<String>, String> {
        self.window_for(window_id)?.surface_format()
    }

    fn window_request_redraw(&self, window_id: i64) -> Result<(), String> {
        self.window_for(window_id)?.request_redraw()
    }

    fn window_ready_version(&self, window_id: i64) -> u64 {
        self.wake_hub.version(HostWakeKey::WindowReady(window_id))
    }

    fn park_until_window_ready(
        &self,
        window_id: i64,
        seen_version: u64,
        deadline_ns: Option<u64>,
    ) -> Option<u64> {
        match self.wake_hub.register_if_unchanged(
            HostWakeKey::WindowReady(window_id),
            seen_version,
            deadline_ns,
        ) {
            HostWaitAction::Ready => None,
            HostWaitAction::Park(id) => Some(id),
        }
    }

    fn poll_input_event(&self, window_id: i64) -> Result<Option<PluginInputEvent>, String> {
        self.window_for(window_id)?.poll_input_event()
    }

    fn input_version(&self, window_id: i64) -> u64 {
        self.wake_hub.version(HostWakeKey::WindowInput(window_id))
    }

    fn park_until_input(
        &self,
        window_id: i64,
        seen_version: u64,
        deadline_ns: Option<u64>,
    ) -> Option<u64> {
        match self.wake_hub.register_if_unchanged(
            HostWakeKey::WindowInput(window_id),
            seen_version,
            deadline_ns,
        ) {
            HostWaitAction::Ready => None,
            HostWaitAction::Park(id) => Some(id),
        }
    }

    fn active_gpu_devices(&self) -> Vec<i64> {
        self.gpu_devices
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    fn gpu_submission_version(&self, device_id: i64, seq: u64) -> u64 {
        self.wake_hub
            .version(HostWakeKey::GpuSubmission(device_id, seq))
    }

    fn park_until_gpu_submission(
        &self,
        device_id: i64,
        seq: u64,
        seen_version: u64,
        deadline_ns: Option<u64>,
    ) -> Option<u64> {
        match self.wake_hub.register_if_unchanged(
            HostWakeKey::GpuSubmission(device_id, seq),
            seen_version,
            deadline_ns,
        ) {
            HostWaitAction::Ready => None,
            HostWaitAction::Park(id) => Some(id),
        }
    }
}
