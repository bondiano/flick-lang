//! Per-execution GPU ownership and resource tables. A driver request acquires
//! a ticket before it starts, so cancellation can always revoke it without
//! waiting for a GPU.
mod binding_values;
mod bindings;
#[cfg(test)]
mod command_frame_tests;
#[cfg(test)]
mod command_tests;
mod command_validate;
mod command_values;
mod commands;
mod dispatch;
#[cfg(feature = "window")]
pub(super) mod frame_pass;
mod native;
#[cfg(test)]
mod pipeline_host_tests;
#[cfg(test)]
mod pipeline_tests;
mod pipeline_validate;
mod pipeline_values;
mod pipelines;
mod readback;
#[cfg(test)]
mod resource_tests;
mod resources;
mod stats;
mod table;
#[cfg(test)]
mod tests;
mod transfers;
mod validate;
#[cfg(test)]
mod validate_tests;
mod values;
mod wait;

use std::collections::BTreeMap;
use std::panic::catch_unwind;
use std::sync::atomic::{AtomicI64, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock, Weak};
use std::thread;
use std::time::Instant;

#[cfg(test)]
use flick_core::ir::memory::HostServiceIntrinsic;
use flick_vm_core::{Error, Heap, Value};
#[cfg(test)]
use flick_vm_stdlib::{HostMode, VmHooks};
use flick_vm_stdlib::{HostWakeHub, HostWakeKey, SessionPluginBridge};

use super::error_map::handle_id;
use super::graphics_error;
pub(super) use dispatch::run;
pub(crate) use native::Gpu;
#[cfg(feature = "window")]
pub(crate) use native::RetainedGpuHandle;
#[cfg(test)]
use native::test_gpu_lock;
use table::DeviceResources;
#[cfg(test)]
use values::limits;
pub(super) use wait::prepare_wait;

const DEVICE: &str = "$vm_gpu_device";
const QUEUE: &str = "$vm_gpu_queue";
const MAX_DEVICE_BYTES: u64 = 1 << 30;
const MAX_SESSION_BYTES: u64 = 2 << 30;
const MAX_DEVICES: usize = 8;
const MAX_OPEN_WORKERS: usize = 16;

// Never recycle a generation, even across sessions or after a hot swap.
static NEXT_GENERATION: AtomicI64 = AtomicI64::new(1);
// A cancelled native driver call may outlive its VM.
static OPEN_WORKERS: AtomicUsize = AtomicUsize::new(0);

pub(super) fn next_handle_id() -> Result<i64, Failure> {
    NEXT_GENERATION
        .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
        .map_err(|_| Failure::new("OutOfMemory", "GPU handles exhausted"))
}

#[derive(Clone, Debug)]
pub(crate) struct Failure {
    pub(crate) reason: &'static str,
    pub(crate) message: String,
}

impl Failure {
    pub(crate) fn new(reason: &'static str, message: impl Into<String>) -> Self {
        Self {
            reason,
            message: message.into(),
        }
    }

    pub(super) fn closed() -> Self {
        Self::new("Closed", "stale or foreign graphics device")
    }
}

pub(super) fn render_failure(heap: &mut Heap, failure: Failure) -> Result<Value, Error> {
    let Failure { reason, message } = failure;
    graphics_error(heap, reason, &message)
}

pub(super) fn device_id(heap: &Heap, device: &Value) -> Result<i64, Error> {
    handle_id(heap, device, DEVICE)
}

type Request = OnceLock<Result<Gpu, Failure>>;

#[derive(Debug)]
struct Ticket {
    result: Arc<Request>,
    bytes: u64,
    resources: DeviceResources,
}

impl Ticket {
    const fn charged_bytes(&self) -> u64 {
        let allocated = self.resources.total_bytes();
        if allocated > self.bytes {
            allocated
        } else {
            self.bytes
        }
    }
}

// Do not retain a late device when the VM has already given up its ticket.
// Keep the reservation until the worker exits or submitted work completes.
#[derive(Debug)]
enum Retired {
    Opening(Weak<Request>),
    Submitted(Gpu),
}

#[derive(Debug)]
pub(super) struct Devices {
    live: BTreeMap<i64, Ticket>,
    retired: Vec<(u64, Retired)>,
    retired_staging: Vec<(u64, Gpu)>,
    max_device_bytes: u64,
    max_session_bytes: u64,
    stats: stats::GpuCounters,
    wake_hub: Option<Arc<HostWakeHub>>,
    plugin_bridge: Option<Arc<SessionPluginBridge>>,
}

impl Default for Devices {
    fn default() -> Self {
        Self::with_limits(MAX_DEVICE_BYTES, MAX_SESSION_BYTES)
    }
}

impl Devices {
    fn with_limits(max_device_bytes: u64, max_session_bytes: u64) -> Self {
        Self {
            live: BTreeMap::new(),
            retired: Vec::new(),
            retired_staging: Vec::new(),
            max_device_bytes,
            max_session_bytes,
            stats: stats::GpuCounters::default(),
            wake_hub: None,
            plugin_bridge: None,
        }
    }

    pub(super) fn set_wake_hub(&mut self, hub: Arc<HostWakeHub>) {
        self.wake_hub = Some(hub);
    }

    pub(super) fn set_plugin_bridge(&mut self, bridge: Arc<SessionPluginBridge>) {
        self.plugin_bridge = Some(bridge);
    }

    pub(super) fn is_device_settled(&self, id: i64) -> bool {
        self.live.get(&id).is_none_or(|t| t.result.get().is_some())
    }

    pub(super) fn pending_readback_deadline(&self, dev: i64, rb: i64) -> Option<Instant> {
        let entry = self.resources(dev)?.readbacks.get(&rb)?;
        entry.signal.get().is_none().then_some(entry.deadline)
    }
}

impl Drop for Devices {
    fn drop(&mut self) {
        for (&id, ticket) in &mut self.live {
            if let Some(bridge) = &self.plugin_bridge {
                bridge.remove_gpu_device(id);
            }
            let _ = ticket.resources.drain_on_close();
            if let Some(Ok(gpu)) = ticket.result.get() {
                gpu.retire();
            }
        }
    }
}

impl Devices {
    pub(super) fn enable_timestamps(&mut self) {
        self.stats.enable_timestamps();
    }

    pub(super) fn stats_snapshot(&self) -> Option<flick_vm_core::GpuRunStats> {
        let mut out = 0_usize;
        let mut peak = 0_usize;
        for t in self.live.values() {
            if let Some(Ok(gpu)) = t.result.get() {
                out += gpu.pending_count();
                peak = peak.max(gpu.peak_pending());
            }
        }
        for (_, r) in &self.retired {
            if let Retired::Submitted(gpu) = r {
                out += gpu.pending_count();
                peak = peak.max(gpu.peak_pending());
            }
        }
        self.stats.snapshot(self.live_handle_count(), out, peak)
    }

    pub(super) fn live_handle_count(&self) -> usize {
        self.live.len()
            + self
                .live
                .values()
                .map(|ticket| ticket.resources.live_handle_count())
                .sum::<usize>()
    }

    pub(super) fn active_resource_summaries(&self) -> Vec<(String, String, String)> {
        let mut out = Vec::new();
        for (id, ticket) in &self.live {
            out.push((
                format!("gpu#{id}"),
                "Vm.Graphics.Device".to_owned(),
                "a live graphics device and its queue cannot be serialized".to_owned(),
            ));
            ticket.resources.summarize(&mut out);
        }
        out
    }

    fn resources(&self, id: i64) -> Option<&DeviceResources> {
        self.live.get(&id).map(|ticket| &ticket.resources)
    }

    fn resources_mut(&mut self, id: i64) -> Option<&mut DeviceResources> {
        self.live.get_mut(&id).map(|ticket| &mut ticket.resources)
    }

    fn allocated_gpu_bytes(&self) -> u64 {
        self.live
            .values()
            .map(|ticket| ticket.resources.total_bytes())
            .chain(self.retired_staging.iter().map(|(bytes, _)| *bytes))
            .fold(0_u64, u64::saturating_add)
    }

    fn session_bytes(&self) -> u64 {
        self.live
            .values()
            .map(Ticket::charged_bytes)
            .chain(self.retired.iter().map(|(bytes, _)| *bytes))
            .chain(self.retired_staging.iter().map(|(bytes, _)| *bytes))
            .fold(0_u64, u64::saturating_add)
    }

    fn check_budget(&self, bytes: u64) -> Result<(), Failure> {
        let reserved = self.session_bytes();
        if self.live.len() + self.retired.len() >= MAX_DEVICES
            || bytes > self.max_session_bytes.saturating_sub(reserved)
        {
            return Err(Failure::new(
                "OutOfMemory",
                "graphics device budget exhausted",
            ));
        }
        Ok(())
    }

    pub(super) fn check_resource_allocation(
        &mut self,
        device_id: i64,
        add_bytes: u64,
    ) -> Result<(), Failure> {
        self.reap();
        let reserved = self.session_bytes();
        let ticket = self.live.get(&device_id).ok_or_else(Failure::closed)?;
        ticket.resources.check_handle_capacity()?;
        let new_device_bytes = ticket
            .resources
            .total_bytes()
            .checked_add(add_bytes)
            .ok_or_else(|| Failure::new("OutOfMemory", "device graphics memory overflow"))?;
        if new_device_bytes > self.max_device_bytes {
            return Err(Failure::new(
                "OutOfMemory",
                "device graphics memory budget exhausted",
            ));
        }
        let new_charged = ticket.bytes.max(new_device_bytes);
        let delta = new_charged.saturating_sub(ticket.charged_bytes());
        if delta > self.max_session_bytes.saturating_sub(reserved) {
            return Err(Failure::new(
                "OutOfMemory",
                "session graphics memory budget exhausted",
            ));
        }
        Ok(())
    }

    pub(super) fn retire_staging(&mut self, bytes: u64, gpu: &Gpu) {
        if bytes > 0 && gpu.outstanding() {
            self.retired_staging.push((bytes, gpu.clone()));
        }
    }

    pub(super) fn cancel_readback_id(&mut self, device_id: i64, rb_id: i64) {
        let retired = if let Some(ticket) = self.live.get_mut(&device_id) {
            if let Some(entry) = ticket.resources.remove_readback(rb_id) {
                let staging = entry.staging_bytes();
                ticket.resources.release_readback_entry(entry);
                if staging > 0
                    && let Some(Ok(gpu)) = ticket.result.get()
                    && gpu.outstanding()
                {
                    Some((staging, gpu.clone()))
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };
        if let Some((bytes, gpu)) = retired {
            self.retired_staging.push((bytes, gpu));
        }
        if let Some(hub) = &self.wake_hub {
            hub.notify(HostWakeKey::GpuReadback(device_id, rb_id));
        }
        self.reap();
    }

    fn insert(&mut self, result: Arc<Request>, bytes: u64) -> Result<i64, Failure> {
        self.check_budget(bytes)?;
        let id = next_handle_id()?;
        self.live.insert(
            id,
            Ticket {
                result,
                bytes,
                resources: DeviceResources::default(),
            },
        );
        if let Some(bridge) = &self.plugin_bridge {
            bridge.add_gpu_device(id);
        }
        Ok(id)
    }

    fn open(&mut self, limits: wgpu::Limits) -> Result<i64, Failure> {
        self.reap();
        let request = Arc::new(Request::new());
        let id = self.insert(request.clone(), limits.max_buffer_size)?;
        let worker = match Worker::reserve() {
            Ok(worker) => worker,
            Err(error) => {
                self.live.remove(&id);
                if let Some(bridge) = &self.plugin_bridge {
                    bridge.remove_gpu_device(id);
                }
                return Err(error);
            }
        };
        let timestamps = self.stats.timestamp_mode();
        let hub = self.wake_hub.clone();
        let spawned = thread::Builder::new()
            .name("flick-gpu-open".into())
            .spawn(move || {
                let _guard = worker;
                let result = catch_unwind(|| Gpu::open(id, hub.clone(), limits, timestamps))
                    .unwrap_or_else(|_| Err(Failure::new("Lost", "graphics driver stopped")));
                let _ = request.set(result);
                if let Some(hub) = hub {
                    hub.notify(HostWakeKey::GpuDevice(id));
                }
            });
        if let Err(why) = spawned {
            self.live.remove(&id);
            if let Some(bridge) = &self.plugin_bridge {
                bridge.remove_gpu_device(id);
            }
            return Err(Failure::new("Unavailable", why.to_string()));
        }
        Ok(id)
    }

    // A caller can catch the failure inside the owning scope and retry.
    // The later scope finalizer is harmless once we revoke the ticket.
    fn finish_open(&mut self, id: i64) -> Result<bool, Failure> {
        self.stats.record_ready_poll();
        let result = self.ready(id);
        if matches!(result, Ok(true))
            && let Some(Ok(gpu)) = self.live.get(&id).and_then(|t| t.result.get())
        {
            self.stats.record_adapter(gpu);
        }
        if result.is_err() {
            self.close(id);
        }
        result
    }

    fn ready(&self, id: i64) -> Result<bool, Failure> {
        let ticket = self.live.get(&id).ok_or_else(Failure::closed)?;
        if ticket.result.get().is_none() {
            return Ok(false);
        }
        self.get(id).map(|_| true)
    }

    pub(super) fn get(&self, id: i64) -> Result<&Gpu, Failure> {
        let ticket = self.live.get(&id).ok_or_else(Failure::closed)?;
        let gpu = ticket
            .result
            .get()
            .ok_or_else(|| Failure::new("Invalid", "graphics device is not ready"))?
            .as_ref()
            .map_err(Clone::clone)?;
        gpu.poll()?;
        Ok(gpu)
    }

    fn close(&mut self, id: i64) {
        if let Some(mut ticket) = self.live.remove(&id) {
            if let Some(bridge) = &self.plugin_bridge {
                bridge.remove_gpu_device(id);
            }
            let in_flight_staging = ticket.resources.drain_on_close();
            match ticket.result.get() {
                Some(Ok(gpu)) => {
                    self.stats.record_adapter(gpu);
                    self.stats.record_peak_outstanding(gpu.peak_pending());
                    self.stats.flush_device_timestamps(id, gpu);
                    gpu.retire();
                    if gpu.outstanding() {
                        self.retired.push((
                            ticket.bytes.max(in_flight_staging),
                            Retired::Submitted(gpu.clone()),
                        ));
                    }
                }
                Some(Err(_)) => {}
                None => self.retired.push((
                    ticket.bytes,
                    Retired::Opening(Arc::downgrade(&ticket.result)),
                )),
            }
        }
        if let Some(hub) = &self.wake_hub {
            hub.notify_device(id);
        }
        self.reap();
    }

    fn reap(&mut self) {
        self.retired.retain(|(_, state)| match state {
            Retired::Opening(request) => request.strong_count() > 0,
            Retired::Submitted(gpu) => gpu.outstanding(),
        });
        self.retired_staging.retain(|(_, gpu)| gpu.outstanding());
    }
}

struct Worker;

impl Worker {
    fn reserve() -> Result<Self, Failure> {
        OPEN_WORKERS
            .try_update(Ordering::AcqRel, Ordering::Acquire, |n| {
                (n < MAX_OPEN_WORKERS).then_some(n + 1)
            })
            .map_err(|_| Failure::new("OutOfMemory", "too many GPU requests in flight"))?;
        Ok(Self)
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        OPEN_WORKERS.fetch_sub(1, Ordering::AcqRel);
    }
}
