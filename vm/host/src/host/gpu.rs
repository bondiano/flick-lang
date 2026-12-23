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

use flick_core::ir::memory::HostServiceIntrinsic;
use flick_vm_core::{Error, Heap, Value};
use flick_vm_stdlib::{HostMode, HostWakeHub, HostWakeKey, VmHooks};

use super::error_map::{handle_id, ok};
use super::graphics_error;
pub(crate) use native::Gpu;
#[cfg(feature = "window")]
pub(crate) use native::RetainedGpuHandle;
#[cfg(test)]
use native::test_gpu_lock;
use table::DeviceResources;
#[cfg(test)]
use values::limits;
use values::{CopyDirection, descriptor};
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
        }
    }

    pub(super) fn set_wake_hub(&mut self, hub: Arc<HostWakeHub>) {
        self.wake_hub = Some(hub);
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
        for ticket in self.live.values_mut() {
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

pub(super) fn run(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    if hooks.host_mode() == HostMode::Deterministic {
        if wait::is_destroy_op(op) {
            return Ok(Value::Unit);
        }
        return graphics_error(heap, "Unavailable", "deterministic host has no GPU");
    }
    let table = super::table_mut(hooks)
        .ok_or(Error::UnsupportedOperation("graphics host is unavailable"))?;
    let devices = &mut table.gpu;
    devices.stats.record_transition();
    #[cfg(feature = "window")]
    let window = table.window.as_ref();
    let result = dispatch(
        heap,
        devices,
        #[cfg(feature = "window")]
        window,
        op,
        args,
    );
    devices
        .stats
        .update_peaks(devices.live_handle_count(), devices.allocated_gpu_bytes());
    result
}

fn dispatch(
    heap: &mut Heap,
    devices: &mut Devices,
    #[cfg(feature = "window")] window: Option<&super::window::SessionWindow>,
    op: HostServiceIntrinsic,
    args: &[Value],
) -> Result<Value, Error> {
    use HostServiceIntrinsic as H;
    match op {
        H::GraphicsOpen => {
            let id = match descriptor(heap, &args[0]).and_then(|limits| devices.open(limits)) {
                Ok(id) => id,
                Err(error) => return render_failure(heap, error),
            };
            let result = heap
                .construct(DEVICE, vec![Value::Int64(id)])
                .and_then(|value| ok(heap, value));
            if result.is_err() {
                devices.close(id);
            }
            return result;
        }
        H::GraphicsBufferDestroy => return resources::destroy_buffer(heap, devices, &args[0]),
        H::GraphicsTextureDestroy => return resources::destroy_texture(heap, devices, &args[0]),
        H::GraphicsTextureViewDestroy => {
            return resources::destroy_texture_view(heap, devices, &args[0]);
        }
        H::GraphicsSamplerDestroy => return resources::destroy_sampler(heap, devices, &args[0]),
        H::GraphicsReadbackPoll => return readback::poll_readback(heap, devices, &args[0]),
        H::GraphicsReadbackCancel => return readback::cancel_readback(heap, devices, &args[0]),
        _ => {
            if let Some(res) = pipelines::try_run_destroy(heap, devices, op, &args[0]) {
                return res;
            }
            if let Some(res) = commands::try_run(
                heap,
                devices,
                #[cfg(feature = "window")]
                window,
                op,
                args,
            ) {
                return res;
            }
        }
    }
    let id = match device_id(heap, &args[0]) {
        Ok(id) => id,
        Err(error) if op == H::GraphicsClose => return Err(error),
        Err(_) => return graphics_error(heap, "Invalid", "expected a graphics device"),
    };
    match op {
        H::GraphicsClose => {
            devices.close(id);
            Ok(Value::Unit)
        }
        H::GraphicsReady => match devices.finish_open(id) {
            Ok(ready) => ok(heap, Value::Bool(ready)),
            Err(error) => render_failure(heap, error),
        },
        H::GraphicsInfo => match devices.get(id) {
            Ok(gpu) => {
                let value = stats::device_info_value(heap, gpu)?;
                ok(heap, value)
            }
            Err(error) => render_failure(heap, error),
        },
        H::GraphicsQueue => match devices.get(id) {
            Ok(_) => {
                let value = heap.construct(QUEUE, vec![Value::Int64(id)])?;
                ok(heap, value)
            }
            Err(error) => render_failure(heap, error),
        },
        H::GraphicsBufferCreate => resources::create_buffer(heap, devices, id, &args[1]),
        H::GraphicsBufferWrite => transfers::write_buffer(heap, devices, id, args),
        H::GraphicsBufferCopy => transfers::copy_buffer(heap, devices, id, args),
        H::GraphicsBufferRead => readback::start_read_buffer(heap, devices, id, args),
        H::GraphicsTextureCreate => resources::create_texture(heap, devices, id, &args[1]),
        H::GraphicsTextureWrite => transfers::write_texture(heap, devices, id, args),
        H::GraphicsTextureRead => readback::start_read_texture(heap, devices, id, args),
        H::GraphicsBufferToTexture => {
            transfers::copy_buffer_texture(heap, devices, id, CopyDirection::BufferToTexture, args)
        }
        H::GraphicsTextureToBuffer => {
            transfers::copy_buffer_texture(heap, devices, id, CopyDirection::TextureToBuffer, args)
        }
        H::GraphicsTextureViewCreate => {
            resources::create_texture_view(heap, devices, id, &args[1], &args[2])
        }
        H::GraphicsSamplerCreate => resources::create_sampler(heap, devices, id, &args[1]),
        _ => pipelines::try_run_device_op(heap, devices, id, op, args)
            .unwrap_or(Err(Error::UnsupportedOperation("invalid GPU operation"))),
    }
}
