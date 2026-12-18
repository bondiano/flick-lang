//! Per-execution GPU ownership. A driver request acquires a ticket before
//! it starts, so cancellation can always revoke it without waiting for a GPU.
mod native;
#[cfg(test)]
mod tests;

use std::collections::BTreeMap;
use std::panic::catch_unwind;
use std::sync::atomic::{AtomicI64, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock, Weak};
use std::thread;

use flick_core::ir::Lit;
use flick_core::ir::memory::HostServiceIntrinsic;
use flick_vm_core::{Error, Heap, Value};
use flick_vm_stdlib::{HostMode, VmHooks};

use super::error_map::{expect_int, handle_id, ok, record_field, vec_to_string_list};
use super::graphics_error;
pub(crate) use native::Gpu;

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

    fn closed() -> Self {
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
}

// Do not retain a late device when the VM has already given up its ticket.
// Keep the reservation until the worker exits or submitted work completes.
#[derive(Debug)]
enum Retired {
    Opening(Weak<Request>),
    Submitted(Gpu),
}

#[derive(Debug, Default)]
pub(super) struct Devices {
    live: BTreeMap<i64, Ticket>,
    retired: Vec<(u64, Retired)>,
}

impl Drop for Devices {
    fn drop(&mut self) {
        for ticket in self.live.values() {
            if let Some(Ok(gpu)) = ticket.result.get() {
                gpu.retire();
            }
        }
    }
}

impl Devices {
    pub(super) fn live_handle_count(&self) -> usize {
        self.live.len()
    }

    pub(super) fn active_resource_summaries(&self) -> Vec<(String, String, String)> {
        self.live
            .keys()
            .map(|id| {
                (
                    format!("gpu#{id}"),
                    "Vm.Graphics.Device".to_owned(),
                    "a live graphics device and its queue cannot be serialized".to_owned(),
                )
            })
            .collect()
    }

    fn check_budget(&self, bytes: u64) -> Result<(), Failure> {
        let reserved = self
            .live
            .values()
            .map(|ticket| ticket.bytes)
            .chain(self.retired.iter().map(|(bytes, _)| *bytes))
            .sum::<u64>();
        if self.live.len() + self.retired.len() >= MAX_DEVICES
            || bytes > MAX_SESSION_BYTES - reserved
        {
            return Err(Failure::new(
                "OutOfMemory",
                "graphics device budget exhausted",
            ));
        }
        Ok(())
    }

    fn insert(&mut self, result: Arc<Request>, bytes: u64) -> Result<i64, Failure> {
        self.check_budget(bytes)?;
        let id = NEXT_GENERATION
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
            .map_err(|_| Failure::new("OutOfMemory", "GPU handles exhausted"))?;
        self.live.insert(id, Ticket { result, bytes });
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
        let spawned = thread::Builder::new()
            .name("flick-gpu-open".into())
            .spawn(move || {
                let _guard = worker;
                let result = catch_unwind(|| Gpu::open(limits))
                    .unwrap_or_else(|_| Err(Failure::new("Lost", "graphics driver stopped")));
                let _ = request.set(result);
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
        let result = self.ready(id);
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
        if let Some(ticket) = self.live.remove(&id) {
            match ticket.result.get() {
                Some(Ok(gpu)) => {
                    gpu.retire();
                    if gpu.outstanding() {
                        self.retired
                            .push((ticket.bytes, Retired::Submitted(gpu.clone())));
                    }
                }
                Some(Err(_)) => {}
                None => self.retired.push((
                    ticket.bytes,
                    Retired::Opening(Arc::downgrade(&ticket.result)),
                )),
            }
        }
        self.reap();
    }

    fn reap(&mut self) {
        self.retired.retain(|(_, state)| match state {
            Retired::Opening(request) => request.strong_count() > 0,
            Retired::Submitted(gpu) => gpu.outstanding(),
        });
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

fn limits(dimension: i32, bytes: i32) -> Result<wgpu::Limits, Failure> {
    if dimension < 0 || bytes < 0 {
        return Err(Failure::new(
            "Invalid",
            "graphics limits cannot be negative",
        ));
    }
    let mut limits = wgpu::Limits {
        max_texture_dimension_2d: wgpu::Limits::default().max_texture_dimension_2d,
        ..wgpu::Limits::downlevel_defaults()
    };
    if dimension != 0 {
        limits.max_texture_dimension_2d = dimension.unsigned_abs();
    }
    if bytes != 0 {
        limits.max_buffer_size = u64::from(bytes.unsigned_abs());
    }
    if limits.max_buffer_size > MAX_DEVICE_BYTES {
        return Err(Failure::new(
            "OutOfMemory",
            "graphics buffer limit exceeds 1 GiB",
        ));
    }
    Ok(limits)
}

fn descriptor(heap: &Heap, config: &Value) -> Result<wgpu::Limits, Failure> {
    let field = |name| {
        record_field(heap, config, name)
            .and_then(expect_int)
            .map_err(|_| Failure::new("Invalid", format!("invalid graphics limit {name}")))
    };
    limits(
        field("max_texture_dimension_2d")?,
        field("max_buffer_size")?,
    )
}

fn info(heap: &mut Heap, gpu: &Gpu) -> Result<Value, Error> {
    let adapter = gpu.adapter.get_info();
    let limits = gpu.device.limits();
    let dimension =
        i32::try_from(limits.max_texture_dimension_2d).map_err(|_| Error::ExpectedInt)?;
    let bytes = i32::try_from(limits.max_buffer_size).map_err(|_| Error::ExpectedInt)?;
    let names = gpu
        .device
        .features()
        .iter_names()
        .map(|(name, _)| name.to_owned())
        .collect();
    let features = vec_to_string_list(heap, names)?;
    let name = match heap.literal(&Lit::String(adapter.name)) {
        Ok(value) => value,
        Err(error) => {
            heap.drop_value(features)?;
            return Err(error);
        }
    };
    let backend = match heap.literal(&Lit::String(format!("{:?}", adapter.backend))) {
        Ok(value) => value,
        Err(error) => {
            heap.drop_values(vec![features, name])?;
            return Err(error);
        }
    };
    Ok(heap.allocate_record(vec![
        ("adapter".into(), name),
        ("backend".into(), backend),
        ("features".into(), features),
        ("max_buffer_size".into(), Value::Int(bytes)),
        ("max_texture_dimension_2d".into(), Value::Int(dimension)),
    ]))
}

pub(super) fn run(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    use HostServiceIntrinsic as H;
    if hooks.host_mode() == HostMode::Deterministic {
        if op == H::GraphicsClose {
            return Ok(Value::Unit);
        }
        return graphics_error(heap, "Unavailable", "deterministic host has no GPU");
    }
    let devices = &mut super::table_mut(hooks)
        .ok_or(Error::UnsupportedOperation("graphics host is unavailable"))?
        .gpu;
    if op == H::GraphicsOpen {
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
    let id = match device_id(heap, &args[0]) {
        Ok(id) => id,
        Err(error) if op == H::GraphicsClose => return Err(error),
        Err(_) => return graphics_error(heap, "Invalid", "expected a graphics device"),
    };
    if op == H::GraphicsClose {
        devices.close(id);
        return Ok(Value::Unit);
    }
    if op == H::GraphicsReady {
        return match devices.finish_open(id) {
            Ok(ready) => ok(heap, Value::Bool(ready)),
            Err(error) => render_failure(heap, error),
        };
    }
    let gpu = match devices.get(id) {
        Ok(gpu) => gpu,
        Err(error) => return render_failure(heap, error),
    };
    let value = match op {
        H::GraphicsInfo => info(heap, gpu)?,
        H::GraphicsQueue => heap.construct(QUEUE, vec![Value::Int64(id)])?,
        _ => return Err(Error::UnsupportedOperation("invalid GPU operation")),
    };
    ok(heap, value)
}
