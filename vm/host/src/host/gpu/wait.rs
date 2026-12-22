//! Lazy per-device `wgpu` completion wait driver and `HostWait` preparation
//! for GPU device open, readbacks, and submissions.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use flick_core::ir::memory::HostServiceIntrinsic;
use flick_vm_core::{Heap, Value};
use flick_vm_stdlib::{HostWaitAction, HostWakeHub, HostWakeKey};

use super::command_values::parse_submission;
use super::native::Status;
use super::pipelines;
use super::values::{READBACK, child_handle};
use super::{Devices, device_id};

pub(super) const fn is_destroy_op(op: HostServiceIntrinsic) -> bool {
    use HostServiceIntrinsic as H;
    matches!(
        op,
        H::GraphicsClose
            | H::GraphicsBufferDestroy
            | H::GraphicsTextureDestroy
            | H::GraphicsTextureViewDestroy
            | H::GraphicsSamplerDestroy
            | H::GraphicsReadbackCancel
    ) || pipelines::is_destroy_op(op)
}

const GPU_WAIT_SLICE: Duration = Duration::from_millis(50);

#[derive(Debug)]
struct DriverInner {
    armed: Mutex<bool>,
    closed: AtomicBool,
    cvar: Condvar,
}

/// Lazily spawned per-GPU thread that calls `wgpu::Device::poll(PollType::Wait)`
/// only while a Flick fiber is cooperatively parked on a readback or submission.
#[derive(Debug)]
pub(super) struct GpuWaitDriver {
    inner: Arc<DriverInner>,
}

impl GpuWaitDriver {
    pub(super) fn spawn(device: wgpu::Device, status: Arc<Status>) -> Self {
        let inner = Arc::new(DriverInner {
            armed: Mutex::new(true),
            closed: AtomicBool::new(false),
            cvar: Condvar::new(),
        });
        let worker = Arc::clone(&inner);
        let _ = thread::Builder::new()
            .name("flick-gpu-wait".into())
            .spawn(move || {
                loop {
                    {
                        let mut armed = worker.armed.lock().unwrap_or_else(PoisonError::into_inner);
                        while !*armed && !worker.closed.load(Ordering::Acquire) {
                            armed = worker
                                .cvar
                                .wait(armed)
                                .unwrap_or_else(PoisonError::into_inner);
                        }
                        if worker.closed.load(Ordering::Acquire) {
                            break;
                        }
                        *armed = false;
                    }
                    let _ = device.poll(wgpu::PollType::Wait {
                        submission_index: None,
                        timeout: Some(GPU_WAIT_SLICE),
                    });
                    if status.pending.load(Ordering::Acquire) > 0
                        && !worker.closed.load(Ordering::Acquire)
                    {
                        let mut armed = worker.armed.lock().unwrap_or_else(PoisonError::into_inner);
                        *armed = true;
                    }
                }
            });
        Self { inner }
    }

    pub(super) fn arm(&self) {
        if self.inner.closed.load(Ordering::Acquire) {
            return;
        }
        let mut armed = self
            .inner
            .armed
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        *armed = true;
        self.inner.cvar.notify_one();
    }

    pub(super) fn shutdown(&self) {
        self.inner.closed.store(true, Ordering::Release);
        let _guard = self
            .inner
            .armed
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        self.inner.cvar.notify_all();
    }
}

impl Drop for GpuWaitDriver {
    fn drop(&mut self) {
        self.shutdown();
    }
}

/// Checks whether a GPU device, readback, or submission handle is already ready
/// or should park the calling fiber on `hub`.
pub(crate) fn prepare_wait(
    devices: &Devices,
    heap: &Heap,
    handle: &Value,
    hub: &Arc<HostWakeHub>,
    now_ns: u64,
) -> Option<HostWaitAction> {
    let tag = heap.tag(handle).ok()?;
    match tag {
        "$vm_gpu_device" => {
            let id = device_id(heap, handle).ok()?;
            let key = HostWakeKey::GpuDevice(id);
            let seen = hub.version(key);
            if devices.is_device_settled(id) {
                return Some(HostWaitAction::Ready);
            }
            Some(hub.register_if_unchanged(key, seen, None))
        }
        "$vm_gpu_readback" => {
            let (dev_id, rb_id) = child_handle(heap, handle, READBACK).ok()?;
            let key = HostWakeKey::GpuReadback(dev_id, rb_id);
            let seen = hub.version(key);
            let Ok(gpu) = devices.get(dev_id) else {
                return Some(HostWaitAction::Ready);
            };
            let _ = gpu.poll();
            let Some(deadline) = devices.pending_readback_deadline(dev_id, rb_id) else {
                return Some(HostWaitAction::Ready);
            };
            let now = Instant::now();
            if now >= deadline {
                return Some(HostWaitAction::Ready);
            }
            gpu.arm_wait();
            let rem_ns = u64::try_from(deadline.saturating_duration_since(now).as_nanos())
                .unwrap_or(u64::MAX);
            let deadline_ns = now_ns.saturating_add(rem_ns);
            Some(hub.register_if_unchanged(key, seen, Some(deadline_ns)))
        }
        "$vm_gpu_submission" => {
            let (dev_id, seq) = parse_submission(heap, handle).ok()?;
            let key = HostWakeKey::GpuSubmission(dev_id, seq);
            let seen = hub.version(key);
            let Ok(gpu) = devices.get(dev_id) else {
                return Some(HostWaitAction::Ready);
            };
            match gpu.is_submission_complete(seq) {
                Ok(false) => {
                    gpu.arm_wait();
                    Some(hub.register_if_unchanged(key, seen, None))
                }
                Ok(true) | Err(_) => Some(HostWaitAction::Ready),
            }
        }
        _ => None,
    }
}
