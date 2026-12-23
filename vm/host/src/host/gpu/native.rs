//! Driver state. Only the request worker may perform adapter discovery and
//! wait for device creation. Per-frame operations poll for completions once.
use std::future::Future;
use std::iter;
use std::panic::{AssertUnwindSafe, catch_unwind};
#[cfg(test)]
use std::sync::MutexGuard;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};
use std::task::{Context, Poll, Waker};

use flick_vm_stdlib::{HostWakeHub, HostWakeKey};

use super::Failure;
#[cfg(feature = "window")]
use super::frame_pass::DeferredSeq;
use super::stats::TimestampMode;
use super::wait::GpuWaitDriver;

static INSTANCE: OnceLock<wgpu::Instance> = OnceLock::new();

#[cfg(test)]
pub(super) fn test_gpu_lock() -> MutexGuard<'static, ()> {
    static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
    LOCK.get_or_init(|| Mutex::new(()))
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
}

pub(super) const MAX_PENDING: usize = 8;

/// Cloned `wgpu` handles held alive inside a submission's completion callback
/// so resources dropped in Flick after `submit` remain valid until the GPU
/// finishes reading them.
#[derive(Clone, Debug)]
pub(crate) enum RetainedGpuHandle {
    Buffer(
        #[expect(
            dead_code,
            reason = "retains wgpu buffer handle until GPU submission completes"
        )]
        wgpu::Buffer,
    ),
    TextureView(
        #[expect(
            dead_code,
            reason = "retains wgpu texture view handle until GPU submission completes"
        )]
        wgpu::TextureView,
    ),
    BindGroup(
        #[expect(
            dead_code,
            reason = "retains wgpu bind group handle until GPU submission completes"
        )]
        wgpu::BindGroup,
    ),
    RenderPipeline(
        #[expect(
            dead_code,
            reason = "retains wgpu render pipeline handle until GPU submission completes"
        )]
        wgpu::RenderPipeline,
    ),
}

#[derive(Debug)]
pub(super) struct Status {
    device_id: i64,
    wake_hub: Option<Arc<HostWakeHub>>,
    wait_driver: Mutex<Option<GpuWaitDriver>>,
    fault: Mutex<Option<Failure>>,
    closed: AtomicBool,
    pub(super) pending: AtomicUsize,
    peak_pending: AtomicUsize,
    next_seq: AtomicU64,
    completed_seq: AtomicU64,
    last_ok_seq: AtomicU64,
}

impl Default for Status {
    fn default() -> Self {
        Self::with_wake(0, None)
    }
}

impl Status {
    pub(super) fn with_wake(device_id: i64, wake_hub: Option<Arc<HostWakeHub>>) -> Self {
        Self {
            device_id,
            wake_hub,
            wait_driver: Mutex::new(None),
            fault: Mutex::new(None),
            closed: AtomicBool::new(false),
            pending: AtomicUsize::new(0),
            peak_pending: AtomicUsize::new(0),
            next_seq: AtomicU64::new(1),
            completed_seq: AtomicU64::new(0),
            last_ok_seq: AtomicU64::new(0),
        }
    }

    pub(super) fn reserve_seq(&self) -> Result<u64, Failure> {
        self.next_seq
            .try_update(Ordering::AcqRel, Ordering::Acquire, |n| {
                (n < i64::MAX.unsigned_abs()).then_some(n + 1)
            })
            .map_err(|_| Failure::new("OutOfMemory", "GPU submission sequence exhausted"))
    }

    pub(super) fn mark_submitted(&self, seq: u64) {
        let _ = self.last_ok_seq.fetch_max(seq, Ordering::AcqRel);
    }

    pub(super) fn mark_completed(&self, seq: u64) {
        let _ = self.completed_seq.fetch_max(seq, Ordering::AcqRel);
        if let Some(hub) = &self.wake_hub {
            hub.notify(HostWakeKey::GpuSubmission(self.device_id, seq));
        }
    }

    pub(super) fn is_seq_complete(&self, seq: u64) -> Result<bool, Failure> {
        if seq == 0 || seq > self.last_ok_seq.load(Ordering::Acquire) {
            return Err(Failure::new("Invalid", "unknown GPU submission handle"));
        }
        Ok(self.completed_seq.load(Ordering::Acquire) >= seq)
    }

    pub(super) fn latest_seq(&self) -> Option<u64> {
        let seq = self.last_ok_seq.load(Ordering::Acquire);
        (seq > 0).then_some(seq)
    }

    fn record(&self, fault: Failure) {
        let mut current = self.fault.lock().unwrap_or_else(PoisonError::into_inner);
        if current.is_none() || fault.reason == "Lost" {
            *current = Some(fault);
        }
        drop(current);
        if let Some(hub) = &self.wake_hub {
            hub.notify_device(self.device_id);
        }
    }

    fn check(&self) -> Result<(), Failure> {
        if self.closed.load(Ordering::Acquire) {
            return Err(Failure::closed());
        }
        let mut current = self.fault.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(fault) = current.take() {
            if fault.reason == "Lost" {
                *current = Some(fault.clone());
            }
            return Err(fault);
        }
        Ok(())
    }
}

// A failed submission returns the slot immediately. Once submitted, only the
// driver's completion callback releases it, even if a concurrent close or a
// scoped validation error makes the call return an error to Flick.
#[derive(Debug)]
pub(super) struct Submission(Arc<Status>);

impl Submission {
    pub(super) fn reserve(status: &Arc<Status>) -> Result<Self, Failure> {
        let prev = status
            .pending
            .try_update(Ordering::AcqRel, Ordering::Acquire, |n| {
                (n < MAX_PENDING).then_some(n + 1)
            })
            .map_err(|_| Failure::new("Timeout", "GPU queue at capacity"))?;
        status.peak_pending.fetch_max(prev + 1, Ordering::AcqRel);
        Ok(Self(status.clone()))
    }
}

impl Drop for Submission {
    fn drop(&mut self) {
        self.0.pending.fetch_sub(1, Ordering::AcqRel);
    }
}

fn driver_error(error: &wgpu::Error) -> Failure {
    let reason = match error {
        wgpu::Error::OutOfMemory { .. } => "OutOfMemory",
        wgpu::Error::Validation { .. } => "Invalid",
        wgpu::Error::Internal { .. } => "Lost",
    };
    Failure::new(reason, error.to_string())
}

// wgpu-core 27 wraps the results of request_adapter, request_device and
// pop_error_scope in ready futures. Avoid an executor or a spin loop, and
// report a typed failure if a future backend changes that contract.
fn native_result<T>(request: impl Future<Output = T>) -> Result<T, Failure> {
    let mut request = std::pin::pin!(request);
    match request
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(value) => Ok(value),
        Poll::Pending => Err(Failure::new("Unsupported", "asynchronous driver backend")),
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Gpu {
    #[cfg_attr(not(feature = "window"), allow(dead_code))]
    pub(crate) instance: wgpu::Instance,
    pub(crate) adapter: wgpu::Adapter,
    pub(crate) device: wgpu::Device,
    pub(crate) queue: wgpu::Queue,
    status: Arc<Status>,
}

impl Gpu {
    pub(super) fn open(
        device_id: i64,
        wake_hub: Option<Arc<HostWakeHub>>,
        limits: wgpu::Limits,
        timestamps: TimestampMode,
    ) -> Result<Self, Failure> {
        let instance = INSTANCE
            .get_or_init(|| wgpu::Instance::new(&wgpu::InstanceDescriptor::default()))
            .clone();
        let adapter =
            native_result(instance.request_adapter(&wgpu::RequestAdapterOptions::default()))?
                .map_err(|why| Failure::new("Unavailable", why.to_string()))?;
        if !limits.check_limits(&adapter.limits()) {
            return Err(Failure::new(
                "Unsupported",
                "requested limits exceed adapter support",
            ));
        }
        let required_features = if matches!(timestamps, TimestampMode::IfSupported)
            && adapter.features().contains(wgpu::Features::TIMESTAMP_QUERY)
        {
            wgpu::Features::TIMESTAMP_QUERY
        } else {
            wgpu::Features::empty()
        };
        let (device, queue) = native_result(adapter.request_device(&wgpu::DeviceDescriptor {
            required_features,
            required_limits: limits,
            ..Default::default()
        }))?
        .map_err(|why| Failure::new("Unavailable", why.to_string()))?;
        let status = Arc::new(Status::with_wake(device_id, wake_hub));
        let errors = status.clone();
        device.on_uncaptured_error(Arc::new(move |error| errors.record(driver_error(&error))));
        let loss = status.clone();
        device
            .set_device_lost_callback(move |_, message| loss.record(Failure::new("Lost", message)));
        Ok(Self {
            instance,
            adapter,
            device,
            queue,
            status,
        })
    }

    pub(crate) fn wake_hub(&self) -> Option<&Arc<HostWakeHub>> {
        self.status.wake_hub.as_ref()
    }

    pub(super) fn arm_wait(&self) {
        if self.status.closed.load(Ordering::Acquire) {
            return;
        }
        let mut slot = self
            .status
            .wait_driver
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some(driver) = slot.as_ref() {
            driver.arm();
        } else {
            *slot = Some(GpuWaitDriver::spawn(
                self.device.clone(),
                Arc::clone(&self.status),
            ));
        }
    }

    pub(crate) fn poll(&self) -> Result<(), Failure> {
        self.status.check()?;
        self.device
            .poll(wgpu::PollType::Poll)
            .map_err(|why| Failure::new("Lost", why.to_string()))?;
        self.status.check()
    }

    pub(super) fn retire(&self) {
        self.status.closed.store(true, Ordering::Release);
        if let Some(driver) = self
            .status
            .wait_driver
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take()
        {
            driver.shutdown();
        }
        if let Some(hub) = &self.status.wake_hub {
            hub.notify_device(self.status.device_id);
        }
    }

    pub(crate) fn outstanding(&self) -> bool {
        self.status.pending.load(Ordering::Acquire) != 0
            && self.device.poll(wgpu::PollType::Poll).is_ok()
            && self.status.pending.load(Ordering::Acquire) != 0
    }

    pub(super) fn pending_count(&self) -> usize {
        self.status.pending.load(Ordering::Acquire)
    }

    pub(super) fn peak_pending(&self) -> usize {
        self.status.peak_pending.load(Ordering::Acquire)
    }

    pub(crate) fn checked<T>(&self, action: impl FnOnce() -> T) -> Result<T, Failure> {
        self.poll()?;
        let filters = [
            wgpu::ErrorFilter::OutOfMemory,
            wgpu::ErrorFilter::Internal,
            wgpu::ErrorFilter::Validation,
        ];
        for filter in filters {
            self.device.push_error_scope(filter);
        }
        let result = catch_unwind(AssertUnwindSafe(action));
        for _ in filters {
            match native_result(self.device.pop_error_scope()) {
                Ok(Some(error)) => self.status.record(driver_error(&error)),
                Ok(None) => {}
                Err(error) => self.status.record(error),
            }
        }
        self.status.check()?;
        result.map_err(|_| Failure::new("Invalid", "driver rejected a graphics operation"))
    }

    pub(crate) fn submit(&self, command: wgpu::CommandBuffer) -> Result<(), Failure> {
        self.poll()?;
        let slot = Submission::reserve(&self.status)?;
        self.checked(|| {
            self.queue.submit([command]);
            self.queue.on_submitted_work_done(move || drop(slot));
        })
    }

    #[cfg(feature = "window")]
    pub(super) fn begin_deferred_submission(&self) -> Result<DeferredSeq, Failure> {
        let seq = self.status.reserve_seq()?;
        self.status.mark_submitted(seq);
        Ok(DeferredSeq::new(self.status.clone(), seq))
    }

    #[cfg(feature = "window")]
    pub(crate) fn submit_with_done(
        &self,
        command: wgpu::CommandBuffer,
        retained: Vec<RetainedGpuHandle>,
        take_deferred: impl FnOnce() -> Vec<DeferredSeq>,
    ) -> Result<(), Failure> {
        self.poll()?;
        let slot = Submission::reserve(&self.status)?;
        let deferred = take_deferred();
        self.checked(|| {
            self.queue.submit([command]);
            self.queue.on_submitted_work_done(move || {
                drop(retained);
                drop(deferred);
                drop(slot);
            });
        })
    }

    pub(super) fn submit_batch(
        &self,
        commands: Vec<wgpu::CommandBuffer>,
        retained: Vec<RetainedGpuHandle>,
    ) -> Result<u64, Failure> {
        self.poll()?;
        let slot = Submission::reserve(&self.status)?;
        let seq = self.status.reserve_seq()?;
        let status = self.status.clone();
        self.checked(|| {
            self.queue.submit(commands);
            self.queue.on_submitted_work_done(move || {
                drop(retained);
                status.mark_completed(seq);
                drop(slot);
            });
        })?;
        self.status.mark_submitted(seq);
        Ok(seq)
    }

    pub(super) fn is_submission_complete(&self, seq: u64) -> Result<bool, Failure> {
        self.poll()?;
        self.status.is_seq_complete(seq)
    }

    pub(super) fn latest_submission_seq(&self) -> Result<Option<u64>, Failure> {
        self.poll()?;
        Ok(self.status.latest_seq())
    }

    /// Flushes scheduled `Queue::write_*` transfers so subsequent direct maps observe them.
    pub(crate) fn flush(&self) -> Result<(), Failure> {
        self.poll()?;
        let slot = Submission::reserve(&self.status)?;
        self.checked(|| {
            self.queue.submit(iter::empty());
            self.queue.on_submitted_work_done(move || drop(slot));
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{Arc, Failure, MAX_PENDING, Ordering, Status, Submission};

    #[test]
    fn only_a_completion_reopens_a_full_queue() {
        let status = Arc::new(Status::default());
        let mut pending = (0..MAX_PENDING)
            .map(|_| Submission::reserve(&status).expect("capacity"))
            .collect::<Vec<_>>();
        let error = Submission::reserve(&status).expect_err("full");
        assert_eq!(error.reason, "Timeout");
        drop(pending.pop());
        let last = Submission::reserve(&status).expect("slot released");
        drop((pending, last));
        assert_eq!(status.pending.load(Ordering::Acquire), 0);
    }

    #[test]
    fn uncaptured_faults_report_once_but_device_loss_is_terminal() {
        let status = Status::default();
        status.record(Failure::new("OutOfMemory", "injected"));
        assert_eq!(
            status.check().expect_err("allocation failure").reason,
            "OutOfMemory"
        );
        status.check().expect("recoverable");
        status.record(Failure::new("Invalid", "validation"));
        status.record(Failure::new("Lost", "adapter disconnected"));
        for _ in 0..2 {
            assert_eq!(status.check().expect_err("device loss").reason, "Lost");
        }
    }
}
