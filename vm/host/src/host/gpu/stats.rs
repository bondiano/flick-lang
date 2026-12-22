//! Lightweight per-execution GPU counters, adapter metadata capture, and
//! opt-in render-pass timestamp queries (`--stats-json`).

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, OnceLock};
use std::time::Duration;

use flick_core::ir::Lit;
use flick_vm_core::{Error, GpuRunStats, Heap, Value};

use super::super::error_map::vec_to_string_list;
use super::command_validate::{ValidatedCommand, ValidatedCommandBuffer};
use super::native::Gpu;

fn clamp_i32_u32(val: u32) -> i32 {
    i32::try_from(val.min(i32::MAX.unsigned_abs())).unwrap_or(i32::MAX)
}

fn clamp_i32_u64(val: u64) -> i32 {
    i32::try_from(val.min(u64::from(i32::MAX.unsigned_abs()))).unwrap_or(i32::MAX)
}

pub(super) fn device_info_value(heap: &mut Heap, gpu: &Gpu) -> Result<Value, Error> {
    let adapter = gpu.adapter.get_info();
    let limits = gpu.device.limits();
    let dimension = clamp_i32_u32(limits.max_texture_dimension_2d);
    let bytes = clamp_i32_u64(limits.max_buffer_size);
    let max_uniform = clamp_i32_u32(limits.max_uniform_buffer_binding_size);
    let min_uniform_align = clamp_i32_u32(limits.min_uniform_buffer_offset_alignment);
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
        (
            "max_uniform_buffer_binding_size".into(),
            Value::Int(max_uniform),
        ),
        (
            "min_uniform_buffer_offset_alignment".into(),
            Value::Int(min_uniform_align),
        ),
    ]))
}

/// Controls whether a device requests `wgpu::Features::TIMESTAMP_QUERY` when
/// the adapter advertises it (enabled only during instrumented `--stats-json` runs).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum TimestampMode {
    #[default]
    Disabled,
    IfSupported,
}

/// Active query set and staging buffers allocated for one instrumented command buffer.
pub(super) struct BatchTimestamps {
    pub(super) query_set: wgpu::QuerySet,
    resolve_buf: wgpu::Buffer,
    readback_buf: wgpu::Buffer,
    pass_count: u32,
}

impl BatchTimestamps {
    pub(super) fn new(gpu: &Gpu, pass_count: usize) -> Option<Self> {
        if pass_count == 0
            || !gpu
                .device
                .features()
                .contains(wgpu::Features::TIMESTAMP_QUERY)
        {
            return None;
        }
        let pass_count = u32::try_from(pass_count).ok()?;
        let query_count = pass_count.checked_mul(2)?;
        if query_count > wgpu::QUERY_SET_MAX_QUERIES {
            return None;
        }
        let bytes = u64::from(query_count) * 8;
        let query_set = gpu.device.create_query_set(&wgpu::QuerySetDescriptor {
            label: None,
            ty: wgpu::QueryType::Timestamp,
            count: query_count,
        });
        let resolve_buf = gpu.device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size: bytes,
            usage: wgpu::BufferUsages::QUERY_RESOLVE | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });
        let readback_buf = gpu.device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size: bytes,
            usage: wgpu::BufferUsages::COPY_DST | wgpu::BufferUsages::MAP_READ,
            mapped_at_creation: false,
        });
        Some(Self {
            query_set,
            resolve_buf,
            readback_buf,
            pass_count,
        })
    }

    pub(super) fn pass_writes(&self, pass_idx: u32) -> wgpu::RenderPassTimestampWrites<'_> {
        wgpu::RenderPassTimestampWrites {
            query_set: &self.query_set,
            beginning_of_pass_write_index: Some(pass_idx * 2),
            end_of_pass_write_index: Some(pass_idx * 2 + 1),
        }
    }

    pub(super) fn resolve_and_copy(&self, encoder: &mut wgpu::CommandEncoder) {
        let query_count = self.pass_count * 2;
        let bytes = u64::from(query_count) * 8;
        encoder.resolve_query_set(&self.query_set, 0..query_count, &self.resolve_buf, 0);
        encoder.copy_buffer_to_buffer(&self.resolve_buf, 0, &self.readback_buf, 0, bytes);
    }

    pub(super) fn into_readback(self) -> (wgpu::Buffer, u32) {
        (self.readback_buf, self.pass_count)
    }
}

#[derive(Debug)]
struct PendingTimestamp {
    device_id: i64,
    readback_buf: wgpu::Buffer,
    pass_count: u32,
    period_ns: f64,
    signal: Arc<OnceLock<Result<(), wgpu::BufferAsyncError>>>,
}

#[derive(Debug, Default)]
pub(super) struct GpuCounters {
    data: GpuRunStats,
    adapter_recorded: bool,
    timestamp_mode: TimestampMode,
    pending_timestamps: Vec<PendingTimestamp>,
}

impl Drop for GpuCounters {
    fn drop(&mut self) {
        for entry in self.pending_timestamps.drain(..) {
            let _ = catch_unwind(AssertUnwindSafe(|| entry.readback_buf.unmap()));
        }
    }
}

impl GpuCounters {
    pub(super) const fn enable_timestamps(&mut self) {
        self.timestamp_mode = TimestampMode::IfSupported;
    }

    pub(super) const fn timestamp_mode(&self) -> TimestampMode {
        self.timestamp_mode
    }

    pub(super) const fn collect_timestamps(&self) -> bool {
        matches!(self.timestamp_mode, TimestampMode::IfSupported)
    }

    pub(super) const fn record_transition(&mut self) {
        self.data.host_transitions += 1;
    }

    pub(super) fn record_adapter(&mut self, gpu: &Gpu) {
        if self.adapter_recorded {
            return;
        }
        let info = gpu.adapter.get_info();
        self.data.adapter_name = info.name;
        self.data.adapter_device_type = format!("{:?}", info.device_type);
        self.data.adapter_is_software = info.device_type == wgpu::DeviceType::Cpu;
        self.data.adapter_backend = format!("{:?}", info.backend);
        self.data.adapter_driver = info.driver;
        self.data.adapter_driver_info = info.driver_info;
        self.data.timestamp_queries_supported = gpu
            .adapter
            .features()
            .contains(wgpu::Features::TIMESTAMP_QUERY);
        self.adapter_recorded = true;
    }

    pub(super) fn update_peaks(&mut self, live_resources: usize, gpu_bytes: u64) {
        let live = u64::try_from(live_resources).unwrap_or(u64::MAX);
        self.data.peak_live_resources = self.data.peak_live_resources.max(live);
        self.data.peak_gpu_bytes = self.data.peak_gpu_bytes.max(gpu_bytes);
    }

    pub(super) fn record_peak_outstanding(&mut self, peak_pending: usize) {
        let peak = u64::try_from(peak_pending).unwrap_or(u64::MAX);
        self.data.peak_outstanding_submissions = self.data.peak_outstanding_submissions.max(peak);
    }

    pub(super) const fn record_buffer_write(&mut self, bytes: u64) {
        self.data.buffer_writes += 1;
        self.data.buffer_write_bytes = self.data.buffer_write_bytes.saturating_add(bytes);
    }

    pub(super) const fn record_texture_write(&mut self, bytes: u64) {
        self.data.texture_writes += 1;
        self.data.texture_write_bytes = self.data.texture_write_bytes.saturating_add(bytes);
    }

    pub(super) const fn record_buffer_copy(&mut self, bytes: u64) {
        self.data.buffer_copies += 1;
        self.data.buffer_copy_bytes = self.data.buffer_copy_bytes.saturating_add(bytes);
    }

    pub(super) const fn record_texture_copy(&mut self, bytes: u64) {
        self.data.texture_copies += 1;
        self.data.texture_copy_bytes = self.data.texture_copy_bytes.saturating_add(bytes);
    }

    pub(super) const fn record_readback(&mut self, bytes: u64) {
        self.data.readbacks += 1;
        self.data.readback_bytes = self.data.readback_bytes.saturating_add(bytes);
    }

    pub(super) const fn record_submission_poll(&mut self) {
        self.data.submission_polls += 1;
    }

    pub(super) const fn record_ready_poll(&mut self) {
        self.data.ready_polls += 1;
    }

    pub(super) fn record_submission(
        &mut self,
        batch: &[ValidatedCommandBuffer],
        peak_pending: usize,
    ) {
        self.data.render_submissions += 1;
        self.record_peak_outstanding(peak_pending);
        for cb in batch {
            self.data.render_passes += u64::try_from(cb.passes.len()).unwrap_or(u64::MAX);
            for pass in &cb.passes {
                for cmd in &pass.commands {
                    match cmd {
                        ValidatedCommand::Draw { instances, .. } => {
                            self.data.draw_calls += 1;
                            let count = u64::from(instances.end.saturating_sub(instances.start));
                            self.data.instances_drawn =
                                self.data.instances_drawn.saturating_add(count);
                        }
                        ValidatedCommand::DrawIndexed { instances, .. } => {
                            self.data.draw_indexed_calls += 1;
                            let count = u64::from(instances.end.saturating_sub(instances.start));
                            self.data.instances_drawn =
                                self.data.instances_drawn.saturating_add(count);
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    pub(super) fn schedule_timestamp_readbacks(
        &mut self,
        device_id: i64,
        gpu: &Gpu,
        readbacks: Vec<(wgpu::Buffer, u32)>,
    ) {
        let period_ns = f64::from(gpu.queue.get_timestamp_period());
        for (readback_buf, pass_count) in readbacks {
            let signal = Arc::new(OnceLock::new());
            let notify = signal.clone();
            readback_buf.map_async(wgpu::MapMode::Read, .., move |res| {
                let _ = notify.set(res);
            });
            self.pending_timestamps.push(PendingTimestamp {
                device_id,
                readback_buf,
                pass_count,
                period_ns,
                signal,
            });
        }
    }

    pub(super) fn reap_timestamps(&mut self) {
        let mut i = 0;
        while i < self.pending_timestamps.len() {
            if self.pending_timestamps[i].signal.get().is_some() {
                let entry = self.pending_timestamps.swap_remove(i);
                if matches!(entry.signal.get(), Some(Ok(()))) {
                    self.consume_timestamp_buffer(&entry);
                }
                let _ = catch_unwind(AssertUnwindSafe(|| entry.readback_buf.unmap()));
            } else {
                i += 1;
            }
        }
    }

    pub(super) fn flush_device_timestamps(&mut self, device_id: i64, gpu: &Gpu) {
        if !self
            .pending_timestamps
            .iter()
            .any(|p| p.device_id == device_id)
        {
            return;
        }
        let _ = gpu.device.poll(wgpu::PollType::Wait {
            submission_index: None,
            timeout: Some(Duration::from_secs(5)),
        });
        self.reap_timestamps();
        let mut i = 0;
        while i < self.pending_timestamps.len() {
            if self.pending_timestamps[i].device_id == device_id {
                let entry = self.pending_timestamps.swap_remove(i);
                let _ = catch_unwind(AssertUnwindSafe(|| entry.readback_buf.unmap()));
            } else {
                i += 1;
            }
        }
    }

    fn consume_timestamp_buffer(&mut self, entry: &PendingTimestamp) {
        let view = entry.readback_buf.get_mapped_range(..);
        let pass_count = entry.pass_count as usize;
        if view.len() < pass_count * 16 {
            return;
        }
        for p in 0..pass_count {
            let base = p * 16;
            let start = u64::from_le_bytes(view[base..base + 8].try_into().expect("u64 slice"));
            let end = u64::from_le_bytes(view[base + 8..base + 16].try_into().expect("u64 slice"));
            #[expect(
                clippy::cast_precision_loss,
                clippy::cast_possible_truncation,
                clippy::cast_sign_loss,
                reason = "converting non-negative GPU timestamp tick delta to nanoseconds"
            )]
            let delta_ns = ((end.saturating_sub(start) as f64) * entry.period_ns)
                .max(0.0)
                .round() as u64;
            self.data.gpu_timed_passes += 1;
            self.data.gpu_pass_time_ns_total = Some(
                self.data
                    .gpu_pass_time_ns_total
                    .unwrap_or(0)
                    .saturating_add(delta_ns),
            );
            self.data.gpu_pass_time_ns_min = Some(
                self.data
                    .gpu_pass_time_ns_min
                    .map_or(delta_ns, |cur| cur.min(delta_ns)),
            );
            self.data.gpu_pass_time_ns_max = Some(
                self.data
                    .gpu_pass_time_ns_max
                    .map_or(delta_ns, |cur| cur.max(delta_ns)),
            );
        }
    }

    pub(super) fn snapshot(
        &self,
        live_resources: usize,
        outstanding_submissions: usize,
        extra_peak_outstanding: usize,
    ) -> Option<GpuRunStats> {
        if self.data.host_transitions == 0 {
            return None;
        }
        let mut out = self.data.clone();
        out.live_resources_at_exit = u64::try_from(live_resources).unwrap_or(u64::MAX);
        out.outstanding_submissions_at_exit =
            u64::try_from(outstanding_submissions).unwrap_or(u64::MAX);
        let extra = u64::try_from(extra_peak_outstanding).unwrap_or(u64::MAX);
        out.peak_outstanding_submissions = out.peak_outstanding_submissions.max(extra);
        Some(out)
    }
}
