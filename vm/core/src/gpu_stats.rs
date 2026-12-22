//! Serializable GPU host transition, transfer, submission, resource, and
//! adapter telemetry collected on native VM runs (`--stats-json`).

use serde::{Deserialize, Serialize};

/// Lightweight GPU host counters and adapter metadata collected per execution.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct GpuRunStats {
    /// Driver-reported adapter display name.
    pub adapter_name: String,
    /// `wgpu::DeviceType` variant name (`DiscreteGpu`, `IntegratedGpu`, `VirtualGpu`, `Cpu`, `Other`).
    pub adapter_device_type: String,
    /// Whether the adapter is a CPU software rasterizer (`DeviceType::Cpu`).
    pub adapter_is_software: bool,
    /// Graphics backend name (`Vulkan`, `Metal`, `Dx12`, `Gl`, etc.).
    pub adapter_backend: String,
    /// Driver name reported by the adapter.
    pub adapter_driver: String,
    /// Driver version/details reported by the adapter.
    pub adapter_driver_info: String,
    /// Whether the adapter advertises `wgpu::Features::TIMESTAMP_QUERY`.
    pub timestamp_queries_supported: bool,
    /// Number of render passes whose GPU timestamps were resolved.
    pub gpu_timed_passes: u64,
    /// Total GPU render-pass duration in nanoseconds when supported and collected.
    pub gpu_pass_time_ns_total: Option<u64>,
    /// Minimum single render-pass GPU duration in nanoseconds when collected.
    pub gpu_pass_time_ns_min: Option<u64>,
    /// Maximum single render-pass GPU duration in nanoseconds when collected.
    pub gpu_pass_time_ns_max: Option<u64>,
    /// Total native GPU host-service calls executed.
    pub host_transitions: u64,
    /// Number of `Graphics.write_buffer` uploads.
    pub buffer_writes: u64,
    /// Total bytes copied across `Graphics.write_buffer` calls.
    pub buffer_write_bytes: u64,
    /// Number of `Graphics.write_texture` uploads.
    pub texture_writes: u64,
    /// Total bytes copied across `Graphics.write_texture` calls.
    pub texture_write_bytes: u64,
    /// Number of device-local `Graphics.copy_buffer` operations.
    pub buffer_copies: u64,
    /// Total bytes copied across `Graphics.copy_buffer` calls.
    pub buffer_copy_bytes: u64,
    /// Number of buffer/texture copy operations.
    pub texture_copies: u64,
    /// Total bytes copied across buffer/texture copy operations.
    pub texture_copy_bytes: u64,
    /// Number of completed buffer/texture readbacks.
    pub readbacks: u64,
    /// Total bytes read back to CPU memory.
    pub readback_bytes: u64,
    /// Number of accepted `Graphics.submit` calls.
    pub render_submissions: u64,
    /// Number of render passes encoded across accepted submissions.
    pub render_passes: u64,
    /// Number of non-indexed `draw` commands encoded.
    pub draw_calls: u64,
    /// Number of indexed `draw_indexed` commands encoded.
    pub draw_indexed_calls: u64,
    /// Total instances drawn across all `draw` and `draw_indexed` calls.
    pub instances_drawn: u64,
    /// Number of `submission_poll` host calls.
    pub submission_polls: u64,
    /// Number of `GraphicsReady` device-open readiness polls.
    #[serde(default)]
    pub ready_polls: u64,
    /// High-water mark of live GPU handles (device + child resources).
    pub peak_live_resources: u64,
    /// Live GPU handles still open at snapshot time (0 after clean scope close).
    pub live_resources_at_exit: u64,
    /// High-water mark of tracked GPU persistent + staging memory bytes.
    pub peak_gpu_bytes: u64,
    /// High-water mark of concurrent in-flight GPU queue submissions.
    pub peak_outstanding_submissions: u64,
    /// In-flight GPU queue submissions still pending at snapshot time.
    pub outstanding_submissions_at_exit: u64,
}
