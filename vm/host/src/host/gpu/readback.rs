//! Asynchronous checked GPU readback (`read_buffer`, `read_texture`,
//! `readback_poll`, `readback_cancel`) with bounded polling, padded-row
//! unpacking, and single-release temporary staging cleanup.

use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

use flick_vm_core::{Data, Error, Heap, Value};
use flick_vm_stdlib::HostWakeKey;

use super::super::error_map::{ok, opt_none, opt_some};
use super::native::Gpu;
use super::table::{ReadbackEntry, ReadbackKind};
use super::transfers::require_child;
use super::validate::{compute_texture_readback_layout, unpack_texture_rows, validate_buffer_read};
use super::values::{
    BUFFER, BufferRangeSpec, BufferReadMode, READBACK, TEXTURE, TextureReadbackLayout,
    TextureRegionSpec, child_handle, construct_child_handle, parse_buffer_range,
    parse_texture_region,
};
use super::{Devices, Failure, next_handle_id, render_failure};

const READBACK_TIMEOUT: Duration = Duration::from_secs(30);

enum PollState {
    Pending,
    TimedOut,
    Failed(String),
    Ready,
}

fn prepare_staging_buffer_readback(
    devices: &mut Devices,
    device_id: i64,
    rb_id: i64,
    buf_id: i64,
    range: BufferRangeSpec,
    gpu: &Gpu,
) -> Result<ReadbackEntry, Failure> {
    if range.size > gpu.device.limits().max_buffer_size {
        return Err(Failure::new(
            "OutOfMemory",
            "readback staging buffer exceeds device max_buffer_size",
        ));
    }
    let staging = gpu.checked(|| {
        gpu.device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size: range.size,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        })
    })?;
    let command = {
        let res = devices.resources(device_id).ok_or_else(Failure::closed)?;
        let src = res
            .buffers
            .get(&buf_id)
            .ok_or_else(|| Failure::new("Closed", "stale or destroyed graphics buffer"))?;
        gpu.checked(|| {
            let mut encoder = gpu
                .device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
            encoder.copy_buffer_to_buffer(&src.buffer, range.offset, &staging, 0, range.size);
            encoder.finish()
        })?
    };
    gpu.submit(command)?;
    let signal = Arc::new(OnceLock::new());
    let notify = signal.clone();
    let hub = gpu.wake_hub().cloned();
    if let Err(error) = gpu.checked(|| {
        staging.map_async(wgpu::MapMode::Read, .., move |res| {
            let _ = notify.set(res);
            if let Some(hub) = &hub {
                hub.notify(HostWakeKey::GpuReadback(device_id, rb_id));
            }
        });
    }) {
        devices.retire_staging(range.size, gpu);
        return Err(error);
    }
    Ok(ReadbackEntry {
        kind: ReadbackKind::StagingBuffer {
            staging,
            size: range.size,
        },
        signal,
        deadline: Instant::now() + READBACK_TIMEOUT,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "direct-map readback setup carries device/readback/buffer ids and alignment offsets"
)]
fn prepare_direct_map_readback(
    devices: &mut Devices,
    device_id: i64,
    rb_id: i64,
    buf_id: i64,
    range: BufferRangeSpec,
    map_start: u64,
    slice_offset: usize,
    gpu: &Gpu,
) -> Result<ReadbackEntry, Failure> {
    gpu.flush()?;
    let map_end = range.offset + range.size;
    let signal = Arc::new(OnceLock::new());
    let notify = signal.clone();
    let hub = gpu.wake_hub().cloned();
    let res = devices
        .resources_mut(device_id)
        .ok_or_else(Failure::closed)?;
    let buf = res
        .buffers
        .get_mut(&buf_id)
        .ok_or_else(|| Failure::new("Closed", "stale or destroyed graphics buffer"))?;
    gpu.checked(|| {
        buf.buffer
            .map_async(wgpu::MapMode::Read, map_start..map_end, move |res| {
                let _ = notify.set(res);
                if let Some(hub) = &hub {
                    hub.notify(HostWakeKey::GpuReadback(device_id, rb_id));
                }
            });
    })?;
    buf.mapped = true;
    let size = usize::try_from(range.size)
        .map_err(|_| Failure::new("OutOfMemory", "readback size overflow"))?;
    Ok(ReadbackEntry {
        kind: ReadbackKind::MappedBuffer {
            buffer_id: buf_id,
            map_start,
            map_end,
            slice_offset,
            size,
        },
        signal,
        deadline: Instant::now() + READBACK_TIMEOUT,
    })
}

fn empty_readback() -> ReadbackEntry {
    let signal = Arc::new(OnceLock::new());
    let _ = signal.set(Ok(()));
    ReadbackEntry {
        kind: ReadbackKind::Empty,
        signal,
        deadline: Instant::now() + READBACK_TIMEOUT,
    }
}

fn install_readback(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    rb_id: i64,
    entry: ReadbackEntry,
) -> Result<Value, Error> {
    if let Some(res) = devices.resources_mut(device_id) {
        res.insert_readback(rb_id, entry);
    }
    let result =
        construct_child_handle(heap, READBACK, device_id, rb_id).and_then(|value| ok(heap, value));
    if result.is_err() {
        devices.cancel_readback_id(device_id, rb_id);
    }
    result
}

pub(super) fn start_read_buffer(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    args: &[Value],
) -> Result<Value, Error> {
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let buf_id = match require_child(heap, &args[1], BUFFER, device_id, "buffer") {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let range = match parse_buffer_range(heap, &args[2]) {
        Ok(range) => range,
        Err(error) => return render_failure(heap, error),
    };
    let mode = {
        let Some(res) = devices.resources(device_id) else {
            return render_failure(heap, Failure::closed());
        };
        let Some(entry) = res.buffers.get(&buf_id) else {
            return render_failure(
                heap,
                Failure::new("Closed", "stale or destroyed graphics buffer"),
            );
        };
        match validate_buffer_read(entry.meta(), range) {
            Ok(mode) => mode,
            Err(error) => return render_failure(heap, error),
        }
    };
    let staging_needed = match mode {
        BufferReadMode::Staging => range.size,
        BufferReadMode::Empty | BufferReadMode::DirectMap { .. } => 0,
    };
    if let Err(error) = devices.check_resource_allocation(device_id, staging_needed) {
        return render_failure(heap, error);
    }
    let rb_id = match next_handle_id() {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let entry = match mode {
        BufferReadMode::Empty => Ok(empty_readback()),
        BufferReadMode::Staging => {
            prepare_staging_buffer_readback(devices, device_id, rb_id, buf_id, range, &gpu)
        }
        BufferReadMode::DirectMap {
            map_start,
            slice_offset,
        } => prepare_direct_map_readback(
            devices,
            device_id,
            rb_id,
            buf_id,
            range,
            map_start,
            slice_offset,
            &gpu,
        ),
    };
    match entry {
        Ok(entry) => install_readback(heap, devices, device_id, rb_id, entry),
        Err(error) => render_failure(heap, error),
    }
}

fn prepare_staging_texture_readback(
    devices: &mut Devices,
    device_id: i64,
    rb_id: i64,
    tex_id: i64,
    region: TextureRegionSpec,
    layout: TextureReadbackLayout,
    gpu: &Gpu,
) -> Result<ReadbackEntry, Failure> {
    let staging = gpu.checked(|| {
        gpu.device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size: layout.staging_size,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        })
    })?;
    let command = {
        let res = devices.resources(device_id).ok_or_else(Failure::closed)?;
        let tex = res
            .textures
            .get(&tex_id)
            .ok_or_else(|| Failure::new("Closed", "stale or destroyed graphics texture"))?;
        gpu.checked(|| {
            let mut encoder = gpu
                .device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
            encoder.copy_texture_to_buffer(
                wgpu::TexelCopyTextureInfo {
                    texture: &tex.texture,
                    mip_level: region.mip_level,
                    origin: wgpu::Origin3d {
                        x: region.x,
                        y: region.y,
                        z: 0,
                    },
                    aspect: wgpu::TextureAspect::All,
                },
                wgpu::TexelCopyBufferInfo {
                    buffer: &staging,
                    layout: wgpu::TexelCopyBufferLayout {
                        offset: 0,
                        bytes_per_row: Some(layout.padded_bpr),
                        rows_per_image: Some(region.height),
                    },
                },
                wgpu::Extent3d {
                    width: region.width,
                    height: region.height,
                    depth_or_array_layers: 1,
                },
            );
            encoder.finish()
        })?
    };
    gpu.submit(command)?;
    let signal = Arc::new(OnceLock::new());
    let notify = signal.clone();
    let hub = gpu.wake_hub().cloned();
    if let Err(error) = gpu.checked(|| {
        staging.map_async(wgpu::MapMode::Read, .., move |res| {
            let _ = notify.set(res);
            if let Some(hub) = &hub {
                hub.notify(HostWakeKey::GpuReadback(device_id, rb_id));
            }
        });
    }) {
        devices.retire_staging(layout.staging_size, gpu);
        return Err(error);
    }
    Ok(ReadbackEntry {
        kind: ReadbackKind::StagingTexture {
            staging,
            staging_size: layout.staging_size,
            height: region.height,
            unpadded_bpr: layout.unpadded_bpr,
            padded_bpr: layout.padded_bpr,
        },
        signal,
        deadline: Instant::now() + READBACK_TIMEOUT,
    })
}

pub(super) fn start_read_texture(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    args: &[Value],
) -> Result<Value, Error> {
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let tex_id = match require_child(heap, &args[1], TEXTURE, device_id, "texture") {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let region = match parse_texture_region(heap, &args[2]) {
        Ok(region) => region,
        Err(error) => return render_failure(heap, error),
    };
    let max_buffer = gpu.device.limits().max_buffer_size;
    let layout = {
        let Some(res) = devices.resources(device_id) else {
            return render_failure(heap, Failure::closed());
        };
        let Some(tex) = res.textures.get(&tex_id) else {
            return render_failure(
                heap,
                Failure::new("Closed", "stale or destroyed graphics texture"),
            );
        };
        match compute_texture_readback_layout(tex.meta(), region, max_buffer) {
            Ok(layout) => layout,
            Err(error) => return render_failure(heap, error),
        }
    };
    let staging_needed = layout.map_or(0, |l| l.staging_size);
    if let Err(error) = devices.check_resource_allocation(device_id, staging_needed) {
        return render_failure(heap, error);
    }
    let rb_id = match next_handle_id() {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let entry = match layout {
        None => Ok(empty_readback()),
        Some(layout) => prepare_staging_texture_readback(
            devices, device_id, rb_id, tex_id, region, layout, &gpu,
        ),
    };
    match entry {
        Ok(entry) => install_readback(heap, devices, device_id, rb_id, entry),
        Err(error) => render_failure(heap, error),
    }
}

fn finish_readback(
    devices: &mut Devices,
    device_id: i64,
    gpu: &Gpu,
    entry: ReadbackEntry,
) -> Result<Vec<u8>, Failure> {
    match entry.kind {
        ReadbackKind::Empty => Ok(Vec::new()),
        ReadbackKind::StagingBuffer { staging, .. } => gpu.checked(|| {
            let data = {
                let view = staging.get_mapped_range(..);
                view.to_vec()
            };
            staging.unmap();
            data
        }),
        ReadbackKind::StagingTexture {
            staging,
            height,
            unpadded_bpr,
            padded_bpr,
            ..
        } => gpu.checked(|| {
            let data = {
                let view = staging.get_mapped_range(..);
                unpack_texture_rows(&view, height, unpadded_bpr, padded_bpr)
            };
            staging.unmap();
            data
        }),
        ReadbackKind::MappedBuffer {
            buffer_id,
            map_start,
            map_end,
            slice_offset,
            size,
        } => {
            let res = devices
                .resources_mut(device_id)
                .ok_or_else(Failure::closed)?;
            let buf = res.buffers.get_mut(&buffer_id).ok_or_else(|| {
                Failure::new("Closed", "buffer destroyed while readback was pending")
            })?;
            let result = gpu.checked(|| {
                let data = {
                    let view = buf.buffer.get_mapped_range(map_start..map_end);
                    view[slice_offset..slice_offset + size].to_vec()
                };
                buf.buffer.unmap();
                data
            });
            buf.mapped = false;
            result
        }
    }
}

pub(super) fn poll_readback(
    heap: &mut Heap,
    devices: &mut Devices,
    handle: &Value,
) -> Result<Value, Error> {
    let Ok((device_id, rb_id)) = child_handle(heap, handle, READBACK) else {
        return render_failure(
            heap,
            Failure::new("Invalid", "expected a graphics readback handle"),
        );
    };
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => {
            devices.cancel_readback_id(device_id, rb_id);
            return render_failure(heap, error);
        }
    };
    let state = {
        let Some(res) = devices.resources(device_id) else {
            return render_failure(heap, Failure::closed());
        };
        let Some(entry) = res.readbacks.get(&rb_id) else {
            return render_failure(
                heap,
                Failure::new("Closed", "stale or completed graphics readback"),
            );
        };
        match entry.signal.get() {
            Some(Ok(())) => PollState::Ready,
            Some(Err(err)) => PollState::Failed(err.to_string()),
            None if Instant::now() >= entry.deadline => PollState::TimedOut,
            None => PollState::Pending,
        }
    };
    match state {
        PollState::Pending => {
            let none = opt_none(heap)?;
            return ok(heap, none);
        }
        PollState::TimedOut => {
            devices.cancel_readback_id(device_id, rb_id);
            return render_failure(heap, Failure::new("Timeout", "graphics readback timed out"));
        }
        PollState::Failed(msg) => {
            devices.cancel_readback_id(device_id, rb_id);
            return render_failure(heap, Failure::new("Lost", msg));
        }
        PollState::Ready => {}
    }
    let Some(entry) = devices
        .resources_mut(device_id)
        .and_then(|res| res.remove_readback(rb_id))
    else {
        return render_failure(
            heap,
            Failure::new("Closed", "stale or completed graphics readback"),
        );
    };
    let bytes = match finish_readback(devices, device_id, &gpu, entry) {
        Ok(bytes) => bytes,
        Err(error) => return render_failure(heap, error),
    };
    devices
        .stats
        .record_readback(u64::try_from(bytes.len()).unwrap_or(u64::MAX));
    let bytes_val = heap.allocate(Data::Bytes(bytes.into()));
    let some = opt_some(heap, bytes_val)?;
    ok(heap, some)
}

pub(super) fn cancel_readback(
    heap: &Heap,
    devices: &mut Devices,
    handle: &Value,
) -> Result<Value, Error> {
    let (device_id, rb_id) = child_handle(heap, handle, READBACK)?;
    devices.cancel_readback_id(device_id, rb_id);
    Ok(Value::Unit)
}
