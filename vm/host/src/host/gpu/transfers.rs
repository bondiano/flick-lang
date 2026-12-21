//! Synchronous checked GPU uploads (`write_buffer`, `write_texture`) and
//! device-local copies (`copy_buffer`, `copy_buffer_to_texture`,
//! `copy_texture_to_buffer`).

use flick_vm_core::{Error, Heap, Value};

use super::super::error_map::{expect_int, ok};
use super::validate::{
    validate_buffer_copy, validate_buffer_texture_copy, validate_buffer_write,
    validate_texture_write,
};
use super::values::{
    BUFFER, CopyDirection, TEXTURE, child_handle, parse_buffer_copy, parse_texture_transfer,
};
use super::{Devices, Failure, render_failure};

pub(super) fn require_child(
    heap: &Heap,
    val: &Value,
    tag: &str,
    expected_device: i64,
    kind: &str,
) -> Result<i64, Failure> {
    let (owner_device, resource_id) = child_handle(heap, val, tag)
        .map_err(|_| Failure::new("Invalid", format!("expected a graphics {kind}")))?;
    if owner_device != expected_device {
        return Err(Failure::new(
            "Invalid",
            format!("graphics {kind} belongs to a different device"),
        ));
    }
    Ok(resource_id)
}

pub(super) fn write_buffer(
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
    let Ok(offset_raw) = expect_int(&args[2]) else {
        return render_failure(heap, Failure::new("Invalid", "expected Int buffer offset"));
    };
    let Ok(bytes) = heap.bytes(&args[3]) else {
        return render_failure(
            heap,
            Failure::new("Invalid", "expected Bytes for buffer write"),
        );
    };
    let Some(res) = devices.resources(device_id) else {
        return render_failure(heap, Failure::closed());
    };
    let Some(entry) = res.buffers.get(&buf_id) else {
        return render_failure(
            heap,
            Failure::new("Closed", "stale or destroyed graphics buffer"),
        );
    };
    let offset = match validate_buffer_write(entry.meta(), offset_raw, bytes.len()) {
        Ok(offset) => offset,
        Err(error) => return render_failure(heap, error),
    };
    let byte_len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    if !bytes.is_empty()
        && let Err(error) = gpu.checked(|| gpu.queue.write_buffer(&entry.buffer, offset, bytes))
    {
        return render_failure(heap, error);
    }
    devices.stats.record_buffer_write(byte_len);
    ok(heap, Value::Unit)
}

pub(super) fn copy_buffer(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    args: &[Value],
) -> Result<Value, Error> {
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let src_id = match require_child(heap, &args[1], BUFFER, device_id, "buffer") {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let dst_id = match require_child(heap, &args[2], BUFFER, device_id, "buffer") {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let copy = match parse_buffer_copy(heap, &args[3]) {
        Ok(copy) => copy,
        Err(error) => return render_failure(heap, error),
    };
    let Some(res) = devices.resources(device_id) else {
        return render_failure(heap, Failure::closed());
    };
    let Some(src) = res.buffers.get(&src_id) else {
        return render_failure(
            heap,
            Failure::new("Closed", "stale or destroyed source graphics buffer"),
        );
    };
    let Some(dst) = res.buffers.get(&dst_id) else {
        return render_failure(
            heap,
            Failure::new("Closed", "stale or destroyed destination graphics buffer"),
        );
    };
    if let Err(error) = validate_buffer_copy(src_id == dst_id, src.meta(), dst.meta(), copy) {
        return render_failure(heap, error);
    }
    if copy.size == 0 {
        return ok(heap, Value::Unit);
    }
    let command = match gpu.checked(|| {
        let mut encoder = gpu
            .device
            .create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
        encoder.copy_buffer_to_buffer(
            &src.buffer,
            copy.src_offset,
            &dst.buffer,
            copy.dst_offset,
            copy.size,
        );
        encoder.finish()
    }) {
        Ok(cmd) => cmd,
        Err(error) => return render_failure(heap, error),
    };
    if let Err(error) = gpu.submit(command) {
        return render_failure(heap, error);
    }
    devices.stats.record_buffer_copy(copy.size);
    ok(heap, Value::Unit)
}

pub(super) fn write_texture(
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
    let transfer = match parse_texture_transfer(heap, &args[2]) {
        Ok(t) => t,
        Err(error) => return render_failure(heap, error),
    };
    let Ok(bytes) = heap.bytes(&args[3]) else {
        return render_failure(
            heap,
            Failure::new("Invalid", "expected Bytes for texture write"),
        );
    };
    let Some(res) = devices.resources(device_id) else {
        return render_failure(heap, Failure::closed());
    };
    let Some(tex) = res.textures.get(&tex_id) else {
        return render_failure(
            heap,
            Failure::new("Closed", "stale or destroyed graphics texture"),
        );
    };
    let non_empty = match validate_texture_write(tex.meta(), transfer, bytes.len()) {
        Ok(non_empty) => non_empty,
        Err(error) => return render_failure(heap, error),
    };
    let byte_len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    if non_empty
        && let Err(error) = gpu.checked(|| {
            gpu.queue.write_texture(
                wgpu::TexelCopyTextureInfo {
                    texture: &tex.texture,
                    mip_level: transfer.region.mip_level,
                    origin: wgpu::Origin3d {
                        x: transfer.region.x,
                        y: transfer.region.y,
                        z: 0,
                    },
                    aspect: wgpu::TextureAspect::All,
                },
                bytes,
                wgpu::TexelCopyBufferLayout {
                    offset: transfer.offset,
                    bytes_per_row: Some(transfer.bytes_per_row),
                    rows_per_image: Some(transfer.region.height),
                },
                wgpu::Extent3d {
                    width: transfer.region.width,
                    height: transfer.region.height,
                    depth_or_array_layers: 1,
                },
            );
        })
    {
        return render_failure(heap, error);
    }
    devices.stats.record_texture_write(byte_len);
    ok(heap, Value::Unit)
}

pub(super) fn copy_buffer_texture(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    dir: CopyDirection,
    args: &[Value],
) -> Result<Value, Error> {
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let (buf_arg, tex_arg) = match dir {
        CopyDirection::BufferToTexture => (&args[1], &args[2]),
        CopyDirection::TextureToBuffer => (&args[2], &args[1]),
    };
    let buf_id = match require_child(heap, buf_arg, BUFFER, device_id, "buffer") {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let tex_id = match require_child(heap, tex_arg, TEXTURE, device_id, "texture") {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let transfer = match parse_texture_transfer(heap, &args[3]) {
        Ok(t) => t,
        Err(error) => return render_failure(heap, error),
    };
    let Some(res) = devices.resources(device_id) else {
        return render_failure(heap, Failure::closed());
    };
    let Some(buf) = res.buffers.get(&buf_id) else {
        return render_failure(
            heap,
            Failure::new("Closed", "stale or destroyed graphics buffer"),
        );
    };
    let Some(tex) = res.textures.get(&tex_id) else {
        return render_failure(
            heap,
            Failure::new("Closed", "stale or destroyed graphics texture"),
        );
    };
    let non_empty = match validate_buffer_texture_copy(dir, buf.meta(), tex.meta(), transfer) {
        Ok(non_empty) => non_empty,
        Err(error) => return render_failure(heap, error),
    };
    if !non_empty {
        return ok(heap, Value::Unit);
    }
    let copy_bytes = u64::from(transfer.region.width)
        .saturating_mul(u64::from(transfer.region.height))
        .saturating_mul(u64::from(tex.format.bpp));
    let command = match gpu.checked(|| {
        let mut encoder = gpu
            .device
            .create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
        let buf_info = wgpu::TexelCopyBufferInfo {
            buffer: &buf.buffer,
            layout: wgpu::TexelCopyBufferLayout {
                offset: transfer.offset,
                bytes_per_row: Some(transfer.bytes_per_row),
                rows_per_image: Some(transfer.region.height),
            },
        };
        let tex_info = wgpu::TexelCopyTextureInfo {
            texture: &tex.texture,
            mip_level: transfer.region.mip_level,
            origin: wgpu::Origin3d {
                x: transfer.region.x,
                y: transfer.region.y,
                z: 0,
            },
            aspect: wgpu::TextureAspect::All,
        };
        let extent = wgpu::Extent3d {
            width: transfer.region.width,
            height: transfer.region.height,
            depth_or_array_layers: 1,
        };
        match dir {
            CopyDirection::BufferToTexture => {
                encoder.copy_buffer_to_texture(buf_info, tex_info, extent);
            }
            CopyDirection::TextureToBuffer => {
                encoder.copy_texture_to_buffer(tex_info, buf_info, extent);
            }
        }
        encoder.finish()
    }) {
        Ok(cmd) => cmd,
        Err(error) => return render_failure(heap, error),
    };
    if let Err(error) = gpu.submit(command) {
        return render_failure(heap, error);
    }
    devices.stats.record_texture_copy(copy_bytes);
    ok(heap, Value::Unit)
}
