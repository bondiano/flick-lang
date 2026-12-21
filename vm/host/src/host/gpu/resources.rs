//! GPU buffer, texture, texture-view, and sampler creation and destruction.

use flick_vm_core::{Error, Heap, Value};

use super::super::error_map::ok;
use super::table::{BufferEntry, SamplerEntry, TextureEntry, TextureViewEntry};
use super::values::{
    BUFFER, SAMPLER, TEXTURE, TEXTURE_VIEW, child_handle, construct_child_handle,
    parse_buffer_descriptor, parse_sampler_descriptor, parse_texture_descriptor,
    parse_texture_view_descriptor,
};
use super::{Devices, Failure, next_handle_id, render_failure};

pub(super) fn create_buffer(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    desc: &Value,
) -> Result<Value, Error> {
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let max_buffer = gpu.device.limits().max_buffer_size;
    let spec = match parse_buffer_descriptor(heap, desc, max_buffer) {
        Ok(spec) => spec,
        Err(error) => return render_failure(heap, error),
    };
    if let Err(error) = devices.check_resource_allocation(device_id, spec.size) {
        return render_failure(heap, error);
    }
    let handle_id = match next_handle_id() {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let buffer = match gpu.checked(|| {
        gpu.device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size: spec.size,
            usage: spec.usage,
            mapped_at_creation: false,
        })
    }) {
        Ok(buffer) => buffer,
        Err(error) => return render_failure(heap, error),
    };
    let entry = BufferEntry {
        buffer,
        size: spec.size,
        usage: spec.usage,
        mapped: false,
    };
    if let Some(res) = devices.resources_mut(device_id) {
        res.insert_buffer(handle_id, entry);
    }
    let result = construct_child_handle(heap, BUFFER, device_id, handle_id)
        .and_then(|value| ok(heap, value));
    if result.is_err()
        && let Some(res) = devices.resources_mut(device_id)
    {
        res.remove_buffer(handle_id);
    }
    result
}

pub(super) fn create_texture(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    desc: &Value,
) -> Result<Value, Error> {
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let max_dim = gpu.device.limits().max_texture_dimension_2d;
    let spec = match parse_texture_descriptor(heap, desc, max_dim) {
        Ok(spec) => spec,
        Err(error) => return render_failure(heap, error),
    };
    if let Err(error) = devices.check_resource_allocation(device_id, spec.bytes) {
        return render_failure(heap, error);
    }
    let handle_id = match next_handle_id() {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let (texture, default_view) = match gpu.checked(|| {
        let texture = gpu.device.create_texture(&wgpu::TextureDescriptor {
            label: None,
            size: wgpu::Extent3d {
                width: spec.width,
                height: spec.height,
                depth_or_array_layers: 1,
            },
            mip_level_count: spec.mip_level_count,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: spec.format.format,
            usage: spec.usage,
            view_formats: &[],
        });
        let default_view = texture.create_view(&wgpu::TextureViewDescriptor::default());
        (texture, default_view)
    }) {
        Ok(pair) => pair,
        Err(error) => return render_failure(heap, error),
    };
    let entry = TextureEntry {
        texture,
        default_view,
        width: spec.width,
        height: spec.height,
        mip_level_count: spec.mip_level_count,
        format: spec.format,
        usage: spec.usage,
        bytes: spec.bytes,
    };
    if let Some(res) = devices.resources_mut(device_id) {
        res.insert_texture(handle_id, entry);
    }
    let result = construct_child_handle(heap, TEXTURE, device_id, handle_id)
        .and_then(|value| ok(heap, value));
    if result.is_err()
        && let Some(res) = devices.resources_mut(device_id)
    {
        res.remove_texture(handle_id);
    }
    result
}

pub(super) fn create_texture_view(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    texture_val: &Value,
    desc: &Value,
) -> Result<Value, Error> {
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let Ok((owner_device, tex_id)) = child_handle(heap, texture_val, TEXTURE) else {
        return render_failure(heap, Failure::new("Invalid", "expected a graphics texture"));
    };
    if owner_device != device_id {
        return render_failure(
            heap,
            Failure::new("Invalid", "texture belongs to a different graphics device"),
        );
    }
    if let Err(error) = devices.check_resource_allocation(device_id, 0) {
        return render_failure(heap, error);
    }
    let (view, width, height, mip_level_count, format, usage) = {
        let Some(res) = devices.resources(device_id) else {
            return render_failure(heap, Failure::closed());
        };
        let Some(tex) = res.textures.get(&tex_id) else {
            return render_failure(
                heap,
                Failure::new("Closed", "stale or destroyed graphics texture"),
            );
        };
        let spec = match parse_texture_view_descriptor(heap, desc, tex.mip_level_count) {
            Ok(spec) => spec,
            Err(error) => return render_failure(heap, error),
        };
        let view = match gpu.checked(|| {
            tex.texture.create_view(&wgpu::TextureViewDescriptor {
                label: None,
                format: None,
                dimension: Some(wgpu::TextureViewDimension::D2),
                usage: None,
                aspect: wgpu::TextureAspect::All,
                base_mip_level: spec.base_mip_level,
                mip_level_count: spec.mip_level_count,
                base_array_layer: 0,
                array_layer_count: Some(1),
            })
        }) {
            Ok(view) => view,
            Err(error) => return render_failure(heap, error),
        };
        let view_mips = spec
            .mip_level_count
            .unwrap_or_else(|| tex.mip_level_count.saturating_sub(spec.base_mip_level));
        let view_width = if spec.base_mip_level >= 32 {
            1
        } else {
            (tex.width >> spec.base_mip_level).max(1)
        };
        let view_height = if spec.base_mip_level >= 32 {
            1
        } else {
            (tex.height >> spec.base_mip_level).max(1)
        };
        (
            view,
            view_width,
            view_height,
            view_mips,
            tex.format,
            tex.usage,
        )
    };
    let handle_id = match next_handle_id() {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    if let Some(res) = devices.resources_mut(device_id) {
        res.insert_texture_view(
            handle_id,
            TextureViewEntry {
                view,
                texture_id: tex_id,
                width,
                height,
                mip_level_count,
                format,
                usage,
            },
        );
    }
    let result = construct_child_handle(heap, TEXTURE_VIEW, device_id, handle_id)
        .and_then(|value| ok(heap, value));
    if result.is_err()
        && let Some(res) = devices.resources_mut(device_id)
    {
        res.remove_texture_view(handle_id);
    }
    result
}

pub(super) fn create_sampler(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    desc: &Value,
) -> Result<Value, Error> {
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let spec = match parse_sampler_descriptor(heap, desc) {
        Ok(spec) => spec,
        Err(error) => return render_failure(heap, error),
    };
    if let Err(error) = devices.check_resource_allocation(device_id, 0) {
        return render_failure(heap, error);
    }
    let handle_id = match next_handle_id() {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let sampler = match gpu.checked(|| {
        gpu.device.create_sampler(&wgpu::SamplerDescriptor {
            label: None,
            address_mode_u: spec.address_mode_u,
            address_mode_v: spec.address_mode_v,
            address_mode_w: wgpu::AddressMode::ClampToEdge,
            mag_filter: spec.mag_filter,
            min_filter: spec.min_filter,
            mipmap_filter: spec.mipmap_filter,
            ..Default::default()
        })
    }) {
        Ok(sampler) => sampler,
        Err(error) => return render_failure(heap, error),
    };
    if let Some(res) = devices.resources_mut(device_id) {
        res.insert_sampler(handle_id, SamplerEntry { sampler });
    }
    let result = construct_child_handle(heap, SAMPLER, device_id, handle_id)
        .and_then(|value| ok(heap, value));
    if result.is_err()
        && let Some(res) = devices.resources_mut(device_id)
    {
        res.remove_sampler(handle_id);
    }
    result
}

pub(super) fn destroy_buffer(
    heap: &Heap,
    devices: &mut Devices,
    handle: &Value,
) -> Result<Value, Error> {
    let (device_id, buf_id) = child_handle(heap, handle, BUFFER)?;
    if let Some(res) = devices.resources_mut(device_id) {
        res.remove_buffer(buf_id);
    }
    Ok(Value::Unit)
}

pub(super) fn destroy_texture(
    heap: &Heap,
    devices: &mut Devices,
    handle: &Value,
) -> Result<Value, Error> {
    let (device_id, tex_id) = child_handle(heap, handle, TEXTURE)?;
    if let Some(res) = devices.resources_mut(device_id) {
        res.remove_texture(tex_id);
    }
    Ok(Value::Unit)
}

pub(super) fn destroy_texture_view(
    heap: &Heap,
    devices: &mut Devices,
    handle: &Value,
) -> Result<Value, Error> {
    let (device_id, view_id) = child_handle(heap, handle, TEXTURE_VIEW)?;
    if let Some(res) = devices.resources_mut(device_id) {
        res.remove_texture_view(view_id);
    }
    Ok(Value::Unit)
}

pub(super) fn destroy_sampler(
    heap: &Heap,
    devices: &mut Devices,
    handle: &Value,
) -> Result<Value, Error> {
    let (device_id, sampler_id) = child_handle(heap, handle, SAMPLER)?;
    if let Some(res) = devices.resources_mut(device_id) {
        res.remove_sampler(sampler_id);
    }
    Ok(Value::Unit)
}
