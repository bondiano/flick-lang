//! WGSL shader module, bind group layout, pipeline layout, and bind group
//! creation and destruction on the native `wgpu` host.

use std::borrow::Cow;
use std::num::NonZeroU64;

use flick_vm_core::{Error, Heap, Value};

use super::super::error_map::ok;
use super::binding_values::{
    BIND_GROUP, BIND_GROUP_LAYOUT, BindingResourceSpec, DevicePipelineLimits, PIPELINE_LAYOUT,
    SHADER_MODULE, parse_bind_group_descriptor, parse_bind_group_layout_descriptor,
    parse_pipeline_layout_descriptor, parse_shader_module_descriptor,
};
use super::pipeline_validate::{
    validate_bind_group_layout_spec, validate_bind_group_slots, validate_label,
    validate_pipeline_layout_spec, validate_shader_module_spec, validate_texture_view_binding,
    validate_uniform_binding,
};
use super::table::{
    BindGroupEntry, BindGroupLayoutEntry, BindingKind, PipelineLayoutEntry, RetainedBinding,
    ShaderModuleEntry,
};
use super::values::{child_handle, construct_child_handle};
use super::{Devices, Failure, next_handle_id, render_failure};

pub(super) fn optional_label(label: &str) -> Option<&str> {
    (!label.is_empty()).then_some(label)
}

pub(super) fn create_shader_module(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    desc: &Value,
) -> Result<Value, Error> {
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let spec = match parse_shader_module_descriptor(heap, desc) {
        Ok(spec) => spec,
        Err(error) => return render_failure(heap, error),
    };
    if let Err(error) = validate_shader_module_spec(&spec) {
        return render_failure(heap, error);
    }
    if let Err(error) = devices.check_resource_allocation(device_id, 0) {
        return render_failure(heap, error);
    }
    let handle_id = match next_handle_id() {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let module = match gpu.checked(|| {
        gpu.device
            .create_shader_module(wgpu::ShaderModuleDescriptor {
                label: optional_label(&spec.label),
                source: wgpu::ShaderSource::Wgsl(Cow::Borrowed(&spec.source)),
            })
    }) {
        Ok(module) => module,
        Err(mut error) => {
            if !spec.label.is_empty() && !error.message.contains(&spec.label) {
                error.message = format!("shader '{}': {}", spec.label, error.message);
            }
            return render_failure(heap, error);
        }
    };
    if let Some(res) = devices.resources_mut(device_id) {
        res.insert_shader_module(handle_id, ShaderModuleEntry { module });
    }
    let result = construct_child_handle(heap, SHADER_MODULE, device_id, handle_id)
        .and_then(|value| ok(heap, value));
    if result.is_err()
        && let Some(res) = devices.resources_mut(device_id)
    {
        res.remove_shader_module(handle_id);
    }
    result
}

pub(super) fn create_bind_group_layout(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    desc: &Value,
) -> Result<Value, Error> {
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let limits = DevicePipelineLimits::from_wgpu(&gpu.device.limits());
    let spec = match parse_bind_group_layout_descriptor(heap, desc) {
        Ok(spec) => spec,
        Err(error) => return render_failure(heap, error),
    };
    let slots = match validate_bind_group_layout_spec(&spec, &limits) {
        Ok(slots) => slots,
        Err(error) => return render_failure(heap, error),
    };
    if let Err(error) = devices.check_resource_allocation(device_id, 0) {
        return render_failure(heap, error);
    }
    let handle_id = match next_handle_id() {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let entries: Vec<wgpu::BindGroupLayoutEntry> = spec
        .entries
        .iter()
        .map(|entry| wgpu::BindGroupLayoutEntry {
            binding: entry.binding,
            visibility: entry.visibility,
            ty: match entry.kind {
                BindingKind::UniformBuffer => wgpu::BindingType::Buffer {
                    ty: wgpu::BufferBindingType::Uniform,
                    has_dynamic_offset: false,
                    min_binding_size: None,
                },
                BindingKind::Texture2D => wgpu::BindingType::Texture {
                    sample_type: wgpu::TextureSampleType::Float { filterable: true },
                    view_dimension: wgpu::TextureViewDimension::D2,
                    multisampled: false,
                },
                BindingKind::Sampler => {
                    wgpu::BindingType::Sampler(wgpu::SamplerBindingType::Filtering)
                }
            },
            count: None,
        })
        .collect();
    let layout = match gpu.checked(|| {
        gpu.device
            .create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
                label: optional_label(&spec.label),
                entries: &entries,
            })
    }) {
        Ok(layout) => layout,
        Err(error) => return render_failure(heap, error),
    };
    if let Some(res) = devices.resources_mut(device_id) {
        res.insert_bind_group_layout(handle_id, BindGroupLayoutEntry { layout, slots });
    }
    let result = construct_child_handle(heap, BIND_GROUP_LAYOUT, device_id, handle_id)
        .and_then(|value| ok(heap, value));
    if result.is_err()
        && let Some(res) = devices.resources_mut(device_id)
    {
        res.remove_bind_group_layout(handle_id);
    }
    result
}

pub(super) fn create_pipeline_layout(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    desc: &Value,
) -> Result<Value, Error> {
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let limits = DevicePipelineLimits::from_wgpu(&gpu.device.limits());
    let spec = match parse_pipeline_layout_descriptor(heap, desc, device_id) {
        Ok(spec) => spec,
        Err(error) => return render_failure(heap, error),
    };
    if let Err(error) = validate_pipeline_layout_spec(&spec, &limits) {
        return render_failure(heap, error);
    }
    if let Err(error) = devices.check_resource_allocation(device_id, 0) {
        return render_failure(heap, error);
    }
    let retained_layouts: Vec<wgpu::BindGroupLayout> = {
        let Some(res) = devices.resources(device_id) else {
            return render_failure(heap, Failure::closed());
        };
        let mut layouts = Vec::with_capacity(spec.layout_ids.len());
        for id in &spec.layout_ids {
            let Some(entry) = res.bind_group_layouts.get(id) else {
                return render_failure(
                    heap,
                    Failure::new("Closed", "stale or destroyed graphics bind group layout"),
                );
            };
            layouts.push(entry.layout.clone());
        }
        layouts
    };
    let handle_id = match next_handle_id() {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let refs: Vec<&wgpu::BindGroupLayout> = retained_layouts.iter().collect();
    let layout = match gpu.checked(|| {
        gpu.device
            .create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
                label: optional_label(&spec.label),
                bind_group_layouts: &refs,
                push_constant_ranges: &[],
            })
    }) {
        Ok(layout) => layout,
        Err(error) => return render_failure(heap, error),
    };
    if let Some(res) = devices.resources_mut(device_id) {
        res.insert_pipeline_layout(
            handle_id,
            PipelineLayoutEntry {
                layout,
                retained_layouts,
            },
        );
    }
    let result = construct_child_handle(heap, PIPELINE_LAYOUT, device_id, handle_id)
        .and_then(|value| ok(heap, value));
    if result.is_err()
        && let Some(res) = devices.resources_mut(device_id)
    {
        res.remove_pipeline_layout(handle_id);
    }
    result
}

enum ResolvedBinding {
    Buffer {
        binding: u32,
        buffer: wgpu::Buffer,
        offset: u64,
        size: NonZeroU64,
    },
    TextureView {
        binding: u32,
        view: wgpu::TextureView,
    },
    Sampler {
        binding: u32,
        sampler: wgpu::Sampler,
    },
}

fn resolve_bind_group_entries(
    devices: &Devices,
    device_id: i64,
    spec: &super::binding_values::BindGroupSpec,
    limits: &DevicePipelineLimits,
) -> Result<(wgpu::BindGroupLayout, Vec<ResolvedBinding>), Failure> {
    let res = devices.resources(device_id).ok_or_else(Failure::closed)?;
    let layout_entry = res
        .bind_group_layouts
        .get(&spec.layout_id)
        .ok_or_else(|| Failure::new("Closed", "stale or destroyed graphics bind group layout"))?;
    let provided: Vec<(u32, BindingKind)> = spec
        .entries
        .iter()
        .map(|e| (e.binding, e.resource.kind()))
        .collect();
    validate_bind_group_slots(&layout_entry.slots, &provided)?;
    let mut resolved = Vec::with_capacity(spec.entries.len());
    for entry in &spec.entries {
        match entry.resource {
            BindingResourceSpec::Buffer {
                buffer_id,
                offset,
                size,
            } => {
                let buf = res
                    .buffers
                    .get(&buffer_id)
                    .ok_or_else(|| Failure::new("Closed", "stale or destroyed graphics buffer"))?;
                validate_uniform_binding(entry.binding, buf.meta(), offset, size, limits)?;
                let nz = NonZeroU64::new(size).expect("validated positive uniform size");
                resolved.push(ResolvedBinding::Buffer {
                    binding: entry.binding,
                    buffer: buf.buffer.clone(),
                    offset,
                    size: nz,
                });
            }
            BindingResourceSpec::TextureView(view_id) => {
                let view = res.texture_views.get(&view_id).ok_or_else(|| {
                    Failure::new("Closed", "stale or destroyed graphics texture view")
                })?;
                validate_texture_view_binding(entry.binding, view.format, view.usage)?;
                resolved.push(ResolvedBinding::TextureView {
                    binding: entry.binding,
                    view: view.view.clone(),
                });
            }
            BindingResourceSpec::Sampler(sampler_id) => {
                let sampler = res
                    .samplers
                    .get(&sampler_id)
                    .ok_or_else(|| Failure::new("Closed", "stale or destroyed graphics sampler"))?;
                resolved.push(ResolvedBinding::Sampler {
                    binding: entry.binding,
                    sampler: sampler.sampler.clone(),
                });
            }
        }
    }
    Ok((layout_entry.layout.clone(), resolved))
}

pub(super) fn create_bind_group(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    desc: &Value,
) -> Result<Value, Error> {
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let limits = DevicePipelineLimits::from_wgpu(&gpu.device.limits());
    let spec = match parse_bind_group_descriptor(heap, desc, device_id) {
        Ok(spec) => spec,
        Err(error) => return render_failure(heap, error),
    };
    if let Err(error) = validate_label(&spec.label, "bind group label") {
        return render_failure(heap, error);
    }
    if let Err(error) = devices.check_resource_allocation(device_id, 0) {
        return render_failure(heap, error);
    }
    let (retained_layout, resolved) =
        match resolve_bind_group_entries(devices, device_id, &spec, &limits) {
            Ok(pair) => pair,
            Err(error) => return render_failure(heap, error),
        };
    let handle_id = match next_handle_id() {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let wgpu_entries: Vec<wgpu::BindGroupEntry<'_>> = resolved
        .iter()
        .map(|item| match item {
            ResolvedBinding::Buffer {
                binding,
                buffer,
                offset,
                size,
            } => wgpu::BindGroupEntry {
                binding: *binding,
                resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding {
                    buffer,
                    offset: *offset,
                    size: Some(*size),
                }),
            },
            ResolvedBinding::TextureView { binding, view } => wgpu::BindGroupEntry {
                binding: *binding,
                resource: wgpu::BindingResource::TextureView(view),
            },
            ResolvedBinding::Sampler { binding, sampler } => wgpu::BindGroupEntry {
                binding: *binding,
                resource: wgpu::BindingResource::Sampler(sampler),
            },
        })
        .collect();
    let bind_group = match gpu.checked(|| {
        gpu.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: optional_label(&spec.label),
            layout: &retained_layout,
            entries: &wgpu_entries,
        })
    }) {
        Ok(bg) => bg,
        Err(error) => return render_failure(heap, error),
    };
    let mut referenced_buffers = Vec::new();
    let mut referenced_views = Vec::new();
    let mut referenced_samplers = Vec::new();
    for entry in &spec.entries {
        match entry.resource {
            BindingResourceSpec::Buffer { buffer_id, .. } => referenced_buffers.push(buffer_id),
            BindingResourceSpec::TextureView(view_id) => referenced_views.push(view_id),
            BindingResourceSpec::Sampler(sampler_id) => referenced_samplers.push(sampler_id),
        }
    }
    let retained_resources = resolved
        .into_iter()
        .map(|item| match item {
            ResolvedBinding::Buffer { buffer, .. } => RetainedBinding::Buffer(buffer),
            ResolvedBinding::TextureView { view, .. } => RetainedBinding::TextureView(view),
            ResolvedBinding::Sampler { sampler, .. } => RetainedBinding::Sampler(sampler),
        })
        .collect();
    if let Some(res) = devices.resources_mut(device_id) {
        res.insert_bind_group(
            handle_id,
            BindGroupEntry {
                bind_group,
                retained_layout,
                retained_resources,
                referenced_buffers,
                referenced_views,
                referenced_samplers,
            },
        );
    }
    let result = construct_child_handle(heap, BIND_GROUP, device_id, handle_id)
        .and_then(|value| ok(heap, value));
    if result.is_err()
        && let Some(res) = devices.resources_mut(device_id)
    {
        res.remove_bind_group(handle_id);
    }
    result
}

pub(super) fn destroy_shader_module(
    heap: &Heap,
    devices: &mut Devices,
    handle: &Value,
) -> Result<Value, Error> {
    let (device_id, id) = child_handle(heap, handle, SHADER_MODULE)?;
    if let Some(res) = devices.resources_mut(device_id) {
        res.remove_shader_module(id);
    }
    Ok(Value::Unit)
}

pub(super) fn destroy_bind_group_layout(
    heap: &Heap,
    devices: &mut Devices,
    handle: &Value,
) -> Result<Value, Error> {
    let (device_id, id) = child_handle(heap, handle, BIND_GROUP_LAYOUT)?;
    if let Some(res) = devices.resources_mut(device_id) {
        res.remove_bind_group_layout(id);
    }
    Ok(Value::Unit)
}

pub(super) fn destroy_pipeline_layout(
    heap: &Heap,
    devices: &mut Devices,
    handle: &Value,
) -> Result<Value, Error> {
    let (device_id, id) = child_handle(heap, handle, PIPELINE_LAYOUT)?;
    if let Some(res) = devices.resources_mut(device_id) {
        res.remove_pipeline_layout(id);
    }
    Ok(Value::Unit)
}

pub(super) fn destroy_bind_group(
    heap: &Heap,
    devices: &mut Devices,
    handle: &Value,
) -> Result<Value, Error> {
    let (device_id, id) = child_handle(heap, handle, BIND_GROUP)?;
    if let Some(res) = devices.resources_mut(device_id) {
        res.remove_bind_group(id);
    }
    Ok(Value::Unit)
}
