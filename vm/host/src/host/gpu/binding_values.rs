//! Flick `Value` parsing for WGSL shader modules, bind group layouts, pipeline
//! layouts, bind groups, and device pipeline limits.

use flick_vm_core::{Heap, Value};

use super::super::error_map::{expect_bool, list_slice, record_field};
use super::Failure;
use super::table::BindingKind;
use super::transfers::require_child;
use super::values::{BUFFER, SAMPLER, TEXTURE_VIEW, int_field, non_negative_u32, non_negative_u64};

pub(super) const SHADER_MODULE: &str = "$vm_gpu_shader_module";
pub(super) const BIND_GROUP_LAYOUT: &str = "$vm_gpu_bind_group_layout";
pub(super) const PIPELINE_LAYOUT: &str = "$vm_gpu_pipeline_layout";
pub(super) const BIND_GROUP: &str = "$vm_gpu_bind_group";
pub(super) const RENDER_PIPELINE: &str = "$vm_gpu_render_pipeline";

#[derive(Clone, Copy, Debug)]
pub(super) struct DevicePipelineLimits {
    pub(super) max_bind_groups: u32,
    pub(super) max_bindings_per_bind_group: u32,
    pub(super) max_uniform_buffers_per_shader_stage: u32,
    pub(super) max_sampled_textures_per_shader_stage: u32,
    pub(super) max_samplers_per_shader_stage: u32,
    pub(super) max_uniform_buffer_binding_size: u32,
    pub(super) min_uniform_buffer_offset_alignment: u32,
    pub(super) max_vertex_buffers: u32,
    pub(super) max_vertex_attributes: u32,
    pub(super) max_vertex_buffer_array_stride: u32,
    pub(super) max_color_attachments: u32,
}

impl DevicePipelineLimits {
    pub(super) fn from_wgpu(limits: &wgpu::Limits) -> Self {
        Self {
            max_bind_groups: limits.max_bind_groups,
            max_bindings_per_bind_group: limits.max_bindings_per_bind_group,
            max_uniform_buffers_per_shader_stage: limits.max_uniform_buffers_per_shader_stage,
            max_sampled_textures_per_shader_stage: limits.max_sampled_textures_per_shader_stage,
            max_samplers_per_shader_stage: limits.max_samplers_per_shader_stage,
            max_uniform_buffer_binding_size: limits.max_uniform_buffer_binding_size,
            min_uniform_buffer_offset_alignment: limits.min_uniform_buffer_offset_alignment,
            max_vertex_buffers: limits.max_vertex_buffers,
            max_vertex_attributes: limits.max_vertex_attributes,
            max_vertex_buffer_array_stride: limits.max_vertex_buffer_array_stride,
            max_color_attachments: limits.max_color_attachments,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct ShaderModuleSpec {
    pub(super) label: String,
    pub(super) source: String,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct BindGroupLayoutSlotSpec {
    pub(super) binding: u32,
    pub(super) visibility: wgpu::ShaderStages,
    pub(super) kind: BindingKind,
}

#[derive(Clone, Debug)]
pub(super) struct BindGroupLayoutSpec {
    pub(super) label: String,
    pub(super) entries: Vec<BindGroupLayoutSlotSpec>,
}

#[derive(Clone, Debug)]
pub(super) struct PipelineLayoutSpec {
    pub(super) label: String,
    pub(super) layout_ids: Vec<i64>,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum BindingResourceSpec {
    Buffer {
        buffer_id: i64,
        offset: u64,
        size: u64,
    },
    TextureView(i64),
    Sampler(i64),
}

impl BindingResourceSpec {
    pub(super) const fn kind(self) -> BindingKind {
        match self {
            Self::Buffer { .. } => BindingKind::UniformBuffer,
            Self::TextureView(_) => BindingKind::Texture2D,
            Self::Sampler(_) => BindingKind::Sampler,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct BindGroupEntrySpec {
    pub(super) binding: u32,
    pub(super) resource: BindingResourceSpec,
}

#[derive(Clone, Debug)]
pub(super) struct BindGroupSpec {
    pub(super) label: String,
    pub(super) layout_id: i64,
    pub(super) entries: Vec<BindGroupEntrySpec>,
}

pub(super) fn string_field(heap: &Heap, rec: &Value, name: &str) -> Result<String, Failure> {
    let val = record_field(heap, rec, name)
        .map_err(|_| Failure::new("Invalid", format!("missing {name}")))?;
    heap.string(val)
        .map(str::to_owned)
        .map_err(|_| Failure::new("Invalid", format!("invalid string field {name}")))
}

pub(super) fn bool_field(heap: &Heap, rec: &Value, name: &str) -> Result<bool, Failure> {
    record_field(heap, rec, name)
        .and_then(expect_bool)
        .map_err(|_| Failure::new("Invalid", format!("invalid boolean field {name}")))
}

pub(super) fn tag_field<'a>(
    heap: &'a Heap,
    rec: &'a Value,
    name: &str,
) -> Result<&'a str, Failure> {
    let val = record_field(heap, rec, name)
        .map_err(|_| Failure::new("Invalid", format!("missing {name}")))?;
    heap.tag(val)
        .map_err(|_| Failure::new("Invalid", format!("invalid {name}")))
}

pub(super) fn parse_shader_module_descriptor(
    heap: &Heap,
    desc: &Value,
) -> Result<ShaderModuleSpec, Failure> {
    Ok(ShaderModuleSpec {
        label: string_field(heap, desc, "label")?,
        source: string_field(heap, desc, "source")?,
    })
}

fn parse_shader_stage(tag: &str) -> Result<wgpu::ShaderStages, Failure> {
    match tag {
        "Vm.Graphics.Core.ShaderStage.StageVertex" => Ok(wgpu::ShaderStages::VERTEX),
        "Vm.Graphics.Core.ShaderStage.StageFragment" => Ok(wgpu::ShaderStages::FRAGMENT),
        "Vm.Graphics.Core.ShaderStage.StageVertexFragment" => {
            Ok(wgpu::ShaderStages::VERTEX_FRAGMENT)
        }
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported shader stage {other}"),
        )),
    }
}

fn parse_binding_type(tag: &str) -> Result<BindingKind, Failure> {
    match tag {
        "Vm.Graphics.Core.BindingType.UniformBuffer" => Ok(BindingKind::UniformBuffer),
        "Vm.Graphics.Core.BindingType.Texture2D" => Ok(BindingKind::Texture2D),
        "Vm.Graphics.Core.BindingType.SamplerBinding" => Ok(BindingKind::Sampler),
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported binding type {other}"),
        )),
    }
}

pub(super) fn parse_bind_group_layout_descriptor(
    heap: &Heap,
    desc: &Value,
) -> Result<BindGroupLayoutSpec, Failure> {
    let label = string_field(heap, desc, "label")?;
    let entries_val = record_field(heap, desc, "entries")
        .map_err(|_| Failure::new("Invalid", "missing bind group layout entries"))?;
    let items = list_slice(heap, entries_val)
        .map_err(|_| Failure::new("Invalid", "invalid bind group layout entries list"))?;
    let mut entries = Vec::with_capacity(items.len());
    for item in items {
        let binding = non_negative_u32(int_field(heap, item, "binding")?, "binding")?;
        let visibility = parse_shader_stage(tag_field(heap, item, "visibility")?)?;
        let kind = parse_binding_type(tag_field(heap, item, "binding_type")?)?;
        entries.push(BindGroupLayoutSlotSpec {
            binding,
            visibility,
            kind,
        });
    }
    Ok(BindGroupLayoutSpec { label, entries })
}

pub(super) fn parse_pipeline_layout_descriptor(
    heap: &Heap,
    desc: &Value,
    device_id: i64,
) -> Result<PipelineLayoutSpec, Failure> {
    let label = string_field(heap, desc, "label")?;
    let layouts_val = record_field(heap, desc, "bind_group_layouts")
        .map_err(|_| Failure::new("Invalid", "missing bind_group_layouts"))?;
    let items = list_slice(heap, layouts_val)
        .map_err(|_| Failure::new("Invalid", "invalid bind_group_layouts list"))?;
    let mut layout_ids = Vec::with_capacity(items.len());
    for item in items {
        let id = require_child(
            heap,
            item,
            BIND_GROUP_LAYOUT,
            device_id,
            "bind group layout",
        )?;
        layout_ids.push(id);
    }
    Ok(PipelineLayoutSpec { label, layout_ids })
}

fn parse_binding_resource(
    heap: &Heap,
    val: &Value,
    device_id: i64,
) -> Result<BindingResourceSpec, Failure> {
    let tag = heap
        .tag(val)
        .map_err(|_| Failure::new("Invalid", "invalid binding resource"))?;
    match tag {
        "Vm.Graphics.Core.BindingResource.BufferResource" => {
            let rec = heap
                .field(val, 0)
                .map_err(|_| Failure::new("Invalid", "malformed BufferResource"))?;
            let buf_val = record_field(heap, rec, "buffer")
                .map_err(|_| Failure::new("Invalid", "missing buffer in BufferResource"))?;
            let buffer_id = require_child(heap, buf_val, BUFFER, device_id, "buffer")?;
            let offset = non_negative_u64(int_field(heap, rec, "offset")?, "offset")?;
            let size = non_negative_u64(int_field(heap, rec, "size")?, "size")?;
            Ok(BindingResourceSpec::Buffer {
                buffer_id,
                offset,
                size,
            })
        }
        "Vm.Graphics.Core.BindingResource.TextureViewResource" => {
            let view_val = heap
                .field(val, 0)
                .map_err(|_| Failure::new("Invalid", "malformed TextureViewResource"))?;
            let view_id = require_child(heap, view_val, TEXTURE_VIEW, device_id, "texture view")?;
            Ok(BindingResourceSpec::TextureView(view_id))
        }
        "Vm.Graphics.Core.BindingResource.SamplerResource" => {
            let sampler_val = heap
                .field(val, 0)
                .map_err(|_| Failure::new("Invalid", "malformed SamplerResource"))?;
            let sampler_id = require_child(heap, sampler_val, SAMPLER, device_id, "sampler")?;
            Ok(BindingResourceSpec::Sampler(sampler_id))
        }
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported binding resource {other}"),
        )),
    }
}

pub(super) fn parse_bind_group_descriptor(
    heap: &Heap,
    desc: &Value,
    device_id: i64,
) -> Result<BindGroupSpec, Failure> {
    let label = string_field(heap, desc, "label")?;
    let layout_val = record_field(heap, desc, "layout")
        .map_err(|_| Failure::new("Invalid", "missing bind group layout"))?;
    let layout_id = require_child(
        heap,
        layout_val,
        BIND_GROUP_LAYOUT,
        device_id,
        "bind group layout",
    )?;
    let entries_val = record_field(heap, desc, "entries")
        .map_err(|_| Failure::new("Invalid", "missing bind group entries"))?;
    let items = list_slice(heap, entries_val)
        .map_err(|_| Failure::new("Invalid", "invalid bind group entries list"))?;
    let mut entries = Vec::with_capacity(items.len());
    for item in items {
        let binding = non_negative_u32(int_field(heap, item, "binding")?, "binding")?;
        let res_val = record_field(heap, item, "resource")
            .map_err(|_| Failure::new("Invalid", "missing binding resource"))?;
        let resource = parse_binding_resource(heap, res_val, device_id)?;
        entries.push(BindGroupEntrySpec { binding, resource });
    }
    Ok(BindGroupSpec {
        label,
        layout_id,
        entries,
    })
}
