//! Pure validation for WGSL shader modules, bind group layouts, pipeline
//! layouts, bind groups, and render pipelines. Runs before any `wgpu` call so
//! invalid descriptors fail deterministically with typed errors without
//! requiring a physical adapter.

use std::collections::{BTreeMap, BTreeSet};

use super::Failure;
use super::binding_values::{
    BindGroupLayoutSpec, DevicePipelineLimits, PipelineLayoutSpec, ShaderModuleSpec,
};
use super::pipeline_values::RenderPipelineSpec;
use super::table::BindingKind;
use super::values::{BufferMeta, FormatSpec};

pub(super) const MAX_LABEL_BYTES: usize = 256;
pub(super) const MAX_WGSL_SOURCE_BYTES: usize = 1024 * 1024;
pub(super) const MAX_BINDINGS_PER_GROUP: usize = 64;

pub(super) fn validate_label(label: &str, field: &str) -> Result<(), Failure> {
    if label.len() > MAX_LABEL_BYTES {
        return Err(Failure::new(
            "Invalid",
            format!("{field} exceeds {MAX_LABEL_BYTES} bytes"),
        ));
    }
    if label.contains('\0') {
        return Err(Failure::new(
            "Invalid",
            format!("{field} cannot contain null bytes"),
        ));
    }
    Ok(())
}

pub(super) fn validate_entry_point(name: &str, stage: &str) -> Result<(), Failure> {
    if name.is_empty() {
        return Err(Failure::new(
            "Invalid",
            format!("{stage} entry_point cannot be empty"),
        ));
    }
    validate_label(name, &format!("{stage} entry_point"))
}

pub(super) fn validate_shader_module_spec(spec: &ShaderModuleSpec) -> Result<(), Failure> {
    validate_label(&spec.label, "shader label")?;
    if spec.source.trim().is_empty() {
        return Err(Failure::new(
            "Invalid",
            "WGSL shader source cannot be empty",
        ));
    }
    if spec.source.len() > MAX_WGSL_SOURCE_BYTES {
        return Err(Failure::new(
            "Invalid",
            "WGSL shader source exceeds 1 MiB limit",
        ));
    }
    if spec.source.contains('\0') {
        return Err(Failure::new(
            "Invalid",
            "WGSL shader source cannot contain null bytes",
        ));
    }
    Ok(())
}

#[derive(Default)]
struct StageBindingCounts {
    uniforms: u32,
    textures: u32,
    samplers: u32,
}

impl StageBindingCounts {
    fn add(&mut self, kind: BindingKind, limits: &DevicePipelineLimits) -> Result<(), Failure> {
        match kind {
            BindingKind::UniformBuffer => {
                self.uniforms = self.uniforms.saturating_add(1);
                if self.uniforms > limits.max_uniform_buffers_per_shader_stage {
                    return Err(Failure::new(
                        "Invalid",
                        "bind group layout exceeds max_uniform_buffers_per_shader_stage",
                    ));
                }
            }
            BindingKind::Texture2D => {
                self.textures = self.textures.saturating_add(1);
                if self.textures > limits.max_sampled_textures_per_shader_stage {
                    return Err(Failure::new(
                        "Invalid",
                        "bind group layout exceeds max_sampled_textures_per_shader_stage",
                    ));
                }
            }
            BindingKind::Sampler => {
                self.samplers = self.samplers.saturating_add(1);
                if self.samplers > limits.max_samplers_per_shader_stage {
                    return Err(Failure::new(
                        "Invalid",
                        "bind group layout exceeds max_samplers_per_shader_stage",
                    ));
                }
            }
        }
        Ok(())
    }
}

pub(super) fn validate_bind_group_layout_spec(
    spec: &BindGroupLayoutSpec,
    limits: &DevicePipelineLimits,
) -> Result<BTreeMap<u32, BindingKind>, Failure> {
    validate_label(&spec.label, "bind group layout label")?;
    let max_entries = MAX_BINDINGS_PER_GROUP.min(limits.max_bindings_per_bind_group as usize);
    if spec.entries.len() > max_entries {
        return Err(Failure::new(
            "Invalid",
            format!("bind group layout exceeds maximum of {max_entries} bindings"),
        ));
    }
    let mut slots = BTreeMap::new();
    let mut vertex_counts = StageBindingCounts::default();
    let mut fragment_counts = StageBindingCounts::default();
    for entry in &spec.entries {
        if entry.binding >= limits.max_bindings_per_bind_group {
            return Err(Failure::new(
                "Invalid",
                format!(
                    "binding index {} exceeds max_bindings_per_bind_group ({})",
                    entry.binding, limits.max_bindings_per_bind_group
                ),
            ));
        }
        if slots.insert(entry.binding, entry.kind).is_some() {
            return Err(Failure::new(
                "Invalid",
                format!(
                    "duplicate binding index {} in bind group layout",
                    entry.binding
                ),
            ));
        }
        if entry.visibility.contains(wgpu::ShaderStages::VERTEX) {
            vertex_counts.add(entry.kind, limits)?;
        }
        if entry.visibility.contains(wgpu::ShaderStages::FRAGMENT) {
            fragment_counts.add(entry.kind, limits)?;
        }
    }
    Ok(slots)
}

pub(super) fn validate_pipeline_layout_spec(
    spec: &PipelineLayoutSpec,
    limits: &DevicePipelineLimits,
) -> Result<(), Failure> {
    validate_label(&spec.label, "pipeline layout label")?;
    if spec.layout_ids.len() > limits.max_bind_groups as usize {
        return Err(Failure::new(
            "Invalid",
            format!(
                "pipeline layout bind group count {} exceeds device max_bind_groups ({})",
                spec.layout_ids.len(),
                limits.max_bind_groups
            ),
        ));
    }
    Ok(())
}

pub(super) fn validate_bind_group_slots(
    slots: &BTreeMap<u32, BindingKind>,
    provided: &[(u32, BindingKind)],
) -> Result<(), Failure> {
    let mut seen = BTreeSet::new();
    for &(binding, actual) in provided {
        if !seen.insert(binding) {
            return Err(Failure::new(
                "Invalid",
                format!("duplicate binding index {binding} in bind group"),
            ));
        }
        let Some(&expected) = slots.get(&binding) else {
            return Err(Failure::new(
                "Invalid",
                format!("binding {binding} is not declared in bind group layout"),
            ));
        };
        if expected != actual {
            return Err(Failure::new(
                "Invalid",
                format!(
                    "binding {binding} expects {}, got {}",
                    expected.label(),
                    actual.label()
                ),
            ));
        }
    }
    for &required in slots.keys() {
        if !seen.contains(&required) {
            return Err(Failure::new(
                "Invalid",
                format!("missing binding {required} required by bind group layout"),
            ));
        }
    }
    Ok(())
}

pub(super) fn validate_uniform_binding(
    binding: u32,
    buf: BufferMeta,
    offset: u64,
    size: u64,
    limits: &DevicePipelineLimits,
) -> Result<(), Failure> {
    if !buf.usage.contains(wgpu::BufferUsages::UNIFORM) {
        return Err(Failure::new(
            "Invalid",
            format!("buffer at binding {binding} lacks BufferUniform usage"),
        ));
    }
    if buf.mapped {
        return Err(Failure::new(
            "Invalid",
            format!("buffer at binding {binding} has a pending readback"),
        ));
    }
    if size == 0 {
        return Err(Failure::new(
            "Invalid",
            format!("uniform buffer size at binding {binding} must be positive"),
        ));
    }
    let align = u64::from(limits.min_uniform_buffer_offset_alignment.max(1));
    if !offset.is_multiple_of(align) {
        return Err(Failure::new(
            "Invalid",
            format!("uniform buffer offset at binding {binding} must be a multiple of {align}"),
        ));
    }
    let max_size = u64::from(limits.max_uniform_buffer_binding_size);
    if size > max_size {
        return Err(Failure::new(
            "Invalid",
            format!(
                "uniform buffer size {size} at binding {binding} exceeds max_uniform_buffer_binding_size ({max_size})"
            ),
        ));
    }
    let end = offset.checked_add(size).ok_or_else(|| {
        Failure::new(
            "Invalid",
            format!("uniform buffer range overflow at binding {binding}"),
        )
    })?;
    if end > buf.size {
        return Err(Failure::new(
            "Invalid",
            format!("uniform buffer binding range exceeds buffer size at binding {binding}"),
        ));
    }
    Ok(())
}

pub(super) fn validate_texture_view_binding(
    binding: u32,
    format: FormatSpec,
    usage: wgpu::TextureUsages,
) -> Result<(), Failure> {
    if !usage.contains(wgpu::TextureUsages::TEXTURE_BINDING) {
        return Err(Failure::new(
            "Invalid",
            format!("texture view at binding {binding} lacks TextureBinding usage"),
        ));
    }
    if !format.copyable {
        return Err(Failure::new(
            "Invalid",
            format!("depth texture view cannot be bound to color Texture2D slot {binding}"),
        ));
    }
    Ok(())
}

fn validate_vertex_buffers(
    buffers: &[super::pipeline_values::VertexBufferLayoutSpec],
    limits: &DevicePipelineLimits,
) -> Result<(), Failure> {
    if buffers.len() > limits.max_vertex_buffers as usize {
        return Err(Failure::new(
            "Invalid",
            format!(
                "vertex buffer count {} exceeds device max_vertex_buffers ({})",
                buffers.len(),
                limits.max_vertex_buffers
            ),
        ));
    }
    let max_stride = u64::from(limits.max_vertex_buffer_array_stride);
    let mut locations = BTreeSet::new();
    let mut total_attrs: usize = 0;
    for (slot, vb) in buffers.iter().enumerate() {
        if vb.array_stride > max_stride {
            return Err(Failure::new(
                "Invalid",
                format!(
                    "vertex buffer {slot} stride {} exceeds max_vertex_buffer_array_stride ({max_stride})",
                    vb.array_stride
                ),
            ));
        }
        if !vb.array_stride.is_multiple_of(wgpu::VERTEX_ALIGNMENT) {
            return Err(Failure::new(
                "Invalid",
                format!("vertex buffer {slot} stride must be a multiple of 4"),
            ));
        }
        for attr in &vb.attributes {
            if !attr.offset.is_multiple_of(wgpu::VERTEX_ALIGNMENT) {
                return Err(Failure::new(
                    "Invalid",
                    format!(
                        "vertex attribute at location {} offset must be a multiple of 4",
                        attr.shader_location
                    ),
                ));
            }
            let end = attr
                .offset
                .checked_add(attr.format_size)
                .ok_or_else(|| Failure::new("Invalid", "vertex attribute offset overflow"))?;
            let bound = if vb.array_stride > 0 {
                vb.array_stride
            } else {
                max_stride
            };
            if end > bound {
                return Err(Failure::new(
                    "Invalid",
                    format!(
                        "vertex attribute at location {} exceeds vertex buffer {slot} stride",
                        attr.shader_location
                    ),
                ));
            }
            if attr.shader_location >= limits.max_vertex_attributes {
                return Err(Failure::new(
                    "Invalid",
                    format!(
                        "vertex attribute location {} exceeds max_vertex_attributes ({})",
                        attr.shader_location, limits.max_vertex_attributes
                    ),
                ));
            }
            if !locations.insert(attr.shader_location) {
                return Err(Failure::new(
                    "Invalid",
                    format!("duplicate vertex shader_location {}", attr.shader_location),
                ));
            }
            total_attrs += 1;
        }
    }
    if total_attrs > limits.max_vertex_attributes as usize {
        return Err(Failure::new(
            "Invalid",
            format!(
                "vertex attribute count {total_attrs} exceeds max_vertex_attributes ({})",
                limits.max_vertex_attributes
            ),
        ));
    }
    Ok(())
}

pub(super) fn validate_render_pipeline_spec(
    spec: &RenderPipelineSpec,
    limits: &DevicePipelineLimits,
) -> Result<(), Failure> {
    validate_label(&spec.label, "render pipeline label")?;
    validate_entry_point(&spec.vertex.entry_point, "vertex")?;
    validate_vertex_buffers(&spec.vertex.buffers, limits)?;
    if spec.fragment.is_none() && spec.depth_stencil.is_none() {
        return Err(Failure::new(
            "Invalid",
            "render pipeline without a fragment stage requires depth_stencil state",
        ));
    }
    if let Some(frag) = &spec.fragment {
        validate_entry_point(&frag.entry_point, "fragment")?;
        if frag.targets.is_empty() {
            return Err(Failure::new(
                "Invalid",
                "fragment stage must declare at least one color target",
            ));
        }
        if frag.targets.len() > limits.max_color_attachments as usize {
            return Err(Failure::new(
                "Unsupported",
                format!(
                    "color target count {} exceeds max_color_attachments ({})",
                    frag.targets.len(),
                    limits.max_color_attachments
                ),
            ));
        }
        for target in &frag.targets {
            if !target.format.copyable {
                return Err(Failure::new(
                    "Invalid",
                    "depth format cannot be used as a color target",
                ));
            }
        }
    }
    if let Some(depth) = &spec.depth_stencil
        && depth.format.format != wgpu::TextureFormat::Depth24Plus
    {
        return Err(Failure::new(
            "Unsupported",
            "depth_stencil format must be Depth24Plus",
        ));
    }
    Ok(())
}
