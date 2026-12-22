//! Pure pre-submission validation for recorded GPU command batches. Runs in
//! full before any `wgpu::CommandEncoder` or `wgpu::Queue::submit` call so any
//! rejection submits zero partial GPU work.

#[path = "command_validate_pass.rs"]
mod pass;

use std::collections::BTreeSet;
use std::ops::Range;

use self::pass::{
    validate_bind_group, validate_buffer_slice, validate_color_attachment,
    validate_depth_attachment, validate_draw, validate_draw_indexed, validate_scissor,
    validate_viewport,
};
use super::Failure;
use super::command_values::{
    CommandBufferSpec, MAX_COMMAND_BUFFERS_PER_BATCH, MAX_COMMANDS_PER_BATCH, MAX_PASSES_PER_BATCH,
    RecordedCmdSpec, RecordedPassSpec,
};
use super::table::DeviceResources;
use super::values::{BufferMeta, FormatSpec, non_negative_u32};

#[derive(Clone, Copy, Debug)]
pub(super) struct CommandLimits {
    pub(super) color_attachments: u32,
    pub(super) bind_groups: u32,
    pub(super) vertex_buffers: u32,
}

impl CommandLimits {
    pub(super) fn from_wgpu(limits: &wgpu::Limits) -> Self {
        Self {
            color_attachments: limits.max_color_attachments,
            bind_groups: limits.max_bind_groups,
            vertex_buffers: limits.max_vertex_buffers,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ViewMeta {
    pub(super) width: u32,
    pub(super) height: u32,
    pub(super) mip_level_count: u32,
    pub(super) format: FormatSpec,
    pub(super) usage: wgpu::TextureUsages,
}

#[derive(Clone, Debug)]
pub(super) struct PipelineMeta {
    pub(super) color_formats: Vec<wgpu::TextureFormat>,
    pub(super) depth_format: Option<wgpu::TextureFormat>,
    pub(super) vertex_buffer_count: usize,
    pub(super) topology: wgpu::PrimitiveTopology,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct BindGroupMeta<'a> {
    pub(super) buffers: &'a [i64],
    pub(super) views: &'a [i64],
    pub(super) samplers: &'a [i64],
}

pub(super) trait ResourceCatalog {
    fn buffer(&self, id: i64) -> Option<BufferMeta>;
    fn texture_view(&self, id: i64) -> Option<ViewMeta>;
    fn sampler_exists(&self, id: i64) -> bool;
    fn bind_group(&self, id: i64) -> Option<BindGroupMeta<'_>>;
    fn render_pipeline(&self, id: i64) -> Option<PipelineMeta>;
    fn frame(&self, id: i64) -> Result<ViewMeta, Failure>;
}

impl ResourceCatalog for DeviceResources {
    fn buffer(&self, id: i64) -> Option<BufferMeta> {
        self.buffers.get(&id).map(super::table::BufferEntry::meta)
    }

    fn texture_view(&self, id: i64) -> Option<ViewMeta> {
        self.texture_views.get(&id).map(|v| ViewMeta {
            width: v.width,
            height: v.height,
            mip_level_count: v.mip_level_count,
            format: v.format,
            usage: v.usage,
        })
    }

    fn sampler_exists(&self, id: i64) -> bool {
        self.samplers.contains_key(&id)
    }

    fn bind_group(&self, id: i64) -> Option<BindGroupMeta<'_>> {
        self.bind_groups.get(&id).map(|bg| BindGroupMeta {
            buffers: &bg.referenced_buffers,
            views: &bg.referenced_views,
            samplers: &bg.referenced_samplers,
        })
    }

    fn render_pipeline(&self, id: i64) -> Option<PipelineMeta> {
        self.render_pipelines.get(&id).map(|p| PipelineMeta {
            color_formats: p.color_formats.clone(),
            depth_format: p.depth_format,
            vertex_buffer_count: p.vertex_buffer_count,
            topology: p.topology,
        })
    }

    fn frame(&self, _id: i64) -> Result<ViewMeta, Failure> {
        Err(Failure::new("Closed", "closed or foreign window or frame"))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ValidatedColorTarget {
    TextureView(i64),
    Frame(i64),
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ValidatedColorAttachment {
    pub(super) target: ValidatedColorTarget,
    pub(super) load: wgpu::LoadOp<wgpu::Color>,
    pub(super) store: wgpu::StoreOp,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ValidatedDepthAttachment {
    pub(super) view_id: i64,
    pub(super) load: wgpu::LoadOp<f32>,
    pub(super) store: wgpu::StoreOp,
}

#[derive(Clone, Debug)]
pub(super) enum ValidatedCommand {
    SetViewport {
        x: f32,
        y: f32,
        width: f32,
        height: f32,
        min_depth: f32,
        max_depth: f32,
    },
    SetScissorRect {
        x: u32,
        y: u32,
        width: u32,
        height: u32,
    },
    SetPipeline(i64),
    SetBindGroup {
        index: u32,
        bind_group_id: i64,
    },
    SetVertexBuffer {
        slot: u32,
        buffer_id: i64,
        start: u64,
        end: u64,
    },
    SetIndexBuffer {
        buffer_id: i64,
        format: wgpu::IndexFormat,
        start: u64,
        end: u64,
    },
    Draw {
        vertices: Range<u32>,
        instances: Range<u32>,
    },
    DrawIndexed {
        indices: Range<u32>,
        base_vertex: i32,
        instances: Range<u32>,
    },
}

#[derive(Clone, Debug)]
pub(super) struct ValidatedPass {
    pub(super) color_attachments: Vec<ValidatedColorAttachment>,
    pub(super) depth_stencil: Option<ValidatedDepthAttachment>,
    pub(super) commands: Vec<ValidatedCommand>,
}

#[derive(Clone, Debug)]
pub(super) struct ValidatedCommandBuffer {
    pub(super) passes: Vec<ValidatedPass>,
}

struct PassContext {
    width: u32,
    height: u32,
    color_formats: Vec<wgpu::TextureFormat>,
    depth_format: Option<wgpu::TextureFormat>,
    attachment_views: BTreeSet<i64>,
}

#[derive(Clone, Copy)]
struct BoundIndex {
    format: wgpu::IndexFormat,
    byte_len: u64,
}

#[derive(Default)]
struct PassState {
    active_pipeline: Option<PipelineMeta>,
    bound_vertex_slots: BTreeSet<u32>,
    bound_index: Option<BoundIndex>,
}

fn validate_set_vertex_buffer(
    slot: i32,
    buffer_id: i64,
    slice: super::command_values::BufferSliceSpec,
    catalog: &dyn ResourceCatalog,
    limits: &CommandLimits,
    state: &mut PassState,
) -> Result<ValidatedCommand, Failure> {
    let slot_u32 = non_negative_u32(slot, "vertex buffer slot")?;
    if slot_u32 >= limits.vertex_buffers {
        return Err(Failure::new(
            "Invalid",
            format!(
                "vertex buffer slot {slot_u32} exceeds device max_vertex_buffers ({})",
                limits.vertex_buffers
            ),
        ));
    }
    let buf = catalog
        .buffer(buffer_id)
        .ok_or_else(|| Failure::new("Closed", "stale or destroyed vertex buffer"))?;
    if !buf.usage.contains(wgpu::BufferUsages::VERTEX) {
        return Err(Failure::new(
            "Invalid",
            "vertex buffer lacks BufferVertex usage",
        ));
    }
    if buf.mapped {
        return Err(Failure::new(
            "Invalid",
            "vertex buffer has a pending readback",
        ));
    }
    let (start, end) = validate_buffer_slice(buf.size, slice, wgpu::VERTEX_ALIGNMENT, "vertex")?;
    state.bound_vertex_slots.insert(slot_u32);
    Ok(ValidatedCommand::SetVertexBuffer {
        slot: slot_u32,
        buffer_id,
        start,
        end,
    })
}

fn validate_set_index_buffer(
    buffer_id: i64,
    format: wgpu::IndexFormat,
    slice: super::command_values::BufferSliceSpec,
    catalog: &dyn ResourceCatalog,
    state: &mut PassState,
) -> Result<ValidatedCommand, Failure> {
    let buf = catalog
        .buffer(buffer_id)
        .ok_or_else(|| Failure::new("Closed", "stale or destroyed index buffer"))?;
    if !buf.usage.contains(wgpu::BufferUsages::INDEX) {
        return Err(Failure::new(
            "Invalid",
            "index buffer lacks BufferIndex usage",
        ));
    }
    if buf.mapped {
        return Err(Failure::new(
            "Invalid",
            "index buffer has a pending readback",
        ));
    }
    let align: u64 = match format {
        wgpu::IndexFormat::Uint16 => 2,
        wgpu::IndexFormat::Uint32 => 4,
    };
    let (start, end) = validate_buffer_slice(buf.size, slice, align, "index")?;
    state.bound_index = Some(BoundIndex {
        format,
        byte_len: end - start,
    });
    Ok(ValidatedCommand::SetIndexBuffer {
        buffer_id,
        format,
        start,
        end,
    })
}

fn validate_command(
    cmd: RecordedCmdSpec,
    catalog: &dyn ResourceCatalog,
    ctx: &PassContext,
    limits: &CommandLimits,
    state: &mut PassState,
) -> Result<ValidatedCommand, Failure> {
    match cmd {
        RecordedCmdSpec::SetViewport(vp) => validate_viewport(vp, ctx),
        RecordedCmdSpec::SetScissorRect(sc) => validate_scissor(sc, ctx),
        RecordedCmdSpec::SetPipeline(pipe_id) => {
            let pipe = catalog
                .render_pipeline(pipe_id)
                .ok_or_else(|| Failure::new("Closed", "stale or destroyed render pipeline"))?;
            if pipe.color_formats != ctx.color_formats {
                return Err(Failure::new(
                    "Invalid",
                    "render pipeline color target formats do not match render pass attachments",
                ));
            }
            if pipe.depth_format != ctx.depth_format {
                return Err(Failure::new(
                    "Invalid",
                    "render pipeline depth format does not match render pass depth attachment",
                ));
            }
            state.active_pipeline = Some(pipe);
            Ok(ValidatedCommand::SetPipeline(pipe_id))
        }
        RecordedCmdSpec::SetBindGroup {
            index,
            bind_group_id,
        } => validate_bind_group(index, bind_group_id, catalog, ctx, limits),
        RecordedCmdSpec::SetVertexBuffer {
            slot,
            buffer_id,
            slice,
        } => validate_set_vertex_buffer(slot, buffer_id, slice, catalog, limits, state),
        RecordedCmdSpec::SetIndexBuffer {
            buffer_id,
            format,
            slice,
        } => validate_set_index_buffer(buffer_id, format, slice, catalog, state),
        RecordedCmdSpec::Draw(args) => validate_draw(args, state),
        RecordedCmdSpec::DrawIndexed(args) => validate_draw_indexed(args, state),
    }
}

fn validate_pass(
    pass: &RecordedPassSpec,
    catalog: &dyn ResourceCatalog,
    limits: &CommandLimits,
) -> Result<ValidatedPass, Failure> {
    let desc = &pass.descriptor;
    if desc.color_attachments.is_empty() && desc.depth_stencil.is_none() {
        return Err(Failure::new(
            "Invalid",
            "render pass must have at least one color or depth attachment",
        ));
    }
    if desc.color_attachments.len() > limits.color_attachments as usize {
        return Err(Failure::new(
            "Invalid",
            format!(
                "render pass color attachment count {} exceeds device max_color_attachments ({})",
                desc.color_attachments.len(),
                limits.color_attachments
            ),
        ));
    }
    let mut dims = None;
    let mut seen_views = BTreeSet::new();
    let mut seen_frame = false;
    let mut color_attachments = Vec::with_capacity(desc.color_attachments.len());
    let mut color_formats = Vec::with_capacity(desc.color_attachments.len());
    for &ca in &desc.color_attachments {
        let (validated_ca, fmt) =
            validate_color_attachment(ca, catalog, &mut dims, &mut seen_views, &mut seen_frame)?;
        color_attachments.push(validated_ca);
        color_formats.push(fmt);
    }
    let (depth_stencil, depth_format) = match desc.depth_stencil {
        Some(ds) => {
            let (validated_ds, fmt) =
                validate_depth_attachment(ds, catalog, &mut dims, &mut seen_views)?;
            (Some(validated_ds), Some(fmt))
        }
        None => (None, None),
    };
    let (width, height) = dims.expect("render pass has at least one attachment");
    let ctx = PassContext {
        width,
        height,
        color_formats,
        depth_format,
        attachment_views: seen_views,
    };
    let mut state = PassState::default();
    let mut commands = Vec::with_capacity(pass.commands.len());
    for &cmd in &pass.commands {
        commands.push(validate_command(cmd, catalog, &ctx, limits, &mut state)?);
    }
    Ok(ValidatedPass {
        color_attachments,
        depth_stencil,
        commands,
    })
}

pub(super) fn validate_batch(
    queue_device_id: i64,
    batch: &[CommandBufferSpec],
    catalog: &dyn ResourceCatalog,
    limits: &CommandLimits,
) -> Result<Vec<ValidatedCommandBuffer>, Failure> {
    if batch.len() > MAX_COMMAND_BUFFERS_PER_BATCH {
        return Err(Failure::new(
            "Invalid",
            format!(
                "submission batch has {} command buffers, exceeding limit of {MAX_COMMAND_BUFFERS_PER_BATCH}",
                batch.len()
            ),
        ));
    }
    let mut total_passes: usize = 0;
    let mut total_cmds: usize = 0;
    let mut out = Vec::with_capacity(batch.len());
    for cb in batch {
        if cb.device_id != queue_device_id {
            return Err(Failure::new(
                "Invalid",
                "command buffer belongs to a different graphics device",
            ));
        }
        total_passes = total_passes.saturating_add(cb.passes.len());
        if total_passes > MAX_PASSES_PER_BATCH {
            return Err(Failure::new(
                "Invalid",
                format!("submission batch exceeds limit of {MAX_PASSES_PER_BATCH} render passes"),
            ));
        }
        let mut passes = Vec::with_capacity(cb.passes.len());
        for pass in &cb.passes {
            total_cmds = total_cmds.saturating_add(pass.commands.len());
            if total_cmds > MAX_COMMANDS_PER_BATCH {
                return Err(Failure::new(
                    "Invalid",
                    format!("submission batch exceeds limit of {MAX_COMMANDS_PER_BATCH} commands"),
                ));
            }
            passes.push(validate_pass(pass, catalog, limits)?);
        }
        out.push(ValidatedCommandBuffer { passes });
    }
    Ok(out)
}
