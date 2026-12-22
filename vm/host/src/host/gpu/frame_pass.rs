//! Deferred render passes resolved for window presentation.
//!
//! Surface textures are acquired strictly on the OS event-loop thread inside
//! `Viewport::redraw`, so validated passes targeting a `Vm.Graphics.Frame` are
//! converted into cloned `wgpu` handles (`ResolvedFramePass`) plus an RAII
//! completion guard (`DeferredSeq`) that marks its submission complete whether
//! the frame is presented, discarded, abandoned, resized, or closed.

use std::ops::Range;
use std::sync::Arc;

use super::command_validate::{
    ValidatedColorTarget, ValidatedCommand, ValidatedCommandBuffer, ValidatedPass,
};
use super::native::Status;
use super::table::DeviceResources;

/// Completion guard for a deferred window-frame submission. Dropping it marks
/// its submission sequence complete so `submission_done` /
/// `on_submitted_work_done` never stall on `Discard`, `Abandon`, `Resize`, or
/// `Close`.
#[derive(Debug)]
pub(crate) struct DeferredSeq {
    status: Arc<Status>,
    seq: u64,
}

impl DeferredSeq {
    pub(super) const fn new(status: Arc<Status>, seq: u64) -> Self {
        Self { status, seq }
    }

    pub(crate) const fn seq(&self) -> u64 {
        self.seq
    }

    #[cfg(test)]
    pub(crate) fn test_pair() -> (Self, DeferredSeqProbe) {
        let status = Arc::new(Status::default());
        let seq = status.reserve_seq().expect("reserve test seq");
        status.mark_submitted(seq);
        let probe = DeferredSeqProbe {
            status: status.clone(),
            seq,
        };
        (Self { status, seq }, probe)
    }
}

impl Drop for DeferredSeq {
    fn drop(&mut self) {
        self.status.mark_completed(self.seq);
    }
}

#[cfg(test)]
pub(crate) struct DeferredSeqProbe {
    status: Arc<Status>,
    seq: u64,
}

#[cfg(test)]
impl DeferredSeqProbe {
    pub(crate) fn is_complete(&self) -> bool {
        self.status
            .is_seq_complete(self.seq)
            .expect("known test seq")
    }
}

/// Color target of a deferred frame render pass.
#[derive(Clone, Debug)]
pub(crate) enum ResolvedColorTarget {
    Surface,
    View(wgpu::TextureView),
}

#[derive(Clone, Debug)]
pub(crate) struct ResolvedColorAttachment {
    pub(crate) target: ResolvedColorTarget,
    pub(crate) load: wgpu::LoadOp<wgpu::Color>,
    pub(crate) store: wgpu::StoreOp,
}

#[derive(Clone, Debug)]
pub(crate) struct ResolvedDepthAttachment {
    pub(crate) view: wgpu::TextureView,
    pub(crate) load: wgpu::LoadOp<f32>,
    pub(crate) store: wgpu::StoreOp,
}

#[derive(Clone, Debug)]
pub(crate) enum ResolvedCommand {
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
    SetPipeline(wgpu::RenderPipeline),
    SetBindGroup {
        index: u32,
        bind_group: wgpu::BindGroup,
    },
    SetVertexBuffer {
        slot: u32,
        buffer: wgpu::Buffer,
        start: u64,
        end: u64,
    },
    SetIndexBuffer {
        buffer: wgpu::Buffer,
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

/// Validated render pass holding cloned `wgpu` handles ready to encode against
/// the surface view acquired on the OS event-loop thread.
#[derive(Clone, Debug)]
pub(crate) struct ResolvedFramePass {
    pub(crate) color_attachments: Vec<ResolvedColorAttachment>,
    pub(crate) depth_stencil: Option<ResolvedDepthAttachment>,
    pub(crate) commands: Vec<ResolvedCommand>,
}

const _: () = {
    const fn assert_send_clone<T: Send + Clone>() {}
    assert_send_clone::<ResolvedFramePass>();
};

pub(crate) fn clear_pass(color: wgpu::Color) -> ResolvedFramePass {
    ResolvedFramePass {
        color_attachments: vec![ResolvedColorAttachment {
            target: ResolvedColorTarget::Surface,
            load: wgpu::LoadOp::Clear(color),
            store: wgpu::StoreOp::Store,
        }],
        depth_stencil: None,
        commands: Vec::new(),
    }
}

fn resolve_command(cmd: &ValidatedCommand, res: &DeviceResources) -> ResolvedCommand {
    match cmd {
        ValidatedCommand::SetViewport {
            x,
            y,
            width,
            height,
            min_depth,
            max_depth,
        } => ResolvedCommand::SetViewport {
            x: *x,
            y: *y,
            width: *width,
            height: *height,
            min_depth: *min_depth,
            max_depth: *max_depth,
        },
        ValidatedCommand::SetScissorRect {
            x,
            y,
            width,
            height,
        } => ResolvedCommand::SetScissorRect {
            x: *x,
            y: *y,
            width: *width,
            height: *height,
        },
        ValidatedCommand::SetPipeline(id) => {
            ResolvedCommand::SetPipeline(res.render_pipelines[id].pipeline.clone())
        }
        ValidatedCommand::SetBindGroup {
            index,
            bind_group_id,
        } => ResolvedCommand::SetBindGroup {
            index: *index,
            bind_group: res.bind_groups[bind_group_id].bind_group.clone(),
        },
        ValidatedCommand::SetVertexBuffer {
            slot,
            buffer_id,
            start,
            end,
        } => ResolvedCommand::SetVertexBuffer {
            slot: *slot,
            buffer: res.buffers[buffer_id].buffer.clone(),
            start: *start,
            end: *end,
        },
        ValidatedCommand::SetIndexBuffer {
            buffer_id,
            format,
            start,
            end,
        } => ResolvedCommand::SetIndexBuffer {
            buffer: res.buffers[buffer_id].buffer.clone(),
            format: *format,
            start: *start,
            end: *end,
        },
        ValidatedCommand::Draw {
            vertices,
            instances,
        } => ResolvedCommand::Draw {
            vertices: vertices.clone(),
            instances: instances.clone(),
        },
        ValidatedCommand::DrawIndexed {
            indices,
            base_vertex,
            instances,
        } => ResolvedCommand::DrawIndexed {
            indices: indices.clone(),
            base_vertex: *base_vertex,
            instances: instances.clone(),
        },
    }
}

fn resolve_pass(pass: &ValidatedPass, res: &DeviceResources) -> ResolvedFramePass {
    let color_attachments = pass
        .color_attachments
        .iter()
        .map(|ca| ResolvedColorAttachment {
            target: match ca.target {
                ValidatedColorTarget::Frame(_) => ResolvedColorTarget::Surface,
                ValidatedColorTarget::TextureView(id) => {
                    ResolvedColorTarget::View(res.texture_views[&id].view.clone())
                }
            },
            load: ca.load,
            store: ca.store,
        })
        .collect();
    let depth_stencil = pass.depth_stencil.map(|ds| ResolvedDepthAttachment {
        view: res.texture_views[&ds.view_id].view.clone(),
        load: ds.load,
        store: ds.store,
    });
    let commands = pass
        .commands
        .iter()
        .map(|cmd| resolve_command(cmd, res))
        .collect();
    ResolvedFramePass {
        color_attachments,
        depth_stencil,
        commands,
    }
}

pub(super) fn resolve_frame_passes(
    batch: &[ValidatedCommandBuffer],
    res: &DeviceResources,
) -> Vec<ResolvedFramePass> {
    let total: usize = batch.iter().map(|cb| cb.passes.len()).sum();
    let mut out = Vec::with_capacity(total);
    for cb in batch {
        for pass in &cb.passes {
            out.push(resolve_pass(pass, res));
        }
    }
    out
}

fn encode_one_pass(
    encoder: &mut wgpu::CommandEncoder,
    surface_view: &wgpu::TextureView,
    pass: &ResolvedFramePass,
) {
    let color_attachments: Vec<Option<wgpu::RenderPassColorAttachment<'_>>> = pass
        .color_attachments
        .iter()
        .map(|ca| {
            let view = match &ca.target {
                ResolvedColorTarget::Surface => surface_view,
                ResolvedColorTarget::View(view) => view,
            };
            Some(wgpu::RenderPassColorAttachment {
                view,
                depth_slice: None,
                resolve_target: None,
                ops: wgpu::Operations {
                    load: ca.load,
                    store: ca.store,
                },
            })
        })
        .collect();
    let depth_stencil_attachment =
        pass.depth_stencil
            .as_ref()
            .map(|ds| wgpu::RenderPassDepthStencilAttachment {
                view: &ds.view,
                depth_ops: Some(wgpu::Operations {
                    load: ds.load,
                    store: ds.store,
                }),
                stencil_ops: None,
            });
    let mut rpass = encoder.begin_render_pass(&wgpu::RenderPassDescriptor {
        label: None,
        color_attachments: &color_attachments,
        depth_stencil_attachment,
        ..Default::default()
    });
    for cmd in &pass.commands {
        match cmd {
            ResolvedCommand::SetViewport {
                x,
                y,
                width,
                height,
                min_depth,
                max_depth,
            } => rpass.set_viewport(*x, *y, *width, *height, *min_depth, *max_depth),
            ResolvedCommand::SetScissorRect {
                x,
                y,
                width,
                height,
            } => rpass.set_scissor_rect(*x, *y, *width, *height),
            ResolvedCommand::SetPipeline(pipeline) => rpass.set_pipeline(pipeline),
            ResolvedCommand::SetBindGroup { index, bind_group } => {
                rpass.set_bind_group(*index, bind_group, &[]);
            }
            ResolvedCommand::SetVertexBuffer {
                slot,
                buffer,
                start,
                end,
            } => rpass.set_vertex_buffer(*slot, buffer.slice(*start..*end)),
            ResolvedCommand::SetIndexBuffer {
                buffer,
                format,
                start,
                end,
            } => rpass.set_index_buffer(buffer.slice(*start..*end), *format),
            ResolvedCommand::Draw {
                vertices,
                instances,
            } => rpass.draw(vertices.clone(), instances.clone()),
            ResolvedCommand::DrawIndexed {
                indices,
                base_vertex,
                instances,
            } => rpass.draw_indexed(indices.clone(), *base_vertex, instances.clone()),
        }
    }
}

pub(crate) fn encode_resolved_passes(
    device: &wgpu::Device,
    surface_view: &wgpu::TextureView,
    passes: &[ResolvedFramePass],
) -> wgpu::CommandBuffer {
    let mut encoder = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
    for pass in passes {
        encode_one_pass(&mut encoder, surface_view, pass);
    }
    encoder.finish()
}
