//! Flick `Value` decoding for GPU queues, submission handles, and recorded
//! render-pass command batches (`Vm.Graphics.Commands`).

use flick_vm_core::{Error, Heap, Value};

use super::super::error_map::{
    expect_float, expect_int, handle_id, list_slice, option_some, record_field,
};
use super::binding_values::{BIND_GROUP, RENDER_PIPELINE};
use super::transfers::require_child;
use super::values::{BUFFER, TEXTURE_VIEW, child_handle, construct_child_handle, int_field};
use super::{Failure, QUEUE, device_id};

pub(super) const SUBMISSION: &str = "$vm_gpu_submission";
pub(super) const MAX_COMMAND_BUFFERS_PER_BATCH: usize = 64;
pub(super) const MAX_PASSES_PER_BATCH: usize = 256;
pub(super) const MAX_COMMANDS_PER_BATCH: usize = 16_384;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum LoadOpSpec<T> {
    Load,
    Clear(T),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum StoreOpSpec {
    Store,
    Discard,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct ColorSpec {
    pub(super) r: f64,
    pub(super) g: f64,
    pub(super) b: f64,
    pub(super) a: f64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ColorTargetSpec {
    TextureView(i64),
    Frame(i64),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct ColorAttachmentSpec {
    pub(super) target: ColorTargetSpec,
    pub(super) load_op: LoadOpSpec<ColorSpec>,
    pub(super) store_op: StoreOpSpec,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct DepthAttachmentSpec {
    pub(super) view_id: i64,
    pub(super) depth_load_op: LoadOpSpec<f64>,
    pub(super) depth_store_op: StoreOpSpec,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct RenderPassDescSpec {
    pub(super) color_attachments: Vec<ColorAttachmentSpec>,
    pub(super) depth_stencil: Option<DepthAttachmentSpec>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct ViewportSpec {
    pub(super) x: f64,
    pub(super) y: f64,
    pub(super) width: f64,
    pub(super) height: f64,
    pub(super) min_depth: f64,
    pub(super) max_depth: f64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ScissorSpec {
    pub(super) x: i32,
    pub(super) y: i32,
    pub(super) width: i32,
    pub(super) height: i32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct BufferSliceSpec {
    pub(super) offset: i32,
    pub(super) size: Option<i32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct DrawSpec {
    pub(super) vertex_count: i32,
    pub(super) instance_count: i32,
    pub(super) first_vertex: i32,
    pub(super) first_instance: i32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct DrawIndexedSpec {
    pub(super) index_count: i32,
    pub(super) instance_count: i32,
    pub(super) first_index: i32,
    pub(super) base_vertex: i32,
    pub(super) first_instance: i32,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum RecordedCmdSpec {
    SetViewport(ViewportSpec),
    SetScissorRect(ScissorSpec),
    SetPipeline(i64),
    SetBindGroup {
        index: i32,
        bind_group_id: i64,
    },
    SetVertexBuffer {
        slot: i32,
        buffer_id: i64,
        slice: BufferSliceSpec,
    },
    SetIndexBuffer {
        buffer_id: i64,
        format: wgpu::IndexFormat,
        slice: BufferSliceSpec,
    },
    Draw(DrawSpec),
    DrawIndexed(DrawIndexedSpec),
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct RecordedPassSpec {
    pub(super) descriptor: RenderPassDescSpec,
    pub(super) commands: Vec<RecordedCmdSpec>,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct CommandBufferSpec {
    pub(super) device_id: i64,
    pub(super) passes: Vec<RecordedPassSpec>,
}

pub(super) fn parse_queue_id(heap: &Heap, val: &Value) -> Result<i64, Failure> {
    handle_id(heap, val, QUEUE).map_err(|_| Failure::new("Invalid", "expected a graphics queue"))
}

pub(super) fn parse_submission(heap: &Heap, val: &Value) -> Result<(i64, u64), Failure> {
    let (dev_id, seq_i64) = child_handle(heap, val, SUBMISSION)
        .map_err(|_| Failure::new("Invalid", "expected a graphics submission"))?;
    if seq_i64 <= 0 {
        return Err(Failure::new("Invalid", "invalid GPU submission handle"));
    }
    Ok((dev_id, seq_i64.unsigned_abs()))
}

pub(super) fn construct_submission(heap: &mut Heap, dev_id: i64, seq: u64) -> Result<Value, Error> {
    let seq_i64 = i64::try_from(seq)
        .map_err(|_| Error::UnsupportedPrimitive("submission sequence overflow".into()))?;
    construct_child_handle(heap, SUBMISSION, dev_id, seq_i64)
}

fn float_field(heap: &Heap, rec: &Value, name: &str) -> Result<f64, Failure> {
    record_field(heap, rec, name)
        .and_then(expect_float)
        .map_err(|_| Failure::new("Invalid", format!("invalid float field {name}")))
}

fn parse_color(heap: &Heap, val: &Value) -> Result<ColorSpec, Failure> {
    Ok(ColorSpec {
        r: float_field(heap, val, "r")?,
        g: float_field(heap, val, "g")?,
        b: float_field(heap, val, "b")?,
        a: float_field(heap, val, "a")?,
    })
}

fn parse_store_op(heap: &Heap, rec: &Value, field: &str) -> Result<StoreOpSpec, Failure> {
    let val = record_field(heap, rec, field)
        .map_err(|_| Failure::new("Invalid", format!("missing {field}")))?;
    match heap
        .tag(val)
        .map_err(|_| Failure::new("Invalid", format!("invalid {field}")))?
    {
        "Vm.Graphics.Commands.StoreOp.Store" => Ok(StoreOpSpec::Store),
        "Vm.Graphics.Commands.StoreOp.Discard" => Ok(StoreOpSpec::Discard),
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported store op {other}"),
        )),
    }
}

fn parse_load_op<T>(
    heap: &Heap,
    rec: &Value,
    field: &str,
    parse_clear: impl FnOnce(&Heap, &Value) -> Result<T, Failure>,
) -> Result<LoadOpSpec<T>, Failure> {
    let val = record_field(heap, rec, field)
        .map_err(|_| Failure::new("Invalid", format!("missing {field}")))?;
    match heap
        .tag(val)
        .map_err(|_| Failure::new("Invalid", format!("invalid {field}")))?
    {
        "Vm.Graphics.Commands.LoadOp.Load" => Ok(LoadOpSpec::Load),
        "Vm.Graphics.Commands.LoadOp.Clear" => {
            let inner = heap
                .field(val, 0)
                .map_err(|_| Failure::new("Invalid", format!("malformed Clear in {field}")))?;
            Ok(LoadOpSpec::Clear(parse_clear(heap, inner)?))
        }
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported load op {other}"),
        )),
    }
}

fn parse_index_format(heap: &Heap, val: &Value) -> Result<wgpu::IndexFormat, Failure> {
    match heap
        .tag(val)
        .map_err(|_| Failure::new("Invalid", "invalid index format"))?
    {
        "Vm.Graphics.Commands.IndexFormat.IndexUint16" => Ok(wgpu::IndexFormat::Uint16),
        "Vm.Graphics.Commands.IndexFormat.IndexUint32" => Ok(wgpu::IndexFormat::Uint32),
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported index format {other}"),
        )),
    }
}

fn parse_buffer_slice(heap: &Heap, val: &Value) -> Result<BufferSliceSpec, Failure> {
    let offset = int_field(heap, val, "offset")?;
    let size_opt = record_field(heap, val, "size")
        .map_err(|_| Failure::new("Invalid", "missing buffer slice size"))?;
    let size = match option_some(heap, size_opt)
        .map_err(|_| Failure::new("Invalid", "invalid buffer slice size option"))?
    {
        Some(v) => Some(
            expect_int(v)
                .map_err(|_| Failure::new("Invalid", "invalid buffer slice size integer"))?,
        ),
        None => None,
    };
    Ok(BufferSliceSpec { offset, size })
}

fn parse_render_target(
    heap: &Heap,
    val: &Value,
    expected_device: i64,
) -> Result<ColorTargetSpec, Failure> {
    let tag = heap
        .tag(val)
        .map_err(|_| Failure::new("Invalid", "invalid render target"))?;
    match tag {
        "Vm.Graphics.Commands.RenderTarget.TextureViewTarget" => {
            let view_val = heap
                .field(val, 0)
                .map_err(|_| Failure::new("Invalid", "malformed TextureViewTarget"))?;
            Ok(ColorTargetSpec::TextureView(require_child(
                heap,
                view_val,
                TEXTURE_VIEW,
                expected_device,
                "texture view",
            )?))
        }
        "Vm.Graphics.Commands.RenderTarget.FrameTarget" => {
            let frame_val = heap
                .field(val, 0)
                .map_err(|_| Failure::new("Invalid", "malformed FrameTarget"))?;
            let frame_id = handle_id(heap, frame_val, "$vm_frame")
                .map_err(|_| Failure::new("Invalid", "expected a window frame"))?;
            Ok(ColorTargetSpec::Frame(frame_id))
        }
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported render target {other}"),
        )),
    }
}

fn parse_pass_descriptor(
    heap: &Heap,
    val: &Value,
    expected_device: i64,
) -> Result<RenderPassDescSpec, Failure> {
    let colors_val = record_field(heap, val, "color_attachments")
        .map_err(|_| Failure::new("Invalid", "missing color_attachments"))?;
    let color_items = list_slice(heap, colors_val)
        .map_err(|_| Failure::new("Invalid", "invalid color_attachments list"))?;
    let mut color_attachments = Vec::with_capacity(color_items.len());
    for item in color_items {
        let target_val = record_field(heap, item, "target")
            .map_err(|_| Failure::new("Invalid", "missing color attachment target"))?;
        let target = parse_render_target(heap, target_val, expected_device)?;
        let load_op = parse_load_op(heap, item, "load_op", parse_color)?;
        let store_op = parse_store_op(heap, item, "store_op")?;
        color_attachments.push(ColorAttachmentSpec {
            target,
            load_op,
            store_op,
        });
    }
    let depth_opt = record_field(heap, val, "depth_stencil")
        .map_err(|_| Failure::new("Invalid", "missing depth_stencil"))?;
    let depth_stencil = match option_some(heap, depth_opt)
        .map_err(|_| Failure::new("Invalid", "invalid depth_stencil option"))?
    {
        Some(ds) => {
            let view_val = record_field(heap, ds, "target")
                .map_err(|_| Failure::new("Invalid", "missing depth attachment target"))?;
            let view_id = require_child(
                heap,
                view_val,
                TEXTURE_VIEW,
                expected_device,
                "texture view",
            )?;
            let depth_load_op = parse_load_op(heap, ds, "depth_load_op", |_, v| {
                expect_float(v).map_err(|_| Failure::new("Invalid", "invalid depth clear value"))
            })?;
            let depth_store_op = parse_store_op(heap, ds, "depth_store_op")?;
            Some(DepthAttachmentSpec {
                view_id,
                depth_load_op,
                depth_store_op,
            })
        }
        None => None,
    };
    Ok(RenderPassDescSpec {
        color_attachments,
        depth_stencil,
    })
}

fn parse_command(
    heap: &Heap,
    val: &Value,
    expected_device: i64,
) -> Result<RecordedCmdSpec, Failure> {
    let tag = heap
        .tag(val)
        .map_err(|_| Failure::new("Invalid", "invalid recorded command"))?;
    let payload = heap
        .field(val, 0)
        .map_err(|_| Failure::new("Invalid", format!("malformed command {tag}")))?;
    match tag {
        "Vm.Graphics.Commands.RecordedCommand.CmdSetViewport" => {
            Ok(RecordedCmdSpec::SetViewport(ViewportSpec {
                x: float_field(heap, payload, "x")?,
                y: float_field(heap, payload, "y")?,
                width: float_field(heap, payload, "width")?,
                height: float_field(heap, payload, "height")?,
                min_depth: float_field(heap, payload, "min_depth")?,
                max_depth: float_field(heap, payload, "max_depth")?,
            }))
        }
        "Vm.Graphics.Commands.RecordedCommand.CmdSetScissorRect" => {
            Ok(RecordedCmdSpec::SetScissorRect(ScissorSpec {
                x: int_field(heap, payload, "x")?,
                y: int_field(heap, payload, "y")?,
                width: int_field(heap, payload, "width")?,
                height: int_field(heap, payload, "height")?,
            }))
        }
        "Vm.Graphics.Commands.RecordedCommand.CmdSetPipeline" => {
            let id = require_child(
                heap,
                payload,
                RENDER_PIPELINE,
                expected_device,
                "render pipeline",
            )?;
            Ok(RecordedCmdSpec::SetPipeline(id))
        }
        "Vm.Graphics.Commands.RecordedCommand.CmdSetBindGroup" => {
            let index = int_field(heap, payload, "index")?;
            let bg_val = record_field(heap, payload, "bind_group")
                .map_err(|_| Failure::new("Invalid", "missing bind_group"))?;
            let bind_group_id =
                require_child(heap, bg_val, BIND_GROUP, expected_device, "bind group")?;
            Ok(RecordedCmdSpec::SetBindGroup {
                index,
                bind_group_id,
            })
        }
        "Vm.Graphics.Commands.RecordedCommand.CmdSetVertexBuffer" => {
            let slot = int_field(heap, payload, "slot")?;
            let buf_val = record_field(heap, payload, "buffer")
                .map_err(|_| Failure::new("Invalid", "missing vertex buffer"))?;
            let buffer_id = require_child(heap, buf_val, BUFFER, expected_device, "buffer")?;
            let slice_val = record_field(heap, payload, "slice")
                .map_err(|_| Failure::new("Invalid", "missing vertex buffer slice"))?;
            let slice = parse_buffer_slice(heap, slice_val)?;
            Ok(RecordedCmdSpec::SetVertexBuffer {
                slot,
                buffer_id,
                slice,
            })
        }
        "Vm.Graphics.Commands.RecordedCommand.CmdSetIndexBuffer" => {
            let buf_val = record_field(heap, payload, "buffer")
                .map_err(|_| Failure::new("Invalid", "missing index buffer"))?;
            let buffer_id = require_child(heap, buf_val, BUFFER, expected_device, "buffer")?;
            let fmt_val = record_field(heap, payload, "format")
                .map_err(|_| Failure::new("Invalid", "missing index format"))?;
            let format = parse_index_format(heap, fmt_val)?;
            let slice_val = record_field(heap, payload, "slice")
                .map_err(|_| Failure::new("Invalid", "missing index buffer slice"))?;
            let slice = parse_buffer_slice(heap, slice_val)?;
            Ok(RecordedCmdSpec::SetIndexBuffer {
                buffer_id,
                format,
                slice,
            })
        }
        "Vm.Graphics.Commands.RecordedCommand.CmdDraw" => Ok(RecordedCmdSpec::Draw(DrawSpec {
            vertex_count: int_field(heap, payload, "vertex_count")?,
            instance_count: int_field(heap, payload, "instance_count")?,
            first_vertex: int_field(heap, payload, "first_vertex")?,
            first_instance: int_field(heap, payload, "first_instance")?,
        })),
        "Vm.Graphics.Commands.RecordedCommand.CmdDrawIndexed" => {
            Ok(RecordedCmdSpec::DrawIndexed(DrawIndexedSpec {
                index_count: int_field(heap, payload, "index_count")?,
                instance_count: int_field(heap, payload, "instance_count")?,
                first_index: int_field(heap, payload, "first_index")?,
                base_vertex: int_field(heap, payload, "base_vertex")?,
                first_instance: int_field(heap, payload, "first_instance")?,
            }))
        }
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported recorded command {other}"),
        )),
    }
}

pub(super) fn parse_batch(
    heap: &Heap,
    list_val: &Value,
    expected_device: i64,
) -> Result<Vec<CommandBufferSpec>, Failure> {
    let cb_items = list_slice(heap, list_val)
        .map_err(|_| Failure::new("Invalid", "expected a list of command buffers"))?;
    if cb_items.len() > MAX_COMMAND_BUFFERS_PER_BATCH {
        return Err(Failure::new(
            "Invalid",
            format!(
                "submission batch has {} command buffers, exceeding limit of {MAX_COMMAND_BUFFERS_PER_BATCH}",
                cb_items.len()
            ),
        ));
    }
    let mut total_passes: usize = 0;
    let mut total_cmds: usize = 0;
    let mut buffers = Vec::with_capacity(cb_items.len());
    for item in cb_items {
        let dev_val = record_field(heap, item, "device")
            .map_err(|_| Failure::new("Invalid", "missing command buffer device"))?;
        let cb_device = device_id(heap, dev_val)
            .map_err(|_| Failure::new("Invalid", "invalid device in command buffer"))?;
        if cb_device != expected_device {
            return Err(Failure::new(
                "Invalid",
                "command buffer belongs to a different graphics device",
            ));
        }
        let passes_val = record_field(heap, item, "passes")
            .map_err(|_| Failure::new("Invalid", "missing command buffer passes"))?;
        let pass_items = list_slice(heap, passes_val)
            .map_err(|_| Failure::new("Invalid", "invalid command buffer passes list"))?;
        total_passes = total_passes.saturating_add(pass_items.len());
        if total_passes > MAX_PASSES_PER_BATCH {
            return Err(Failure::new(
                "Invalid",
                format!("submission batch exceeds limit of {MAX_PASSES_PER_BATCH} render passes"),
            ));
        }
        let mut passes = Vec::with_capacity(pass_items.len());
        for pass_val in pass_items {
            let desc_val = record_field(heap, pass_val, "descriptor")
                .map_err(|_| Failure::new("Invalid", "missing render pass descriptor"))?;
            let descriptor = parse_pass_descriptor(heap, desc_val, expected_device)?;
            let cmds_val = record_field(heap, pass_val, "commands")
                .map_err(|_| Failure::new("Invalid", "missing render pass commands"))?;
            let cmd_items = list_slice(heap, cmds_val)
                .map_err(|_| Failure::new("Invalid", "invalid render pass commands list"))?;
            total_cmds = total_cmds.saturating_add(cmd_items.len());
            if total_cmds > MAX_COMMANDS_PER_BATCH {
                return Err(Failure::new(
                    "Invalid",
                    format!("submission batch exceeds limit of {MAX_COMMANDS_PER_BATCH} commands"),
                ));
            }
            let mut commands = Vec::with_capacity(cmd_items.len());
            for cmd_val in cmd_items {
                commands.push(parse_command(heap, cmd_val, expected_device)?);
            }
            passes.push(RecordedPassSpec {
                descriptor,
                commands,
            });
        }
        buffers.push(CommandBufferSpec {
            device_id: cb_device,
            passes,
        });
    }
    Ok(buffers)
}
