//! Per-pass attachment, viewport, scissor, bind-group, and draw validation
//! helpers used by `command_validate`.

use std::collections::BTreeSet;

use super::{
    BoundIndex, CommandLimits, PassContext, PassState, ResourceCatalog, ValidatedColorAttachment,
    ValidatedColorTarget, ValidatedCommand, ValidatedDepthAttachment, ViewMeta,
};
use crate::host::gpu::Failure;
use crate::host::gpu::command_values::{
    BufferSliceSpec, ColorAttachmentSpec, ColorTargetSpec, DepthAttachmentSpec, DrawIndexedSpec,
    DrawSpec, LoadOpSpec, ScissorSpec, StoreOpSpec, ViewportSpec,
};
use crate::host::gpu::values::{non_negative_u32, non_negative_u64};

const fn to_store_op(op: StoreOpSpec) -> wgpu::StoreOp {
    match op {
        StoreOpSpec::Store => wgpu::StoreOp::Store,
        StoreOpSpec::Discard => wgpu::StoreOp::Discard,
    }
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "finite f64 values checked against bounds before narrowing to f32 for wgpu"
)]
fn finite_f32(value: f64, field: &str) -> Result<f32, Failure> {
    if !value.is_finite() {
        return Err(Failure::new("Invalid", format!("{field} must be finite")));
    }
    let narrowed = value as f32;
    if !narrowed.is_finite() {
        return Err(Failure::new(
            "Invalid",
            format!("{field} overflows 32-bit float range"),
        ));
    }
    Ok(narrowed)
}

fn check_dims(dims: &mut Option<(u32, u32)>, view: ViewMeta) -> Result<(), Failure> {
    match *dims {
        None => {
            *dims = Some((view.width, view.height));
            Ok(())
        }
        Some((w, h)) if w == view.width && h == view.height => Ok(()),
        Some(_) => Err(Failure::new(
            "Invalid",
            "render pass attachments must have identical dimensions",
        )),
    }
}

pub(super) fn validate_color_attachment(
    ca: ColorAttachmentSpec,
    catalog: &dyn ResourceCatalog,
    dims: &mut Option<(u32, u32)>,
    seen_views: &mut BTreeSet<i64>,
    seen_frame: &mut bool,
) -> Result<(ValidatedColorAttachment, wgpu::TextureFormat), Failure> {
    let (view, target) = match ca.target {
        ColorTargetSpec::TextureView(view_id) => {
            let view = catalog.texture_view(view_id).ok_or_else(|| {
                Failure::new("Closed", "stale or destroyed color attachment texture view")
            })?;
            if !seen_views.insert(view_id) {
                return Err(Failure::new(
                    "Invalid",
                    "duplicate texture view in render pass attachments",
                ));
            }
            (view, ValidatedColorTarget::TextureView(view_id))
        }
        ColorTargetSpec::Frame(frame_id) => {
            let view = catalog.frame(frame_id)?;
            if *seen_frame {
                return Err(Failure::new(
                    "Invalid",
                    "duplicate window frame target in render pass attachments",
                ));
            }
            *seen_frame = true;
            (view, ValidatedColorTarget::Frame(frame_id))
        }
    };
    if !view.usage.contains(wgpu::TextureUsages::RENDER_ATTACHMENT) {
        return Err(Failure::new(
            "Invalid",
            "color attachment texture lacks RenderAttachment usage",
        ));
    }
    if view.mip_level_count != 1 {
        return Err(Failure::new(
            "Invalid",
            "color attachment texture view must target exactly 1 mip level",
        ));
    }
    if !view.format.copyable {
        return Err(Failure::new(
            "Invalid",
            "depth texture view cannot be used as a color attachment",
        ));
    }
    check_dims(dims, view)?;
    let load = match ca.load_op {
        LoadOpSpec::Load => wgpu::LoadOp::Load,
        LoadOpSpec::Clear(c) => {
            if !(c.r.is_finite() && c.g.is_finite() && c.b.is_finite() && c.a.is_finite()) {
                return Err(Failure::new(
                    "Invalid",
                    "clear color components must be finite",
                ));
            }
            wgpu::LoadOp::Clear(wgpu::Color {
                r: c.r,
                g: c.g,
                b: c.b,
                a: c.a,
            })
        }
    };
    Ok((
        ValidatedColorAttachment {
            target,
            load,
            store: to_store_op(ca.store_op),
        },
        view.format.format,
    ))
}

pub(super) fn validate_depth_attachment(
    ds: DepthAttachmentSpec,
    catalog: &dyn ResourceCatalog,
    dims: &mut Option<(u32, u32)>,
    seen_views: &mut BTreeSet<i64>,
) -> Result<(ValidatedDepthAttachment, wgpu::TextureFormat), Failure> {
    let view = catalog.texture_view(ds.view_id).ok_or_else(|| {
        Failure::new("Closed", "stale or destroyed depth attachment texture view")
    })?;
    if !seen_views.insert(ds.view_id) {
        return Err(Failure::new(
            "Invalid",
            "duplicate texture view in render pass attachments",
        ));
    }
    if !view.usage.contains(wgpu::TextureUsages::RENDER_ATTACHMENT) {
        return Err(Failure::new(
            "Invalid",
            "depth attachment texture lacks RenderAttachment usage",
        ));
    }
    if view.mip_level_count != 1 {
        return Err(Failure::new(
            "Invalid",
            "depth attachment texture view must target exactly 1 mip level",
        ));
    }
    if view.format.format != wgpu::TextureFormat::Depth24Plus {
        return Err(Failure::new(
            "Invalid",
            "depth attachment texture view must have Depth24Plus format",
        ));
    }
    check_dims(dims, view)?;
    let load = match ds.depth_load_op {
        LoadOpSpec::Load => wgpu::LoadOp::Load,
        LoadOpSpec::Clear(d) => {
            if !d.is_finite() || !(0.0..=1.0).contains(&d) {
                return Err(Failure::new(
                    "Invalid",
                    "depth clear value must be finite and within [0.0, 1.0]",
                ));
            }
            wgpu::LoadOp::Clear(finite_f32(d, "depth clear value")?)
        }
    };
    Ok((
        ValidatedDepthAttachment {
            view_id: ds.view_id,
            load,
            store: to_store_op(ds.depth_store_op),
        },
        view.format.format,
    ))
}

pub(super) fn validate_viewport(
    vp: ViewportSpec,
    ctx: &PassContext,
) -> Result<ValidatedCommand, Failure> {
    let x = finite_f32(vp.x, "viewport.x")?;
    let y = finite_f32(vp.y, "viewport.y")?;
    let width = finite_f32(vp.width, "viewport.width")?;
    let height = finite_f32(vp.height, "viewport.height")?;
    let min_depth = finite_f32(vp.min_depth, "viewport.min_depth")?;
    let max_depth = finite_f32(vp.max_depth, "viewport.max_depth")?;
    if vp.x < 0.0 || vp.y < 0.0 || vp.width <= 0.0 || vp.height <= 0.0 {
        return Err(Failure::new(
            "Invalid",
            "viewport origin must be non-negative and dimensions positive",
        ));
    }
    if vp.x + vp.width > f64::from(ctx.width) || vp.y + vp.height > f64::from(ctx.height) {
        return Err(Failure::new(
            "Invalid",
            "viewport exceeds render target dimensions",
        ));
    }
    if vp.min_depth < 0.0 || vp.max_depth > 1.0 || vp.min_depth > vp.max_depth {
        return Err(Failure::new(
            "Invalid",
            "viewport depth range must satisfy 0.0 <= min_depth <= max_depth <= 1.0",
        ));
    }
    Ok(ValidatedCommand::SetViewport {
        x,
        y,
        width,
        height,
        min_depth,
        max_depth,
    })
}

pub(super) fn validate_scissor(
    sc: ScissorSpec,
    ctx: &PassContext,
) -> Result<ValidatedCommand, Failure> {
    let x = non_negative_u32(sc.x, "scissor.x")?;
    let y = non_negative_u32(sc.y, "scissor.y")?;
    let width = non_negative_u32(sc.width, "scissor.width")?;
    let height = non_negative_u32(sc.height, "scissor.height")?;
    if x.checked_add(width).is_none_or(|end| end > ctx.width)
        || y.checked_add(height).is_none_or(|end| end > ctx.height)
    {
        return Err(Failure::new(
            "Invalid",
            "scissor rectangle exceeds render target dimensions",
        ));
    }
    Ok(ValidatedCommand::SetScissorRect {
        x,
        y,
        width,
        height,
    })
}

pub(super) fn validate_buffer_slice(
    buf_size: u64,
    slice: BufferSliceSpec,
    align: u64,
    kind: &str,
) -> Result<(u64, u64), Failure> {
    let offset = non_negative_u64(slice.offset, &format!("{kind} slice offset"))?;
    if !offset.is_multiple_of(align) {
        return Err(Failure::new(
            "Invalid",
            format!("{kind} buffer slice offset must be a multiple of {align}"),
        ));
    }
    if offset > buf_size {
        return Err(Failure::new(
            "Invalid",
            format!("{kind} buffer slice offset exceeds buffer size"),
        ));
    }
    let end = match slice.size {
        Some(raw) => {
            let size = non_negative_u64(raw, &format!("{kind} slice size"))?;
            if !size.is_multiple_of(align) {
                return Err(Failure::new(
                    "Invalid",
                    format!("{kind} buffer slice size must be a multiple of {align}"),
                ));
            }
            let end = offset.checked_add(size).ok_or_else(|| {
                Failure::new("Invalid", format!("{kind} buffer slice range overflow"))
            })?;
            if end > buf_size {
                return Err(Failure::new(
                    "Invalid",
                    format!("{kind} buffer slice exceeds buffer size"),
                ));
            }
            end
        }
        None => buf_size,
    };
    Ok((offset, end))
}

pub(super) fn validate_bind_group(
    index_raw: i32,
    bind_group_id: i64,
    catalog: &dyn ResourceCatalog,
    ctx: &PassContext,
    limits: &CommandLimits,
) -> Result<ValidatedCommand, Failure> {
    let index = non_negative_u32(index_raw, "bind group index")?;
    if index >= limits.bind_groups {
        return Err(Failure::new(
            "Invalid",
            format!(
                "bind group index {index} exceeds device max_bind_groups ({})",
                limits.bind_groups
            ),
        ));
    }
    let bg = catalog
        .bind_group(bind_group_id)
        .ok_or_else(|| Failure::new("Closed", "stale or destroyed graphics bind group"))?;
    for &buf_id in bg.buffers {
        let buf = catalog.buffer(buf_id).ok_or_else(|| {
            Failure::new(
                "Closed",
                "bind group references a destroyed graphics buffer",
            )
        })?;
        if buf.mapped {
            return Err(Failure::new(
                "Invalid",
                "bind group references a mapped graphics buffer",
            ));
        }
    }
    for &view_id in bg.views {
        if catalog.texture_view(view_id).is_none() {
            return Err(Failure::new(
                "Closed",
                "bind group references a destroyed graphics texture view",
            ));
        }
        if ctx.attachment_views.contains(&view_id) {
            return Err(Failure::new(
                "Invalid",
                "texture view cannot be both a render attachment and a sampled bind group resource",
            ));
        }
    }
    for &sampler_id in bg.samplers {
        if !catalog.sampler_exists(sampler_id) {
            return Err(Failure::new(
                "Closed",
                "bind group references a destroyed graphics sampler",
            ));
        }
    }
    Ok(ValidatedCommand::SetBindGroup {
        index,
        bind_group_id,
    })
}

pub(super) fn validate_draw(
    args: DrawSpec,
    state: &PassState,
) -> Result<ValidatedCommand, Failure> {
    let pipe = state
        .active_pipeline
        .as_ref()
        .ok_or_else(|| Failure::new("Invalid", "draw called before set_pipeline"))?;
    for slot in 0..pipe.vertex_buffer_count {
        let slot_u32 = u32::try_from(slot).unwrap_or(u32::MAX);
        if !state.bound_vertex_slots.contains(&slot_u32) {
            return Err(Failure::new(
                "Invalid",
                format!("draw missing bound vertex buffer for slot {slot}"),
            ));
        }
    }
    let vertex_count = non_negative_u32(args.vertex_count, "vertex_count")?;
    let instance_count = non_negative_u32(args.instance_count, "instance_count")?;
    let first_vertex = non_negative_u32(args.first_vertex, "first_vertex")?;
    let first_instance = non_negative_u32(args.first_instance, "first_instance")?;
    let end_vertex = first_vertex
        .checked_add(vertex_count)
        .ok_or_else(|| Failure::new("Invalid", "draw vertex range overflow"))?;
    let end_instance = first_instance
        .checked_add(instance_count)
        .ok_or_else(|| Failure::new("Invalid", "draw instance range overflow"))?;
    Ok(ValidatedCommand::Draw {
        vertices: first_vertex..end_vertex,
        instances: first_instance..end_instance,
    })
}

pub(super) fn validate_draw_indexed(
    args: DrawIndexedSpec,
    state: &PassState,
) -> Result<ValidatedCommand, Failure> {
    let pipe = state
        .active_pipeline
        .as_ref()
        .ok_or_else(|| Failure::new("Invalid", "draw_indexed called before set_pipeline"))?;
    if pipe.topology == wgpu::PrimitiveTopology::TriangleStrip {
        return Err(Failure::new(
            "Invalid",
            "draw_indexed requires a non-strip primitive topology",
        ));
    }
    for slot in 0..pipe.vertex_buffer_count {
        let slot_u32 = u32::try_from(slot).unwrap_or(u32::MAX);
        if !state.bound_vertex_slots.contains(&slot_u32) {
            return Err(Failure::new(
                "Invalid",
                format!("draw_indexed missing bound vertex buffer for slot {slot}"),
            ));
        }
    }
    let BoundIndex { format, byte_len } = state
        .bound_index
        .ok_or_else(|| Failure::new("Invalid", "draw_indexed called before set_index_buffer"))?;
    let index_count = non_negative_u32(args.index_count, "index_count")?;
    let instance_count = non_negative_u32(args.instance_count, "instance_count")?;
    let first_index = non_negative_u32(args.first_index, "first_index")?;
    let first_instance = non_negative_u32(args.first_instance, "first_instance")?;
    let end_index = first_index
        .checked_add(index_count)
        .ok_or_else(|| Failure::new("Invalid", "draw_indexed index range overflow"))?;
    let end_instance = first_instance
        .checked_add(instance_count)
        .ok_or_else(|| Failure::new("Invalid", "draw_indexed instance range overflow"))?;
    let elem_size: u64 = match format {
        wgpu::IndexFormat::Uint16 => 2,
        wgpu::IndexFormat::Uint32 => 4,
    };
    if u64::from(end_index) > byte_len / elem_size {
        return Err(Failure::new(
            "Invalid",
            "draw_indexed index range exceeds bound index buffer slice",
        ));
    }
    Ok(ValidatedCommand::DrawIndexed {
        indices: first_index..end_index,
        base_vertex: args.base_vertex,
        instances: first_instance..end_instance,
    })
}
