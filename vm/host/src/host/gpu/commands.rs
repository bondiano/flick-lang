//! Batched `wgpu` command encoding, resource retention, queue submission, and
//! non-blocking submission completion polling.

#[cfg(feature = "window")]
use std::cell::Cell;
use std::collections::BTreeSet;

use flick_core::ir::memory::HostServiceIntrinsic;
use flick_vm_core::{Error, Heap, Value};

use super::super::error_map::{ok, opt_none, opt_some};
#[cfg(feature = "window")]
use super::super::window::{FramePassBatch, SessionWindow};
#[cfg(feature = "window")]
use super::command_validate::{BindGroupMeta, PipelineMeta, ResourceCatalog, ViewMeta};
use super::command_validate::{
    CommandLimits, ValidatedColorTarget, ValidatedCommand, ValidatedCommandBuffer, ValidatedPass,
    validate_batch,
};
use super::command_values::{construct_submission, parse_batch, parse_queue_id, parse_submission};
use super::native::RetainedGpuHandle;
use super::stats::BatchTimestamps;
use super::table::DeviceResources;
#[cfg(feature = "window")]
use super::values::{BufferMeta, format_spec_from_wgpu};
use super::{Devices, Failure, Gpu, render_failure};

pub(super) fn try_run(
    heap: &mut Heap,
    devices: &mut Devices,
    #[cfg(feature = "window")] window: Option<&SessionWindow>,
    op: HostServiceIntrinsic,
    args: &[Value],
) -> Option<Result<Value, Error>> {
    use HostServiceIntrinsic as H;
    let res = match op {
        H::GraphicsQueueSubmit => queue_submit(
            heap,
            devices,
            #[cfg(feature = "window")]
            window,
            &args[0],
            &args[1],
        ),
        H::GraphicsSubmissionPoll => submission_poll(heap, devices, &args[0]),
        H::GraphicsQueueLastSubmission => queue_last_submission(heap, devices, &args[0]),
        _ => return None,
    };
    Some(res)
}

#[cfg(feature = "window")]
struct BatchCatalog<'a> {
    res: &'a DeviceResources,
    device_id: i64,
    window: Option<&'a SessionWindow>,
    frame_target: Cell<Option<(i64, u32, u32)>>,
}

#[cfg(feature = "window")]
impl ResourceCatalog for BatchCatalog<'_> {
    fn buffer(&self, id: i64) -> Option<BufferMeta> {
        self.res.buffer(id)
    }

    fn texture_view(&self, id: i64) -> Option<ViewMeta> {
        self.res.texture_view(id)
    }

    fn sampler_exists(&self, id: i64) -> bool {
        self.res.sampler_exists(id)
    }

    fn bind_group(&self, id: i64) -> Option<BindGroupMeta<'_>> {
        self.res.bind_group(id)
    }

    fn render_pipeline(&self, id: i64) -> Option<PipelineMeta> {
        self.res.render_pipeline(id)
    }

    fn frame(&self, id: i64) -> Result<ViewMeta, Failure> {
        let window = self
            .window
            .ok_or_else(|| Failure::new("Closed", "closed or foreign window or frame"))?;
        let (width, height, raw_format) = window.frame_target_info(self.device_id, id)?;
        if let Some((prev_id, prev_w, prev_h)) = self.frame_target.get() {
            if prev_id != id {
                return Err(Failure::new(
                    "Invalid",
                    "submission batch cannot reference multiple window frames",
                ));
            }
            if (prev_w, prev_h) != (width, height) {
                return Err(Failure::new(
                    "Outdated",
                    "the window changed while recording a frame",
                ));
            }
        } else {
            self.frame_target.set(Some((id, width, height)));
        }
        let format = format_spec_from_wgpu(raw_format)?;
        Ok(ViewMeta {
            width,
            height,
            mip_level_count: 1,
            format,
            usage: wgpu::TextureUsages::RENDER_ATTACHMENT,
        })
    }
}

fn collect_retained_handles(
    batch: &[ValidatedCommandBuffer],
    res: &DeviceResources,
) -> Vec<RetainedGpuHandle> {
    let mut seen_buffers = BTreeSet::new();
    let mut seen_views = BTreeSet::new();
    let mut seen_bind_groups = BTreeSet::new();
    let mut seen_pipelines = BTreeSet::new();
    let mut retained = Vec::new();
    for cb in batch {
        for pass in &cb.passes {
            for ca in &pass.color_attachments {
                if let ValidatedColorTarget::TextureView(view_id) = ca.target
                    && seen_views.insert(view_id)
                    && let Some(view) = res.texture_views.get(&view_id)
                {
                    retained.push(RetainedGpuHandle::TextureView(view.view.clone()));
                }
            }
            if let Some(ds) = pass.depth_stencil
                && seen_views.insert(ds.view_id)
                && let Some(view) = res.texture_views.get(&ds.view_id)
            {
                retained.push(RetainedGpuHandle::TextureView(view.view.clone()));
            }
            for cmd in &pass.commands {
                match *cmd {
                    ValidatedCommand::SetPipeline(id) => {
                        if seen_pipelines.insert(id)
                            && let Some(pipe) = res.render_pipelines.get(&id)
                        {
                            retained.push(RetainedGpuHandle::RenderPipeline(pipe.pipeline.clone()));
                        }
                    }
                    ValidatedCommand::SetBindGroup { bind_group_id, .. } => {
                        if seen_bind_groups.insert(bind_group_id)
                            && let Some(bg) = res.bind_groups.get(&bind_group_id)
                        {
                            retained.push(RetainedGpuHandle::BindGroup(bg.bind_group.clone()));
                            for &buf_id in &bg.referenced_buffers {
                                if seen_buffers.insert(buf_id)
                                    && let Some(buf) = res.buffers.get(&buf_id)
                                {
                                    retained.push(RetainedGpuHandle::Buffer(buf.buffer.clone()));
                                }
                            }
                            for &view_id in &bg.referenced_views {
                                if seen_views.insert(view_id)
                                    && let Some(view) = res.texture_views.get(&view_id)
                                {
                                    retained
                                        .push(RetainedGpuHandle::TextureView(view.view.clone()));
                                }
                            }
                        }
                    }
                    ValidatedCommand::SetVertexBuffer { buffer_id, .. }
                    | ValidatedCommand::SetIndexBuffer { buffer_id, .. } => {
                        if seen_buffers.insert(buffer_id)
                            && let Some(buf) = res.buffers.get(&buffer_id)
                        {
                            retained.push(RetainedGpuHandle::Buffer(buf.buffer.clone()));
                        }
                    }
                    ValidatedCommand::SetViewport { .. }
                    | ValidatedCommand::SetScissorRect { .. }
                    | ValidatedCommand::Draw { .. }
                    | ValidatedCommand::DrawIndexed { .. } => {}
                }
            }
        }
    }
    retained
}

fn encode_pass(
    encoder: &mut wgpu::CommandEncoder,
    pass: &ValidatedPass,
    res: &DeviceResources,
    timestamp_writes: Option<wgpu::RenderPassTimestampWrites<'_>>,
) {
    let color_attachments: Vec<Option<wgpu::RenderPassColorAttachment<'_>>> = pass
        .color_attachments
        .iter()
        .map(|ca| {
            let ValidatedColorTarget::TextureView(view_id) = ca.target else {
                unreachable!("frame targets are deferred to window redraw");
            };
            Some(wgpu::RenderPassColorAttachment {
                view: &res.texture_views[&view_id].view,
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
            .map(|ds| wgpu::RenderPassDepthStencilAttachment {
                view: &res.texture_views[&ds.view_id].view,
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
        timestamp_writes,
        ..Default::default()
    });
    for cmd in &pass.commands {
        match cmd {
            ValidatedCommand::SetViewport {
                x,
                y,
                width,
                height,
                min_depth,
                max_depth,
            } => rpass.set_viewport(*x, *y, *width, *height, *min_depth, *max_depth),
            ValidatedCommand::SetScissorRect {
                x,
                y,
                width,
                height,
            } => rpass.set_scissor_rect(*x, *y, *width, *height),
            ValidatedCommand::SetPipeline(id) => {
                rpass.set_pipeline(&res.render_pipelines[id].pipeline);
            }
            ValidatedCommand::SetBindGroup {
                index,
                bind_group_id,
            } => {
                rpass.set_bind_group(*index, &res.bind_groups[bind_group_id].bind_group, &[]);
            }
            ValidatedCommand::SetVertexBuffer {
                slot,
                buffer_id,
                start,
                end,
            } => {
                rpass.set_vertex_buffer(*slot, res.buffers[buffer_id].buffer.slice(*start..*end));
            }
            ValidatedCommand::SetIndexBuffer {
                buffer_id,
                format,
                start,
                end,
            } => {
                rpass.set_index_buffer(res.buffers[buffer_id].buffer.slice(*start..*end), *format);
            }
            ValidatedCommand::Draw {
                vertices,
                instances,
            } => rpass.draw(vertices.clone(), instances.clone()),
            ValidatedCommand::DrawIndexed {
                indices,
                base_vertex,
                instances,
            } => rpass.draw_indexed(indices.clone(), *base_vertex, instances.clone()),
        }
    }
}

type EncodedBatch = (Vec<wgpu::CommandBuffer>, Vec<(wgpu::Buffer, u32)>);

fn encode_batch(
    gpu: &Gpu,
    batch: &[ValidatedCommandBuffer],
    res: &DeviceResources,
    collect_timestamps: bool,
) -> Result<EncodedBatch, Failure> {
    gpu.checked(|| {
        let mut out = Vec::with_capacity(batch.len());
        let mut ts_readbacks = Vec::new();
        for cb in batch {
            let mut encoder = gpu
                .device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
            let ts = if collect_timestamps {
                BatchTimestamps::new(gpu, cb.passes.len())
            } else {
                None
            };
            for (idx, pass) in cb.passes.iter().enumerate() {
                let writes = ts.as_ref().and_then(|t| {
                    u32::try_from(idx)
                        .ok()
                        .map(|pass_idx| t.pass_writes(pass_idx))
                });
                encode_pass(&mut encoder, pass, res, writes);
            }
            if let Some(t) = ts {
                t.resolve_and_copy(&mut encoder);
                ts_readbacks.push(t.into_readback());
            }
            out.push(encoder.finish());
        }
        (out, ts_readbacks)
    })
}

fn queue_submit(
    heap: &mut Heap,
    devices: &mut Devices,
    #[cfg(feature = "window")] window: Option<&SessionWindow>,
    queue_val: &Value,
    list_val: &Value,
) -> Result<Value, Error> {
    let device_id = match parse_queue_id(heap, queue_val) {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let batch = match parse_batch(heap, list_val, device_id) {
        Ok(batch) => batch,
        Err(error) => return render_failure(heap, error),
    };
    let limits = CommandLimits::from_wgpu(&gpu.device.limits());
    let collect_ts = devices.stats.collect_timestamps();
    #[cfg(feature = "window")]
    let (validated, commands, retained, ts_readbacks) = {
        let Some(res) = devices.resources(device_id) else {
            return render_failure(heap, Failure::closed());
        };
        let catalog = BatchCatalog {
            res,
            device_id,
            window,
            frame_target: Cell::new(None),
        };
        let validated = match validate_batch(device_id, &batch, &catalog, &limits) {
            Ok(v) => v,
            Err(error) => return render_failure(heap, error),
        };
        let retained = collect_retained_handles(&validated, res);
        if let Some((frame_id, width, height)) = catalog.frame_target.get() {
            let passes = super::frame_pass::resolve_frame_passes(&validated, res);
            let win = window.expect("validated frame requires active window");
            let frame_batch = FramePassBatch {
                device_id,
                frame_id,
                expected_size: (width, height),
                passes,
                retained,
            };
            let seq = match win.record_frame_passes(frame_batch, || gpu.begin_deferred_submission())
            {
                Ok(seq) => seq,
                Err(error) => return render_failure(heap, error),
            };
            devices
                .stats
                .record_submission(&validated, gpu.peak_pending());
            let handle = construct_submission(heap, device_id, seq)?;
            return ok(heap, handle);
        }
        let (commands, ts_readbacks) = match encode_batch(&gpu, &validated, res, collect_ts) {
            Ok(encoded) => encoded,
            Err(error) => return render_failure(heap, error),
        };
        (validated, commands, retained, ts_readbacks)
    };
    #[cfg(not(feature = "window"))]
    let (validated, commands, retained, ts_readbacks) = {
        let Some(res) = devices.resources(device_id) else {
            return render_failure(heap, Failure::closed());
        };
        let validated = match validate_batch(device_id, &batch, res, &limits) {
            Ok(v) => v,
            Err(error) => return render_failure(heap, error),
        };
        let retained = collect_retained_handles(&validated, res);
        let (commands, ts_readbacks) = match encode_batch(&gpu, &validated, res, collect_ts) {
            Ok(encoded) => encoded,
            Err(error) => return render_failure(heap, error),
        };
        (validated, commands, retained, ts_readbacks)
    };
    let seq = match gpu.submit_batch(commands, retained) {
        Ok(seq) => seq,
        Err(error) => return render_failure(heap, error),
    };
    devices
        .stats
        .record_submission(&validated, gpu.peak_pending());
    devices
        .stats
        .schedule_timestamp_readbacks(device_id, &gpu, ts_readbacks);
    devices.stats.reap_timestamps();
    let handle = construct_submission(heap, device_id, seq)?;
    ok(heap, handle)
}

fn submission_poll(
    heap: &mut Heap,
    devices: &mut Devices,
    sub_val: &Value,
) -> Result<Value, Error> {
    let (device_id, seq) = match parse_submission(heap, sub_val) {
        Ok(pair) => pair,
        Err(error) => return render_failure(heap, error),
    };
    devices.stats.record_submission_poll();
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let done = gpu.is_submission_complete(seq);
    devices.stats.reap_timestamps();
    match done {
        Ok(done) => ok(heap, Value::Bool(done)),
        Err(error) => render_failure(heap, error),
    }
}

fn queue_last_submission(
    heap: &mut Heap,
    devices: &mut Devices,
    queue_val: &Value,
) -> Result<Value, Error> {
    let device_id = match parse_queue_id(heap, queue_val) {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu,
        Err(error) => return render_failure(heap, error),
    };
    match gpu.latest_submission_seq() {
        Ok(Some(seq)) => {
            let sub = construct_submission(heap, device_id, seq)?;
            let some = opt_some(heap, sub)?;
            ok(heap, some)
        }
        Ok(None) => {
            let none = opt_none(heap)?;
            ok(heap, none)
        }
        Err(error) => render_failure(heap, error),
    }
}
