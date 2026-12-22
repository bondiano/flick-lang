use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::sync::atomic::Ordering;

use super::Failure;
use super::command_validate::{
    BindGroupMeta, CommandLimits, PipelineMeta, ResourceCatalog, ViewMeta, validate_batch,
};
use super::command_values::{
    BufferSliceSpec, ColorAttachmentSpec, ColorSpec, ColorTargetSpec, CommandBufferSpec,
    DepthAttachmentSpec, DrawIndexedSpec, DrawSpec, LoadOpSpec, MAX_COMMAND_BUFFERS_PER_BATCH,
    MAX_COMMANDS_PER_BATCH, MAX_PASSES_PER_BATCH, RecordedCmdSpec, RecordedPassSpec,
    RenderPassDescSpec, ScissorSpec, StoreOpSpec, ViewportSpec,
};
use super::native::{MAX_PENDING, Status, Submission};
use super::values::{BufferMeta, FormatSpec};

const RGBA8: FormatSpec = FormatSpec {
    format: wgpu::TextureFormat::Rgba8Unorm,
    bpp: 4,
    copyable: true,
};
const BGRA8: FormatSpec = FormatSpec {
    format: wgpu::TextureFormat::Bgra8Unorm,
    bpp: 4,
    copyable: true,
};
const DEPTH24: FormatSpec = FormatSpec {
    format: wgpu::TextureFormat::Depth24Plus,
    bpp: 4,
    copyable: false,
};

struct BgRecord {
    bufs: Vec<i64>,
    views: Vec<i64>,
    samplers: Vec<i64>,
}

#[derive(Default)]
struct MockCatalog {
    buffers: BTreeMap<i64, BufferMeta>,
    views: BTreeMap<i64, ViewMeta>,
    samplers: BTreeSet<i64>,
    bind_groups: BTreeMap<i64, BgRecord>,
    pipelines: BTreeMap<i64, PipelineMeta>,
}

impl ResourceCatalog for MockCatalog {
    fn buffer(&self, id: i64) -> Option<BufferMeta> {
        self.buffers.get(&id).copied()
    }
    fn texture_view(&self, id: i64) -> Option<ViewMeta> {
        self.views.get(&id).copied()
    }
    fn sampler_exists(&self, id: i64) -> bool {
        self.samplers.contains(&id)
    }
    fn bind_group(&self, id: i64) -> Option<BindGroupMeta<'_>> {
        self.bind_groups.get(&id).map(|b| BindGroupMeta {
            buffers: &b.bufs,
            views: &b.views,
            samplers: &b.samplers,
        })
    }
    fn render_pipeline(&self, id: i64) -> Option<PipelineMeta> {
        self.pipelines.get(&id).cloned()
    }
    fn frame(&self, _id: i64) -> Result<ViewMeta, Failure> {
        Err(Failure::new("Closed", "closed or foreign window or frame"))
    }
}

fn lim() -> CommandLimits {
    CommandLimits {
        color_attachments: 4,
        bind_groups: 4,
        vertex_buffers: 8,
    }
}

fn base_catalog() -> MockCatalog {
    let mut cat = MockCatalog::default();
    let ra = wgpu::TextureUsages::RENDER_ATTACHMENT;
    cat.views.insert(
        1,
        ViewMeta {
            width: 64,
            height: 64,
            mip_level_count: 1,
            format: RGBA8,
            usage: ra | wgpu::TextureUsages::COPY_SRC,
        },
    );
    cat.views.insert(
        2,
        ViewMeta {
            width: 64,
            height: 64,
            mip_level_count: 1,
            format: DEPTH24,
            usage: ra,
        },
    );
    cat.views.insert(
        3,
        ViewMeta {
            width: 16,
            height: 16,
            mip_level_count: 1,
            format: RGBA8,
            usage: wgpu::TextureUsages::TEXTURE_BINDING,
        },
    );
    cat.buffers.insert(
        10,
        BufferMeta {
            size: 64,
            usage: wgpu::BufferUsages::VERTEX,
            mapped: false,
        },
    );
    cat.buffers.insert(
        11,
        BufferMeta {
            size: 12,
            usage: wgpu::BufferUsages::INDEX,
            mapped: false,
        },
    );
    cat.buffers.insert(
        12,
        BufferMeta {
            size: 64,
            usage: wgpu::BufferUsages::UNIFORM,
            mapped: false,
        },
    );
    cat.samplers.insert(20);
    cat.bind_groups.insert(
        30,
        BgRecord {
            bufs: vec![12],
            views: vec![3],
            samplers: vec![20],
        },
    );
    cat.pipelines.insert(
        40,
        PipelineMeta {
            color_formats: vec![RGBA8.format],
            depth_format: None,
            vertex_buffer_count: 1,
            topology: wgpu::PrimitiveTopology::TriangleList,
        },
    );
    cat.pipelines.insert(
        41,
        PipelineMeta {
            color_formats: vec![RGBA8.format],
            depth_format: Some(DEPTH24.format),
            vertex_buffer_count: 1,
            topology: wgpu::PrimitiveTopology::TriangleList,
        },
    );
    cat.pipelines.insert(
        42,
        PipelineMeta {
            color_formats: vec![RGBA8.format],
            depth_format: None,
            vertex_buffer_count: 0,
            topology: wgpu::PrimitiveTopology::TriangleStrip,
        },
    );
    cat
}

fn ca(view_id: i64, load_op: LoadOpSpec<ColorSpec>) -> ColorAttachmentSpec {
    ColorAttachmentSpec {
        target: ColorTargetSpec::TextureView(view_id),
        load_op,
        store_op: StoreOpSpec::Store,
    }
}

fn ds(view_id: i64, depth_load_op: LoadOpSpec<f64>) -> DepthAttachmentSpec {
    DepthAttachmentSpec {
        view_id,
        depth_load_op,
        depth_store_op: StoreOpSpec::Store,
    }
}

fn pass(
    colors: Vec<ColorAttachmentSpec>,
    depth_stencil: Option<DepthAttachmentSpec>,
    commands: Vec<RecordedCmdSpec>,
) -> RecordedPassSpec {
    RecordedPassSpec {
        descriptor: RenderPassDescSpec {
            color_attachments: colors,
            depth_stencil,
        },
        commands,
    }
}

fn color_pass(commands: Vec<RecordedCmdSpec>) -> RecordedPassSpec {
    pass(vec![ca(1, LoadOpSpec::Load)], None, commands)
}

fn one_cb(passes: Vec<RecordedPassSpec>) -> Vec<CommandBufferSpec> {
    vec![CommandBufferSpec {
        device_id: 1,
        passes,
    }]
}

fn assert_reason(batch: &[CommandBufferSpec], cat: &MockCatalog, expected: &str) {
    assert_eq!(
        validate_batch(1, batch, cat, &lim())
            .expect_err(expected)
            .reason,
        expected
    );
}

#[test]
fn batch_caps_and_device_ownership_are_enforced() {
    let cat = base_catalog();
    let too_many_cbs: Vec<_> = (0..=MAX_COMMAND_BUFFERS_PER_BATCH)
        .map(|_| CommandBufferSpec {
            device_id: 1,
            passes: vec![],
        })
        .collect();
    assert_reason(&too_many_cbs, &cat, "Invalid");
    let too_many_passes = one_cb(
        (0..=MAX_PASSES_PER_BATCH)
            .map(|_| color_pass(vec![]))
            .collect(),
    );
    assert_reason(&too_many_passes, &cat, "Invalid");
    let sc = RecordedCmdSpec::SetScissorRect(ScissorSpec {
        x: 0,
        y: 0,
        width: 8,
        height: 8,
    });
    assert_reason(
        &one_cb(vec![color_pass(vec![sc; MAX_COMMANDS_PER_BATCH + 1])]),
        &cat,
        "Invalid",
    );
    assert_reason(
        &[CommandBufferSpec {
            device_id: 99,
            passes: vec![],
        }],
        &cat,
        "Invalid",
    );
}

#[test]
fn attachment_liveness_usage_mips_format_dimensions_and_clears_are_checked() {
    let mut cat = base_catalog();
    assert_reason(&one_cb(vec![pass(vec![], None, vec![])]), &cat, "Invalid");
    assert_reason(
        &one_cb(vec![pass(vec![ca(999, LoadOpSpec::Load)], None, vec![])]),
        &cat,
        "Closed",
    );
    assert_reason(
        &one_cb(vec![pass(
            vec![ca(1, LoadOpSpec::Load), ca(1, LoadOpSpec::Load)],
            None,
            vec![],
        )]),
        &cat,
        "Invalid",
    );
    assert_reason(
        &one_cb(vec![pass(vec![ca(3, LoadOpSpec::Load)], None, vec![])]),
        &cat,
        "Invalid",
    );
    cat.views.insert(
        4,
        ViewMeta {
            width: 64,
            height: 64,
            mip_level_count: 2,
            format: RGBA8,
            usage: wgpu::TextureUsages::RENDER_ATTACHMENT,
        },
    );
    assert_reason(
        &one_cb(vec![pass(vec![ca(4, LoadOpSpec::Load)], None, vec![])]),
        &cat,
        "Invalid",
    );
    assert_reason(
        &one_cb(vec![pass(vec![ca(2, LoadOpSpec::Load)], None, vec![])]),
        &cat,
        "Invalid",
    );
    assert_reason(
        &one_cb(vec![pass(
            vec![],
            Some(ds(1, LoadOpSpec::Clear(1.0))),
            vec![],
        )]),
        &cat,
        "Invalid",
    );
    cat.views.insert(
        5,
        ViewMeta {
            width: 32,
            height: 64,
            mip_level_count: 1,
            format: DEPTH24,
            usage: wgpu::TextureUsages::RENDER_ATTACHMENT,
        },
    );
    assert_reason(
        &one_cb(vec![pass(
            vec![ca(1, LoadOpSpec::Load)],
            Some(ds(5, LoadOpSpec::Clear(1.0))),
            vec![],
        )]),
        &cat,
        "Invalid",
    );
    let nan_clear = LoadOpSpec::Clear(ColorSpec {
        r: f64::NAN,
        g: 0.0,
        b: 0.0,
        a: 1.0,
    });
    assert_reason(
        &one_cb(vec![pass(vec![ca(1, nan_clear)], None, vec![])]),
        &cat,
        "Invalid",
    );
    for bad_depth in [-0.01, 1.01, f64::INFINITY, f64::NAN] {
        assert_reason(
            &one_cb(vec![pass(
                vec![],
                Some(ds(2, LoadOpSpec::Clear(bad_depth))),
                vec![],
            )]),
            &cat,
            "Invalid",
        );
    }
}

#[test]
fn viewport_and_scissor_bounds_reject_out_of_range_and_non_finite() {
    let cat = base_catalog();
    for vp in [
        ViewportSpec {
            x: -1.0,
            y: 0.0,
            width: 10.0,
            height: 10.0,
            min_depth: 0.0,
            max_depth: 1.0,
        },
        ViewportSpec {
            x: 0.0,
            y: 0.0,
            width: 0.0,
            height: 10.0,
            min_depth: 0.0,
            max_depth: 1.0,
        },
        ViewportSpec {
            x: 60.0,
            y: 0.0,
            width: 10.0,
            height: 10.0,
            min_depth: 0.0,
            max_depth: 1.0,
        },
        ViewportSpec {
            x: 0.0,
            y: 0.0,
            width: 64.0,
            height: 64.0,
            min_depth: 0.8,
            max_depth: 0.2,
        },
        ViewportSpec {
            x: 0.0,
            y: 0.0,
            width: 64.0,
            height: 64.0,
            min_depth: 0.0,
            max_depth: 1.5,
        },
        ViewportSpec {
            x: f64::NAN,
            y: 0.0,
            width: 64.0,
            height: 64.0,
            min_depth: 0.0,
            max_depth: 1.0,
        },
    ] {
        assert_reason(
            &one_cb(vec![color_pass(vec![RecordedCmdSpec::SetViewport(vp)])]),
            &cat,
            "Invalid",
        );
    }
    for sc in [
        ScissorSpec {
            x: -1,
            y: 0,
            width: 10,
            height: 10,
        },
        ScissorSpec {
            x: 0,
            y: 0,
            width: -1,
            height: 10,
        },
        ScissorSpec {
            x: 60,
            y: 0,
            width: 10,
            height: 10,
        },
        ScissorSpec {
            x: 0,
            y: 60,
            width: 10,
            height: 10,
        },
        ScissorSpec {
            x: i32::MAX,
            y: 0,
            width: 10,
            height: 10,
        },
    ] {
        assert_reason(
            &one_cb(vec![color_pass(vec![RecordedCmdSpec::SetScissorRect(sc)])]),
            &cat,
            "Invalid",
        );
    }
}

#[test]
fn pipeline_formats_bind_group_dependencies_and_buffer_slices_are_checked() {
    let mut cat = base_catalog();
    assert_reason(
        &one_cb(vec![color_pass(vec![RecordedCmdSpec::SetPipeline(41)])]),
        &cat,
        "Invalid",
    );
    cat.pipelines.insert(
        43,
        PipelineMeta {
            color_formats: vec![BGRA8.format],
            depth_format: None,
            vertex_buffer_count: 0,
            topology: wgpu::PrimitiveTopology::TriangleList,
        },
    );
    assert_reason(
        &one_cb(vec![color_pass(vec![RecordedCmdSpec::SetPipeline(43)])]),
        &cat,
        "Invalid",
    );

    let bg_cmd = one_cb(vec![color_pass(vec![RecordedCmdSpec::SetBindGroup {
        index: 0,
        bind_group_id: 30,
    }])]);
    let mut no_buf = base_catalog();
    no_buf.buffers.remove(&12);
    assert_reason(&bg_cmd, &no_buf, "Closed");
    let mut no_view = base_catalog();
    no_view.views.remove(&3);
    assert_reason(&bg_cmd, &no_view, "Closed");
    let mut no_samp = base_catalog();
    no_samp.samplers.remove(&20);
    assert_reason(&bg_cmd, &no_samp, "Closed");

    let unaligned_vertex = RecordedCmdSpec::SetVertexBuffer {
        slot: 0,
        buffer_id: 10,
        slice: BufferSliceSpec {
            offset: 2,
            size: None,
        },
    };
    assert_reason(
        &one_cb(vec![color_pass(vec![unaligned_vertex])]),
        &cat,
        "Invalid",
    );
    let unaligned_index = RecordedCmdSpec::SetIndexBuffer {
        buffer_id: 11,
        format: wgpu::IndexFormat::Uint32,
        slice: BufferSliceSpec {
            offset: 2,
            size: None,
        },
    };
    assert_reason(
        &one_cb(vec![color_pass(vec![unaligned_index])]),
        &cat,
        "Invalid",
    );
    let oob_vb = RecordedCmdSpec::SetVertexBuffer {
        slot: 0,
        buffer_id: 10,
        slice: BufferSliceSpec {
            offset: 32,
            size: Some(64),
        },
    };
    assert_reason(&one_cb(vec![color_pass(vec![oob_vb])]), &cat, "Invalid");
}

#[test]
fn draw_and_draw_indexed_state_bounds_and_strip_checks_work() {
    let cat = base_catalog();
    let d3 = DrawSpec {
        vertex_count: 3,
        instance_count: 1,
        first_vertex: 0,
        first_instance: 0,
    };
    let di6 = DrawIndexedSpec {
        index_count: 6,
        instance_count: 1,
        first_index: 0,
        base_vertex: -1,
        first_instance: 0,
    };
    let vb0 = RecordedCmdSpec::SetVertexBuffer {
        slot: 0,
        buffer_id: 10,
        slice: BufferSliceSpec {
            offset: 0,
            size: None,
        },
    };
    let ib0 = RecordedCmdSpec::SetIndexBuffer {
        buffer_id: 11,
        format: wgpu::IndexFormat::Uint16,
        slice: BufferSliceSpec {
            offset: 0,
            size: None,
        },
    };
    assert_reason(
        &one_cb(vec![color_pass(vec![RecordedCmdSpec::Draw(d3)])]),
        &cat,
        "Invalid",
    );
    assert_reason(
        &one_cb(vec![color_pass(vec![
            RecordedCmdSpec::SetPipeline(40),
            RecordedCmdSpec::Draw(d3),
        ])]),
        &cat,
        "Invalid",
    );
    assert_reason(
        &one_cb(vec![color_pass(vec![
            RecordedCmdSpec::SetPipeline(42),
            ib0,
            RecordedCmdSpec::DrawIndexed(di6),
        ])]),
        &cat,
        "Invalid",
    );
    assert_reason(
        &one_cb(vec![color_pass(vec![
            RecordedCmdSpec::SetPipeline(40),
            vb0,
            ib0,
            RecordedCmdSpec::DrawIndexed(DrawIndexedSpec {
                index_count: 7,
                ..di6
            }),
        ])]),
        &cat,
        "Invalid",
    );
    validate_batch(
        1,
        &one_cb(vec![color_pass(vec![
            RecordedCmdSpec::SetPipeline(40),
            RecordedCmdSpec::SetBindGroup {
                index: 0,
                bind_group_id: 30,
            },
            vb0,
            ib0,
            RecordedCmdSpec::DrawIndexed(di6),
        ])]),
        &cat,
        &lim(),
    )
    .expect("valid draw_indexed");
}

#[test]
fn submission_sequences_are_monotonic_and_respect_max_pending_backpressure() {
    let status = Arc::new(Status::default());
    assert_eq!(status.latest_seq(), None);
    assert_eq!(
        status.is_seq_complete(0).expect_err("seq 0").reason,
        "Invalid"
    );
    assert_eq!(
        status.is_seq_complete(1).expect_err("unsubmitted").reason,
        "Invalid"
    );
    let mut slots = Vec::new();
    for expected in 1..=(MAX_PENDING as u64) {
        let slot = Submission::reserve(&status).expect("slot");
        let seq = status.reserve_seq().expect("seq");
        assert_eq!(seq, expected);
        status.mark_submitted(seq);
        assert_eq!(status.latest_seq(), Some(seq));
        assert!(!status.is_seq_complete(seq).expect("known"));
        slots.push(slot);
    }
    assert_eq!(
        Submission::reserve(&status).expect_err("full").reason,
        "Timeout"
    );
    status.mark_completed(3);
    for seq in 1..=3 {
        assert!(status.is_seq_complete(seq).expect("done"));
    }
    for seq in 4..=(MAX_PENDING as u64) {
        assert!(!status.is_seq_complete(seq).expect("pending"));
    }
    drop(slots.pop());
    let reopened = Submission::reserve(&status).expect("reopened");
    drop((slots, reopened));
    assert_eq!(status.pending.load(Ordering::Acquire), 0);
}
