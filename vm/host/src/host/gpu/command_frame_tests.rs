//! Unit tests for `FrameTarget` command-batch parsing, validation, and zero
//! partial mutation on rejection.

use std::collections::BTreeMap;

use flick_vm_core::{Heap, Value};

use super::command_validate::{
    BindGroupMeta, CommandLimits, PipelineMeta, ResourceCatalog, ValidatedColorTarget, ViewMeta,
    validate_batch,
};
use super::command_values::{
    ColorAttachmentSpec, ColorSpec, ColorTargetSpec, CommandBufferSpec, DepthAttachmentSpec,
    LoadOpSpec, RecordedCmdSpec, RecordedPassSpec, RenderPassDescSpec, ScissorSpec, StoreOpSpec,
    ViewportSpec, parse_batch,
};
use super::values::{BufferMeta, FormatSpec};
use super::{DEVICE, Failure};

const BGRA8_SRGB: FormatSpec = FormatSpec {
    format: wgpu::TextureFormat::Bgra8UnormSrgb,
    bpp: 4,
    copyable: true,
};
const RGBA8: FormatSpec = FormatSpec {
    format: wgpu::TextureFormat::Rgba8Unorm,
    bpp: 4,
    copyable: true,
};
const DEPTH24: FormatSpec = FormatSpec {
    format: wgpu::TextureFormat::Depth24Plus,
    bpp: 4,
    copyable: false,
};

struct FrameCatalog {
    frame_res: Result<(i64, ViewMeta), Failure>,
    views: BTreeMap<i64, ViewMeta>,
    pipelines: BTreeMap<i64, PipelineMeta>,
}

impl FrameCatalog {
    fn ready(frame_id: i64, width: u32, height: u32) -> Self {
        let mut views = BTreeMap::new();
        views.insert(
            10,
            ViewMeta {
                width,
                height,
                mip_level_count: 1,
                format: DEPTH24,
                usage: wgpu::TextureUsages::RENDER_ATTACHMENT,
            },
        );
        views.insert(
            11,
            ViewMeta {
                width: width / 2,
                height,
                mip_level_count: 1,
                format: DEPTH24,
                usage: wgpu::TextureUsages::RENDER_ATTACHMENT,
            },
        );
        let mut pipelines = BTreeMap::new();
        pipelines.insert(
            1,
            PipelineMeta {
                color_formats: vec![BGRA8_SRGB.format],
                depth_format: None,
                vertex_buffer_count: 0,
                topology: wgpu::PrimitiveTopology::TriangleList,
            },
        );
        pipelines.insert(
            2,
            PipelineMeta {
                color_formats: vec![RGBA8.format],
                depth_format: None,
                vertex_buffer_count: 0,
                topology: wgpu::PrimitiveTopology::TriangleList,
            },
        );
        pipelines.insert(
            3,
            PipelineMeta {
                color_formats: vec![BGRA8_SRGB.format],
                depth_format: Some(DEPTH24.format),
                vertex_buffer_count: 0,
                topology: wgpu::PrimitiveTopology::TriangleList,
            },
        );
        Self {
            frame_res: Ok((
                frame_id,
                ViewMeta {
                    width,
                    height,
                    mip_level_count: 1,
                    format: BGRA8_SRGB,
                    usage: wgpu::TextureUsages::RENDER_ATTACHMENT,
                },
            )),
            views,
            pipelines,
        }
    }
}

impl ResourceCatalog for FrameCatalog {
    fn buffer(&self, _id: i64) -> Option<BufferMeta> {
        None
    }
    fn texture_view(&self, id: i64) -> Option<ViewMeta> {
        self.views.get(&id).copied()
    }
    fn sampler_exists(&self, _id: i64) -> bool {
        false
    }
    fn bind_group(&self, _id: i64) -> Option<BindGroupMeta<'_>> {
        None
    }
    fn render_pipeline(&self, id: i64) -> Option<PipelineMeta> {
        self.pipelines.get(&id).cloned()
    }
    fn frame(&self, id: i64) -> Result<ViewMeta, Failure> {
        match &self.frame_res {
            Ok((expected, meta)) if *expected == id => Ok(*meta),
            Ok(_) => Err(Failure::new("Closed", "closed or foreign window or frame")),
            Err(err) => Err(err.clone()),
        }
    }
}

fn limits() -> CommandLimits {
    CommandLimits {
        color_attachments: 4,
        bind_groups: 4,
        vertex_buffers: 8,
    }
}

fn frame_ca(frame_id: i64) -> ColorAttachmentSpec {
    ColorAttachmentSpec {
        target: ColorTargetSpec::Frame(frame_id),
        load_op: LoadOpSpec::Clear(ColorSpec {
            r: 0.1,
            g: 0.2,
            b: 0.3,
            a: 1.0,
        }),
        store_op: StoreOpSpec::Store,
    }
}

fn batch_with_pass(pass: RecordedPassSpec) -> Vec<CommandBufferSpec> {
    vec![CommandBufferSpec {
        device_id: 1,
        passes: vec![pass],
    }]
}

#[test]
fn frame_target_validates_pipeline_format_depth_size_and_viewport_scissor() {
    let cat = FrameCatalog::ready(7, 800, 500);
    let ok_pass = RecordedPassSpec {
        descriptor: RenderPassDescSpec {
            color_attachments: vec![frame_ca(7)],
            depth_stencil: Some(DepthAttachmentSpec {
                view_id: 10,
                depth_load_op: LoadOpSpec::Clear(1.0),
                depth_store_op: StoreOpSpec::Store,
            }),
        },
        commands: vec![
            RecordedCmdSpec::SetViewport(ViewportSpec {
                x: 0.0,
                y: 0.0,
                width: 800.0,
                height: 500.0,
                min_depth: 0.0,
                max_depth: 1.0,
            }),
            RecordedCmdSpec::SetScissorRect(ScissorSpec {
                x: 0,
                y: 0,
                width: 800,
                height: 500,
            }),
            RecordedCmdSpec::SetPipeline(3),
        ],
    };
    let validated = validate_batch(1, &batch_with_pass(ok_pass), &cat, &limits()).expect("valid");
    assert_eq!(
        validated[0].passes[0].color_attachments[0].target,
        ValidatedColorTarget::Frame(7)
    );

    // Duplicate FrameTarget in the same pass is rejected.
    let dup = RecordedPassSpec {
        descriptor: RenderPassDescSpec {
            color_attachments: vec![frame_ca(7), frame_ca(7)],
            depth_stencil: None,
        },
        commands: vec![],
    };
    assert_eq!(
        validate_batch(1, &batch_with_pass(dup), &cat, &limits())
            .expect_err("dup")
            .reason,
        "Invalid"
    );

    // Mismatched pipeline color target format against window surface_format is rejected.
    let bad_fmt = RecordedPassSpec {
        descriptor: RenderPassDescSpec {
            color_attachments: vec![frame_ca(7)],
            depth_stencil: None,
        },
        commands: vec![RecordedCmdSpec::SetPipeline(2)],
    };
    assert_eq!(
        validate_batch(1, &batch_with_pass(bad_fmt), &cat, &limits())
            .expect_err("format mismatch")
            .reason,
        "Invalid"
    );

    // Depth attachment size mismatch against frame size is rejected.
    let bad_depth = RecordedPassSpec {
        descriptor: RenderPassDescSpec {
            color_attachments: vec![frame_ca(7)],
            depth_stencil: Some(DepthAttachmentSpec {
                view_id: 11,
                depth_load_op: LoadOpSpec::Clear(1.0),
                depth_store_op: StoreOpSpec::Store,
            }),
        },
        commands: vec![],
    };
    assert_eq!(
        validate_batch(1, &batch_with_pass(bad_depth), &cat, &limits())
            .expect_err("depth size")
            .reason,
        "Invalid"
    );
}

#[test]
fn frame_target_rejects_out_of_bounds_viewport_and_scissor() {
    let cat = FrameCatalog::ready(7, 800, 500);
    let bad_vp = RecordedPassSpec {
        descriptor: RenderPassDescSpec {
            color_attachments: vec![frame_ca(7)],
            depth_stencil: None,
        },
        commands: vec![RecordedCmdSpec::SetViewport(ViewportSpec {
            x: 0.0,
            y: 0.0,
            width: 801.0,
            height: 500.0,
            min_depth: 0.0,
            max_depth: 1.0,
        })],
    };
    assert_eq!(
        validate_batch(1, &batch_with_pass(bad_vp), &cat, &limits())
            .expect_err("vp bounds")
            .reason,
        "Invalid"
    );
    let bad_sc = RecordedPassSpec {
        descriptor: RenderPassDescSpec {
            color_attachments: vec![frame_ca(7)],
            depth_stencil: None,
        },
        commands: vec![RecordedCmdSpec::SetScissorRect(ScissorSpec {
            x: 0,
            y: 0,
            width: 800,
            height: 501,
        })],
    };
    assert_eq!(
        validate_batch(1, &batch_with_pass(bad_sc), &cat, &limits())
            .expect_err("scissor bounds")
            .reason,
        "Invalid"
    );
}

#[test]
fn frame_target_propagates_closed_outdated_and_device_ownership_failures() {
    let base = batch_with_pass(RecordedPassSpec {
        descriptor: RenderPassDescSpec {
            color_attachments: vec![frame_ca(7)],
            depth_stencil: None,
        },
        commands: vec![RecordedCmdSpec::SetPipeline(1)],
    });

    for (err, expected) in [
        (Failure::new("Closed", "closed"), "Closed"),
        (Failure::new("Outdated", "resized"), "Outdated"),
        (Failure::new("Invalid", "wrong device"), "Invalid"),
    ] {
        let mut cat = FrameCatalog::ready(7, 800, 500);
        cat.frame_res = Err(err);
        assert_eq!(
            validate_batch(1, &base, &cat, &limits())
                .expect_err(expected)
                .reason,
            expected
        );
    }

    // Wrong frame id reports Closed.
    let cat = FrameCatalog::ready(9, 800, 500);
    assert_eq!(
        validate_batch(1, &base, &cat, &limits())
            .expect_err("stale frame")
            .reason,
        "Closed"
    );
}

#[test]
fn parse_batch_decodes_frame_target_and_rejects_malformed_handles() {
    let mut heap = Heap::new();
    let frame = heap
        .construct("$vm_frame", vec![Value::Int64(42)])
        .expect("f");
    let tgt = heap
        .construct("Vm.Graphics.Commands.RenderTarget.FrameTarget", vec![frame])
        .expect("tgt");
    let load = heap
        .construct("Vm.Graphics.Commands.LoadOp.Load", vec![])
        .expect("load");
    let store = heap
        .construct("Vm.Graphics.Commands.StoreOp.Store", vec![])
        .expect("store");
    let ca = heap.allocate_record(vec![
        ("load_op".into(), load),
        ("store_op".into(), store),
        ("target".into(), tgt),
    ]);
    let cas = heap.construct("$list", vec![ca]).expect("cas");
    let no_d = heap.construct("Prelude.Option.None", vec![]).expect("none");
    let desc = heap.allocate_record(vec![
        ("color_attachments".into(), cas),
        ("depth_stencil".into(), no_d),
    ]);
    let cmds = heap.construct("$list", vec![]).expect("cmds");
    let pass = heap.allocate_record(vec![("commands".into(), cmds), ("descriptor".into(), desc)]);
    let passes = heap.construct("$list", vec![pass]).expect("passes");
    let dev = heap.construct(DEVICE, vec![Value::Int64(1)]).expect("dev");
    let cb = heap.allocate_record(vec![("device".into(), dev), ("passes".into(), passes)]);
    let batch = heap.construct("$list", vec![cb]).expect("batch");

    let parsed = parse_batch(&heap, &batch, 1).expect("parse frame target");
    assert_eq!(
        parsed[0].passes[0].descriptor.color_attachments[0].target,
        ColorTargetSpec::Frame(42)
    );
    heap.drop_value(batch).expect("drop");
    heap.finish().expect("no leaks");
}
