//! Deterministic unit tests for WGSL shader, bind group layout, pipeline
//! layout, bind group, and render pipeline validation.

use std::collections::BTreeMap;

use super::binding_values::{
    BindGroupLayoutSlotSpec, BindGroupLayoutSpec, DevicePipelineLimits, PipelineLayoutSpec,
    ShaderModuleSpec,
};
use super::pipeline_validate::{
    MAX_LABEL_BYTES, MAX_WGSL_SOURCE_BYTES, validate_bind_group_layout_spec,
    validate_bind_group_slots, validate_pipeline_layout_spec, validate_render_pipeline_spec,
    validate_shader_module_spec, validate_texture_view_binding, validate_uniform_binding,
};
use super::pipeline_values::{
    ColorTargetSpec, DepthStencilSpec, FragmentStageSpec, PrimitiveSpec, RenderPipelineSpec,
    VertexAttributeSpec, VertexBufferLayoutSpec, VertexStageSpec,
};
use super::table::BindingKind;
use super::values::{BufferMeta, FormatSpec, parse_texture_format};

fn default_limits() -> DevicePipelineLimits {
    DevicePipelineLimits::from_wgpu(&wgpu::Limits::downlevel_defaults())
}

fn rgba8() -> FormatSpec {
    parse_texture_format("Vm.Graphics.Core.TextureFormat.Rgba8Unorm").expect("rgba8")
}

fn depth24() -> FormatSpec {
    parse_texture_format("Vm.Graphics.Core.TextureFormat.Depth24Plus").expect("depth24")
}

#[test]
fn shader_module_validation_enforces_non_empty_bounds_and_no_nul() {
    let valid = ShaderModuleSpec {
        label: "tri".into(),
        source: "@vertex fn vs() -> @builtin(position) vec4<f32> { return vec4<f32>(0.0); }".into(),
    };
    validate_shader_module_spec(&valid).expect("valid shader");

    assert_eq!(
        validate_shader_module_spec(&ShaderModuleSpec {
            label: String::new(),
            source: "   \n\t ".into(),
        })
        .expect_err("empty")
        .reason,
        "Invalid"
    );
    assert_eq!(
        validate_shader_module_spec(&ShaderModuleSpec {
            label: "a".repeat(MAX_LABEL_BYTES + 1),
            source: valid.source.clone(),
        })
        .expect_err("long label")
        .reason,
        "Invalid"
    );
    assert_eq!(
        validate_shader_module_spec(&ShaderModuleSpec {
            label: "bad\0label".into(),
            source: valid.source.clone(),
        })
        .expect_err("nul label")
        .reason,
        "Invalid"
    );
    assert_eq!(
        validate_shader_module_spec(&ShaderModuleSpec {
            label: "big".into(),
            source: "a".repeat(MAX_WGSL_SOURCE_BYTES + 1),
        })
        .expect_err("oversized wgsl")
        .reason,
        "Invalid"
    );
    assert_eq!(
        validate_shader_module_spec(&ShaderModuleSpec {
            label: "nul".into(),
            source: "fn a() {}\0".into(),
        })
        .expect_err("nul wgsl")
        .reason,
        "Invalid"
    );
}

#[test]
fn bind_group_layout_and_pipeline_layout_validation_catch_conflicts_and_limits() {
    let limits = default_limits();
    let ok_spec = BindGroupLayoutSpec {
        label: "quad".into(),
        entries: vec![
            BindGroupLayoutSlotSpec {
                binding: 0,
                visibility: wgpu::ShaderStages::VERTEX,
                kind: BindingKind::UniformBuffer,
            },
            BindGroupLayoutSlotSpec {
                binding: 1,
                visibility: wgpu::ShaderStages::FRAGMENT,
                kind: BindingKind::Texture2D,
            },
            BindGroupLayoutSlotSpec {
                binding: 2,
                visibility: wgpu::ShaderStages::FRAGMENT,
                kind: BindingKind::Sampler,
            },
        ],
    };
    let slots = validate_bind_group_layout_spec(&ok_spec, &limits).expect("valid bgl");
    assert_eq!(slots.len(), 3);

    let dup = BindGroupLayoutSpec {
        label: "dup".into(),
        entries: vec![
            BindGroupLayoutSlotSpec {
                binding: 1,
                visibility: wgpu::ShaderStages::VERTEX,
                kind: BindingKind::UniformBuffer,
            },
            BindGroupLayoutSlotSpec {
                binding: 1,
                visibility: wgpu::ShaderStages::FRAGMENT,
                kind: BindingKind::Texture2D,
            },
        ],
    };
    assert_eq!(
        validate_bind_group_layout_spec(&dup, &limits)
            .expect_err("dup slot")
            .reason,
        "Invalid"
    );

    let too_many_groups = PipelineLayoutSpec {
        label: "pl".into(),
        layout_ids: vec![1, 2, 3, 4, 5],
    };
    assert_eq!(
        validate_pipeline_layout_spec(&too_many_groups, &limits)
            .expect_err("max_bind_groups")
            .reason,
        "Invalid"
    );
}

#[test]
fn bind_group_slot_validation_checks_missing_extra_duplicate_and_type_mismatch() {
    let slots = BTreeMap::from([
        (0, BindingKind::UniformBuffer),
        (1, BindingKind::Texture2D),
        (2, BindingKind::Sampler),
    ]);
    validate_bind_group_slots(
        &slots,
        &[
            (0, BindingKind::UniformBuffer),
            (1, BindingKind::Texture2D),
            (2, BindingKind::Sampler),
        ],
    )
    .expect("exact slots");
    assert_eq!(
        validate_bind_group_slots(
            &slots,
            &[(0, BindingKind::UniformBuffer), (1, BindingKind::Texture2D)]
        )
        .expect_err("missing slot 2")
        .reason,
        "Invalid"
    );
    assert_eq!(
        validate_bind_group_slots(
            &slots,
            &[
                (0, BindingKind::UniformBuffer),
                (1, BindingKind::Sampler),
                (2, BindingKind::Sampler),
            ]
        )
        .expect_err("type mismatch")
        .reason,
        "Invalid"
    );
    assert_eq!(
        validate_bind_group_slots(
            &slots,
            &[
                (0, BindingKind::UniformBuffer),
                (1, BindingKind::Texture2D),
                (2, BindingKind::Sampler),
                (3, BindingKind::Sampler),
            ]
        )
        .expect_err("undeclared slot")
        .reason,
        "Invalid"
    );
    assert_eq!(
        validate_bind_group_slots(
            &BTreeMap::from([(0, BindingKind::UniformBuffer)]),
            &[
                (0, BindingKind::UniformBuffer),
                (0, BindingKind::UniformBuffer),
            ]
        )
        .expect_err("duplicate binding")
        .reason,
        "Invalid"
    );
}

#[test]
fn uniform_buffer_and_texture_view_binding_validation_enforces_usage_alignment_and_range() {
    let limits = default_limits();
    let ubo = BufferMeta {
        size: 512,
        usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
        mapped: false,
    };
    validate_uniform_binding(0, ubo, 0, 64, &limits).expect("aligned start");
    validate_uniform_binding(0, ubo, 256, 256, &limits).expect("aligned second half");

    assert_eq!(
        validate_uniform_binding(0, ubo, 16, 64, &limits)
            .expect_err("unaligned offset")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_uniform_binding(0, ubo, 0, 0, &limits)
            .expect_err("zero size")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_uniform_binding(0, ubo, 256, 260, &limits)
            .expect_err("out of bounds")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_uniform_binding(
            0,
            BufferMeta { size: 65536, ..ubo },
            0,
            u64::from(limits.max_uniform_buffer_binding_size) + 16,
            &limits
        )
        .expect_err("exceeds max_uniform_buffer_binding_size")
        .reason,
        "Invalid"
    );
    assert_eq!(
        validate_uniform_binding(
            0,
            BufferMeta {
                usage: wgpu::BufferUsages::VERTEX,
                ..ubo
            },
            0,
            64,
            &limits
        )
        .expect_err("missing uniform usage")
        .reason,
        "Invalid"
    );
    assert_eq!(
        validate_uniform_binding(
            0,
            BufferMeta {
                mapped: true,
                ..ubo
            },
            0,
            64,
            &limits
        )
        .expect_err("mapped buffer")
        .reason,
        "Invalid"
    );

    validate_texture_view_binding(1, rgba8(), wgpu::TextureUsages::TEXTURE_BINDING)
        .expect("color texture binding");
    assert_eq!(
        validate_texture_view_binding(1, rgba8(), wgpu::TextureUsages::RENDER_ATTACHMENT)
            .expect_err("missing texture binding usage")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_texture_view_binding(1, depth24(), wgpu::TextureUsages::TEXTURE_BINDING)
            .expect_err("depth texture in color slot")
            .reason,
        "Invalid"
    );
}

fn quad_pipeline_spec() -> RenderPipelineSpec {
    RenderPipelineSpec {
        label: "quad".into(),
        layout_id: None,
        vertex: VertexStageSpec {
            shader_id: 1,
            entry_point: "vs_main".into(),
            buffers: vec![
                VertexBufferLayoutSpec {
                    array_stride: 16,
                    step_mode: wgpu::VertexStepMode::Vertex,
                    attributes: vec![
                        VertexAttributeSpec {
                            format: wgpu::VertexFormat::Float32x2,
                            format_size: 8,
                            offset: 0,
                            shader_location: 0,
                        },
                        VertexAttributeSpec {
                            format: wgpu::VertexFormat::Float32x2,
                            format_size: 8,
                            offset: 8,
                            shader_location: 1,
                        },
                    ],
                },
                VertexBufferLayoutSpec {
                    array_stride: 20,
                    step_mode: wgpu::VertexStepMode::Instance,
                    attributes: vec![
                        VertexAttributeSpec {
                            format: wgpu::VertexFormat::Float32x4,
                            format_size: 16,
                            offset: 0,
                            shader_location: 2,
                        },
                        VertexAttributeSpec {
                            format: wgpu::VertexFormat::Unorm8x4,
                            format_size: 4,
                            offset: 16,
                            shader_location: 3,
                        },
                    ],
                },
            ],
        },
        fragment: Some(FragmentStageSpec {
            shader_id: 1,
            entry_point: "fs_main".into(),
            targets: vec![ColorTargetSpec {
                format: rgba8(),
                blend: Some(wgpu::BlendState::ALPHA_BLENDING),
            }],
        }),
        primitive: PrimitiveSpec {
            topology: wgpu::PrimitiveTopology::TriangleList,
            cull_mode: Some(wgpu::Face::Back),
            front_face: wgpu::FrontFace::Ccw,
        },
        depth_stencil: Some(DepthStencilSpec {
            format: depth24(),
            depth_write_enabled: true,
            depth_compare: wgpu::CompareFunction::Less,
        }),
    }
}

#[test]
fn render_pipeline_validation_checks_entry_points_vertex_layout_targets_and_depth() {
    let limits = default_limits();
    let base = quad_pipeline_spec();
    validate_render_pipeline_spec(&base, &limits).expect("valid instanced quad");

    let mut bad = base.clone();
    bad.vertex.entry_point.clear();
    assert_eq!(
        validate_render_pipeline_spec(&bad, &limits)
            .expect_err("empty vs")
            .reason,
        "Invalid"
    );

    let mut bad = base.clone();
    bad.vertex.buffers[0].array_stride = 14;
    assert_eq!(
        validate_render_pipeline_spec(&bad, &limits)
            .expect_err("unaligned stride")
            .reason,
        "Invalid"
    );

    let mut bad = base.clone();
    bad.vertex.buffers[0].attributes[1].offset = 12;
    assert_eq!(
        validate_render_pipeline_spec(&bad, &limits)
            .expect_err("attr oob")
            .reason,
        "Invalid"
    );

    let mut bad = base.clone();
    bad.vertex.buffers[1].attributes[0].shader_location = 1;
    assert_eq!(
        validate_render_pipeline_spec(&bad, &limits)
            .expect_err("dup location")
            .reason,
        "Invalid"
    );

    let mut bad = base.clone();
    bad.fragment.as_mut().expect("frag").targets[0].format = depth24();
    assert_eq!(
        validate_render_pipeline_spec(&bad, &limits)
            .expect_err("depth color target")
            .reason,
        "Invalid"
    );

    let mut bad = base.clone();
    bad.depth_stencil.as_mut().expect("depth").format = rgba8();
    assert_eq!(
        validate_render_pipeline_spec(&bad, &limits)
            .expect_err("color depth target")
            .reason,
        "Unsupported"
    );

    let mut bad = base.clone();
    bad.fragment = None;
    bad.depth_stencil = None;
    assert_eq!(
        validate_render_pipeline_spec(&bad, &limits)
            .expect_err("no outputs")
            .reason,
        "Invalid"
    );
}
