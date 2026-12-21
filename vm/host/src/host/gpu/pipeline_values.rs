//! Flick `Value` parsing for render pipeline descriptors (vertex formats,
//! stepping, primitive topology, culling, targets, blending, and depth state).

use flick_vm_core::{Heap, Value};

use super::super::error_map::{list_slice, option_some, record_field};
use super::Failure;
use super::binding_values::{PIPELINE_LAYOUT, SHADER_MODULE, bool_field, string_field, tag_field};
use super::transfers::require_child;
use super::values::{
    FormatSpec, int_field, non_negative_u32, non_negative_u64, parse_texture_format,
};

#[derive(Clone, Copy, Debug)]
pub(super) struct VertexAttributeSpec {
    pub(super) format: wgpu::VertexFormat,
    pub(super) format_size: u64,
    pub(super) offset: u64,
    pub(super) shader_location: u32,
}

#[derive(Clone, Debug)]
pub(super) struct VertexBufferLayoutSpec {
    pub(super) array_stride: u64,
    pub(super) step_mode: wgpu::VertexStepMode,
    pub(super) attributes: Vec<VertexAttributeSpec>,
}

#[derive(Clone, Debug)]
pub(super) struct VertexStageSpec {
    pub(super) shader_id: i64,
    pub(super) entry_point: String,
    pub(super) buffers: Vec<VertexBufferLayoutSpec>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ColorTargetSpec {
    pub(super) format: FormatSpec,
    pub(super) blend: Option<wgpu::BlendState>,
}

#[derive(Clone, Debug)]
pub(super) struct FragmentStageSpec {
    pub(super) shader_id: i64,
    pub(super) entry_point: String,
    pub(super) targets: Vec<ColorTargetSpec>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct PrimitiveSpec {
    pub(super) topology: wgpu::PrimitiveTopology,
    pub(super) cull_mode: Option<wgpu::Face>,
    pub(super) front_face: wgpu::FrontFace,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct DepthStencilSpec {
    pub(super) format: FormatSpec,
    pub(super) depth_write_enabled: bool,
    pub(super) depth_compare: wgpu::CompareFunction,
}

#[derive(Clone, Debug)]
pub(super) struct RenderPipelineSpec {
    pub(super) label: String,
    pub(super) layout_id: Option<i64>,
    pub(super) vertex: VertexStageSpec,
    pub(super) fragment: Option<FragmentStageSpec>,
    pub(super) primitive: PrimitiveSpec,
    pub(super) depth_stencil: Option<DepthStencilSpec>,
}

fn parse_vertex_format(tag: &str) -> Result<(wgpu::VertexFormat, u64), Failure> {
    Ok(match tag {
        "Vm.Graphics.Core.VertexFormat.Float32" => (wgpu::VertexFormat::Float32, 4),
        "Vm.Graphics.Core.VertexFormat.Float32x2" => (wgpu::VertexFormat::Float32x2, 8),
        "Vm.Graphics.Core.VertexFormat.Float32x3" => (wgpu::VertexFormat::Float32x3, 12),
        "Vm.Graphics.Core.VertexFormat.Float32x4" => (wgpu::VertexFormat::Float32x4, 16),
        "Vm.Graphics.Core.VertexFormat.Uint32" => (wgpu::VertexFormat::Uint32, 4),
        "Vm.Graphics.Core.VertexFormat.Sint32" => (wgpu::VertexFormat::Sint32, 4),
        "Vm.Graphics.Core.VertexFormat.Unorm8x4" => (wgpu::VertexFormat::Unorm8x4, 4),
        other => {
            return Err(Failure::new(
                "Unsupported",
                format!("unsupported vertex format {other}"),
            ));
        }
    })
}

fn parse_step_mode(tag: &str) -> Result<wgpu::VertexStepMode, Failure> {
    match tag {
        "Vm.Graphics.Core.VertexStepMode.StepVertex" => Ok(wgpu::VertexStepMode::Vertex),
        "Vm.Graphics.Core.VertexStepMode.StepInstance" => Ok(wgpu::VertexStepMode::Instance),
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported vertex step mode {other}"),
        )),
    }
}

fn parse_topology(tag: &str) -> Result<wgpu::PrimitiveTopology, Failure> {
    match tag {
        "Vm.Graphics.Core.PrimitiveTopology.TriangleList" => {
            Ok(wgpu::PrimitiveTopology::TriangleList)
        }
        "Vm.Graphics.Core.PrimitiveTopology.TriangleStrip" => {
            Ok(wgpu::PrimitiveTopology::TriangleStrip)
        }
        "Vm.Graphics.Core.PrimitiveTopology.LineList" => Ok(wgpu::PrimitiveTopology::LineList),
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported primitive topology {other}"),
        )),
    }
}

fn parse_cull_mode(tag: &str) -> Result<Option<wgpu::Face>, Failure> {
    match tag {
        "Vm.Graphics.Core.CullMode.CullNone" => Ok(None),
        "Vm.Graphics.Core.CullMode.CullFront" => Ok(Some(wgpu::Face::Front)),
        "Vm.Graphics.Core.CullMode.CullBack" => Ok(Some(wgpu::Face::Back)),
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported cull mode {other}"),
        )),
    }
}

fn parse_front_face(tag: &str) -> Result<wgpu::FrontFace, Failure> {
    match tag {
        "Vm.Graphics.Core.FrontFace.Ccw" => Ok(wgpu::FrontFace::Ccw),
        "Vm.Graphics.Core.FrontFace.Cw" => Ok(wgpu::FrontFace::Cw),
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported front face {other}"),
        )),
    }
}

fn parse_blend_mode(tag: &str) -> Result<Option<wgpu::BlendState>, Failure> {
    match tag {
        "Vm.Graphics.Core.BlendMode.BlendNone" => Ok(None),
        "Vm.Graphics.Core.BlendMode.BlendAlpha" => Ok(Some(wgpu::BlendState::ALPHA_BLENDING)),
        "Vm.Graphics.Core.BlendMode.BlendAdditive" => Ok(Some(wgpu::BlendState {
            color: wgpu::BlendComponent {
                src_factor: wgpu::BlendFactor::SrcAlpha,
                dst_factor: wgpu::BlendFactor::One,
                operation: wgpu::BlendOperation::Add,
            },
            alpha: wgpu::BlendComponent {
                src_factor: wgpu::BlendFactor::One,
                dst_factor: wgpu::BlendFactor::One,
                operation: wgpu::BlendOperation::Add,
            },
        })),
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported blend mode {other}"),
        )),
    }
}

fn parse_compare_function(tag: &str) -> Result<wgpu::CompareFunction, Failure> {
    match tag {
        "Vm.Graphics.Core.CompareFunction.CompareNever" => Ok(wgpu::CompareFunction::Never),
        "Vm.Graphics.Core.CompareFunction.CompareLess" => Ok(wgpu::CompareFunction::Less),
        "Vm.Graphics.Core.CompareFunction.CompareEqual" => Ok(wgpu::CompareFunction::Equal),
        "Vm.Graphics.Core.CompareFunction.CompareLessEqual" => Ok(wgpu::CompareFunction::LessEqual),
        "Vm.Graphics.Core.CompareFunction.CompareGreater" => Ok(wgpu::CompareFunction::Greater),
        "Vm.Graphics.Core.CompareFunction.CompareNotEqual" => Ok(wgpu::CompareFunction::NotEqual),
        "Vm.Graphics.Core.CompareFunction.CompareGreaterEqual" => {
            Ok(wgpu::CompareFunction::GreaterEqual)
        }
        "Vm.Graphics.Core.CompareFunction.CompareAlways" => Ok(wgpu::CompareFunction::Always),
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported compare function {other}"),
        )),
    }
}

fn parse_vertex_stage(
    heap: &Heap,
    val: &Value,
    device_id: i64,
) -> Result<VertexStageSpec, Failure> {
    let shader_val = record_field(heap, val, "shader")
        .map_err(|_| Failure::new("Invalid", "missing vertex shader"))?;
    let shader_id = require_child(heap, shader_val, SHADER_MODULE, device_id, "shader module")?;
    let entry_point = string_field(heap, val, "entry_point")?;
    let bufs_val = record_field(heap, val, "buffers")
        .map_err(|_| Failure::new("Invalid", "missing vertex buffers"))?;
    let buf_items = list_slice(heap, bufs_val)
        .map_err(|_| Failure::new("Invalid", "invalid vertex buffers list"))?;
    let mut buffers = Vec::with_capacity(buf_items.len());
    for item in buf_items {
        let array_stride =
            non_negative_u64(int_field(heap, item, "array_stride")?, "array_stride")?;
        let step_mode = parse_step_mode(tag_field(heap, item, "step_mode")?)?;
        let attrs_val = record_field(heap, item, "attributes")
            .map_err(|_| Failure::new("Invalid", "missing vertex attributes"))?;
        let attr_items = list_slice(heap, attrs_val)
            .map_err(|_| Failure::new("Invalid", "invalid vertex attributes list"))?;
        let mut attributes = Vec::with_capacity(attr_items.len());
        for attr in attr_items {
            let (format, format_size) = parse_vertex_format(tag_field(heap, attr, "format")?)?;
            let offset = non_negative_u64(int_field(heap, attr, "offset")?, "offset")?;
            let shader_location =
                non_negative_u32(int_field(heap, attr, "shader_location")?, "shader_location")?;
            attributes.push(VertexAttributeSpec {
                format,
                format_size,
                offset,
                shader_location,
            });
        }
        buffers.push(VertexBufferLayoutSpec {
            array_stride,
            step_mode,
            attributes,
        });
    }
    Ok(VertexStageSpec {
        shader_id,
        entry_point,
        buffers,
    })
}

fn parse_fragment_stage(
    heap: &Heap,
    val: &Value,
    device_id: i64,
) -> Result<FragmentStageSpec, Failure> {
    let shader_val = record_field(heap, val, "shader")
        .map_err(|_| Failure::new("Invalid", "missing fragment shader"))?;
    let shader_id = require_child(heap, shader_val, SHADER_MODULE, device_id, "shader module")?;
    let entry_point = string_field(heap, val, "entry_point")?;
    let targets_val = record_field(heap, val, "targets")
        .map_err(|_| Failure::new("Invalid", "missing fragment targets"))?;
    let target_items = list_slice(heap, targets_val)
        .map_err(|_| Failure::new("Invalid", "invalid fragment targets list"))?;
    let mut targets = Vec::with_capacity(target_items.len());
    for item in target_items {
        let format = parse_texture_format(tag_field(heap, item, "format")?)?;
        let blend = parse_blend_mode(tag_field(heap, item, "blend")?)?;
        targets.push(ColorTargetSpec { format, blend });
    }
    Ok(FragmentStageSpec {
        shader_id,
        entry_point,
        targets,
    })
}

pub(super) fn parse_render_pipeline_descriptor(
    heap: &Heap,
    desc: &Value,
    device_id: i64,
) -> Result<RenderPipelineSpec, Failure> {
    let label = string_field(heap, desc, "label")?;
    let layout_opt = record_field(heap, desc, "layout")
        .map_err(|_| Failure::new("Invalid", "missing pipeline layout"))?;
    let layout_id = match option_some(heap, layout_opt)
        .map_err(|_| Failure::new("Invalid", "invalid layout option"))?
    {
        Some(val) => Some(require_child(
            heap,
            val,
            PIPELINE_LAYOUT,
            device_id,
            "pipeline layout",
        )?),
        None => None,
    };
    let vertex_val = record_field(heap, desc, "vertex")
        .map_err(|_| Failure::new("Invalid", "missing vertex stage"))?;
    let vertex = parse_vertex_stage(heap, vertex_val, device_id)?;
    let frag_opt = record_field(heap, desc, "fragment")
        .map_err(|_| Failure::new("Invalid", "missing fragment stage"))?;
    let fragment = match option_some(heap, frag_opt)
        .map_err(|_| Failure::new("Invalid", "invalid fragment option"))?
    {
        Some(val) => Some(parse_fragment_stage(heap, val, device_id)?),
        None => None,
    };
    let prim_val = record_field(heap, desc, "primitive")
        .map_err(|_| Failure::new("Invalid", "missing primitive state"))?;
    let primitive = PrimitiveSpec {
        topology: parse_topology(tag_field(heap, prim_val, "topology")?)?,
        cull_mode: parse_cull_mode(tag_field(heap, prim_val, "cull_mode")?)?,
        front_face: parse_front_face(tag_field(heap, prim_val, "front_face")?)?,
    };
    let depth_opt = record_field(heap, desc, "depth_stencil")
        .map_err(|_| Failure::new("Invalid", "missing depth_stencil option"))?;
    let depth_stencil = match option_some(heap, depth_opt)
        .map_err(|_| Failure::new("Invalid", "invalid depth_stencil option"))?
    {
        Some(val) => Some(DepthStencilSpec {
            format: parse_texture_format(tag_field(heap, val, "format")?)?,
            depth_write_enabled: bool_field(heap, val, "depth_write_enabled")?,
            depth_compare: parse_compare_function(tag_field(heap, val, "depth_compare")?)?,
        }),
        None => None,
    };
    Ok(RenderPipelineSpec {
        label,
        layout_id,
        vertex,
        fragment,
        primitive,
        depth_stencil,
    })
}
