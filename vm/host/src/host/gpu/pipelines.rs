//! Render pipeline creation, destruction, and dispatch for shader/binding/pipeline
//! host operations on the native `wgpu` host.

use flick_core::ir::memory::HostServiceIntrinsic;
use flick_vm_core::{Error, Heap, Value};

use super::super::error_map::ok;
use super::binding_values::{DevicePipelineLimits, RENDER_PIPELINE};
use super::bindings::{
    create_bind_group, create_bind_group_layout, create_pipeline_layout, create_shader_module,
    destroy_bind_group, destroy_bind_group_layout, destroy_pipeline_layout, destroy_shader_module,
    optional_label,
};
use super::pipeline_validate::validate_render_pipeline_spec;
use super::pipeline_values::parse_render_pipeline_descriptor;
use super::table::RenderPipelineEntry;
use super::values::{child_handle, construct_child_handle};
use super::{Devices, Failure, next_handle_id, render_failure};

pub(super) const fn is_destroy_op(op: HostServiceIntrinsic) -> bool {
    use HostServiceIntrinsic as H;
    matches!(
        op,
        H::GraphicsShaderModuleDestroy
            | H::GraphicsBindGroupLayoutDestroy
            | H::GraphicsPipelineLayoutDestroy
            | H::GraphicsBindGroupDestroy
            | H::GraphicsRenderPipelineDestroy
    )
}

pub(super) fn try_run_destroy(
    heap: &Heap,
    devices: &mut Devices,
    op: HostServiceIntrinsic,
    handle: &Value,
) -> Option<Result<Value, Error>> {
    use HostServiceIntrinsic as H;
    let res = match op {
        H::GraphicsShaderModuleDestroy => destroy_shader_module(heap, devices, handle),
        H::GraphicsBindGroupLayoutDestroy => destroy_bind_group_layout(heap, devices, handle),
        H::GraphicsPipelineLayoutDestroy => destroy_pipeline_layout(heap, devices, handle),
        H::GraphicsBindGroupDestroy => destroy_bind_group(heap, devices, handle),
        H::GraphicsRenderPipelineDestroy => destroy_render_pipeline(heap, devices, handle),
        _ => return None,
    };
    Some(res)
}

pub(super) fn try_run_device_op(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    op: HostServiceIntrinsic,
    args: &[Value],
) -> Option<Result<Value, Error>> {
    use HostServiceIntrinsic as H;
    let res = match op {
        H::GraphicsShaderModuleCreate => create_shader_module(heap, devices, device_id, &args[1]),
        H::GraphicsBindGroupLayoutCreate => {
            create_bind_group_layout(heap, devices, device_id, &args[1])
        }
        H::GraphicsPipelineLayoutCreate => {
            create_pipeline_layout(heap, devices, device_id, &args[1])
        }
        H::GraphicsBindGroupCreate => create_bind_group(heap, devices, device_id, &args[1]),
        H::GraphicsRenderPipelineCreate => {
            create_render_pipeline(heap, devices, device_id, &args[1])
        }
        _ => return None,
    };
    Some(res)
}

struct PipelineHandles {
    layout: Option<wgpu::PipelineLayout>,
    vertex_shader: wgpu::ShaderModule,
    fragment_shader: Option<wgpu::ShaderModule>,
}

fn resolve_pipeline_handles(
    devices: &Devices,
    device_id: i64,
    spec: &super::pipeline_values::RenderPipelineSpec,
) -> Result<PipelineHandles, Failure> {
    let res = devices.resources(device_id).ok_or_else(Failure::closed)?;
    let layout = match spec.layout_id {
        Some(id) => Some(
            res.pipeline_layouts
                .get(&id)
                .ok_or_else(|| {
                    Failure::new("Closed", "stale or destroyed graphics pipeline layout")
                })?
                .layout
                .clone(),
        ),
        None => None,
    };
    let vertex_shader = res
        .shader_modules
        .get(&spec.vertex.shader_id)
        .ok_or_else(|| Failure::new("Closed", "stale or destroyed vertex shader module"))?
        .module
        .clone();
    let fragment_shader = match &spec.fragment {
        Some(frag) => Some(
            res.shader_modules
                .get(&frag.shader_id)
                .ok_or_else(|| Failure::new("Closed", "stale or destroyed fragment shader module"))?
                .module
                .clone(),
        ),
        None => None,
    };
    Ok(PipelineHandles {
        layout,
        vertex_shader,
        fragment_shader,
    })
}

fn build_render_pipeline(
    gpu: &super::Gpu,
    spec: &super::pipeline_values::RenderPipelineSpec,
    handles: &PipelineHandles,
) -> Result<wgpu::RenderPipeline, Failure> {
    let attr_vecs: Vec<Vec<wgpu::VertexAttribute>> = spec
        .vertex
        .buffers
        .iter()
        .map(|vb| {
            vb.attributes
                .iter()
                .map(|a| wgpu::VertexAttribute {
                    format: a.format,
                    offset: a.offset,
                    shader_location: a.shader_location,
                })
                .collect()
        })
        .collect();
    let vertex_buffers: Vec<wgpu::VertexBufferLayout<'_>> = spec
        .vertex
        .buffers
        .iter()
        .zip(&attr_vecs)
        .map(|(vb, attrs)| wgpu::VertexBufferLayout {
            array_stride: vb.array_stride,
            step_mode: vb.step_mode,
            attributes: attrs,
        })
        .collect();
    let color_targets: Vec<Option<wgpu::ColorTargetState>> =
        spec.fragment.as_ref().map_or_default(|frag| {
            frag.targets
                .iter()
                .map(|t| {
                    Some(wgpu::ColorTargetState {
                        format: t.format.format,
                        blend: t.blend,
                        write_mask: wgpu::ColorWrites::ALL,
                    })
                })
                .collect()
        });
    let fragment_state = spec
        .fragment
        .as_ref()
        .zip(handles.fragment_shader.as_ref())
        .map(|(frag, module)| wgpu::FragmentState {
            module,
            entry_point: Some(frag.entry_point.as_str()),
            compilation_options: wgpu::PipelineCompilationOptions::default(),
            targets: &color_targets,
        });
    let depth_stencil = spec.depth_stencil.map(|ds| wgpu::DepthStencilState {
        format: ds.format.format,
        depth_write_enabled: ds.depth_write_enabled,
        depth_compare: ds.depth_compare,
        stencil: wgpu::StencilState::default(),
        bias: wgpu::DepthBiasState::default(),
    });
    gpu.checked(|| {
        gpu.device
            .create_render_pipeline(&wgpu::RenderPipelineDescriptor {
                label: optional_label(&spec.label),
                layout: handles.layout.as_ref(),
                vertex: wgpu::VertexState {
                    module: &handles.vertex_shader,
                    entry_point: Some(spec.vertex.entry_point.as_str()),
                    compilation_options: wgpu::PipelineCompilationOptions::default(),
                    buffers: &vertex_buffers,
                },
                primitive: wgpu::PrimitiveState {
                    topology: spec.primitive.topology,
                    strip_index_format: None,
                    front_face: spec.primitive.front_face,
                    cull_mode: spec.primitive.cull_mode,
                    unclipped_depth: false,
                    polygon_mode: wgpu::PolygonMode::Fill,
                    conservative: false,
                },
                depth_stencil,
                multisample: wgpu::MultisampleState::default(),
                fragment: fragment_state,
                multiview: None,
                cache: None,
            })
    })
}

fn create_render_pipeline(
    heap: &mut Heap,
    devices: &mut Devices,
    device_id: i64,
    desc: &Value,
) -> Result<Value, Error> {
    let gpu = match devices.get(device_id) {
        Ok(gpu) => gpu.clone(),
        Err(error) => return render_failure(heap, error),
    };
    let limits = DevicePipelineLimits::from_wgpu(&gpu.device.limits());
    let spec = match parse_render_pipeline_descriptor(heap, desc, device_id) {
        Ok(spec) => spec,
        Err(error) => return render_failure(heap, error),
    };
    if let Err(error) = validate_render_pipeline_spec(&spec, &limits) {
        return render_failure(heap, error);
    }
    if let Err(error) = devices.check_resource_allocation(device_id, 0) {
        return render_failure(heap, error);
    }
    let handles = match resolve_pipeline_handles(devices, device_id, &spec) {
        Ok(handles) => handles,
        Err(error) => return render_failure(heap, error),
    };
    let handle_id = match next_handle_id() {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let pipeline = match build_render_pipeline(&gpu, &spec, &handles) {
        Ok(pipeline) => pipeline,
        Err(error) => return render_failure(heap, error),
    };
    let mut retained_shaders = vec![handles.vertex_shader];
    if let Some(fs) = handles.fragment_shader {
        retained_shaders.push(fs);
    }
    let color_formats = spec
        .fragment
        .as_ref()
        .map_or_default(|f| f.targets.iter().map(|t| t.format.format).collect());
    let depth_format = spec.depth_stencil.map(|d| d.format.format);
    let vertex_buffer_count = spec.vertex.buffers.len();
    let topology = spec.primitive.topology;
    if let Some(res) = devices.resources_mut(device_id) {
        res.insert_render_pipeline(
            handle_id,
            RenderPipelineEntry {
                pipeline,
                retained_layout: handles.layout,
                retained_shaders,
                color_formats,
                depth_format,
                vertex_buffer_count,
                topology,
            },
        );
    }
    let result = construct_child_handle(heap, RENDER_PIPELINE, device_id, handle_id)
        .and_then(|value| ok(heap, value));
    if result.is_err()
        && let Some(res) = devices.resources_mut(device_id)
    {
        res.remove_render_pipeline(handle_id);
    }
    result
}

fn destroy_render_pipeline(
    heap: &Heap,
    devices: &mut Devices,
    handle: &Value,
) -> Result<Value, Error> {
    let (device_id, id) = child_handle(heap, handle, RENDER_PIPELINE)?;
    if let Some(res) = devices.resources_mut(device_id) {
        res.remove_render_pipeline(id);
    }
    Ok(Value::Unit)
}
