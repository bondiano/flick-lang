//! Recorder-based WGSL shader, bind group layout, pipeline layout, bind group,
//! render pipeline, `Window.surface_format`, LIFO cleanup, fault-recovery, and
//! capability tests on both Reference and Engine tiers.

use flick_core::ir::memory::HostServiceIntrinsic as H;
use flick_vm_core::sandbox::{Capability, CapabilitySet, SandboxConfig};
use flick_vm_core::{Error, Heap, ProgramOutcome, Value};
use flick_vm_engine as engine;
use flick_vm_reference as reference;
use flick_vm_stdlib::{HostContext, HostMode, eval_host_service};

use super::{TIERS, TRACE, Tier, install, lower, main_name};

const PIPELINES_PROGRAM: &str = r#"module App.Main exposing (main)
import App
import Vm.Graphics as Graphics exposing (GraphicsError(..))
import Vm.Window as Window

tri_wgsl : String
let tri_wgsl =
  "@vertex fn vs_tri(@location(0) p: vec2<f32>, @location(1) c: vec3<f32>) -> @builtin(position) vec4<f32> { return vec4<f32>(p, 0.0, 1.0); }\n@fragment fn fs_tri() -> @location(0) vec4<f32> { return vec4<f32>(1.0, 0.0, 0.0, 1.0); }"

quad_wgsl : String
let quad_wgsl =
  "@vertex fn vs_quad(@location(0) p: vec2<f32>, @location(1) uv: vec2<f32>, @location(2) rect: vec4<f32>, @location(3) tint: vec4<f32>) -> @builtin(position) vec4<f32> { return vec4<f32>(p, 0.0, 1.0); }\n@fragment fn fs_quad() -> @location(0) vec4<f32> { return vec4<f32>(1.0, 1.0, 1.0, 1.0); }"

main : Unit ->{IO, Async; AppError} Unit
let main () =
  try
    scope {
      let device = Graphics.open_device Graphics.defaults
      let window = Window.open_window device Window.defaults
      let surface_fmt = Window.surface_format window
      if surface_fmt == Graphics.Bgra8UnormSrgb then
        ()
      else
        App.fail "unexpected surface format"

      let tri_shader = Graphics.create_shader_module device {
        label = "triangle.wgsl"
        source = tri_wgsl
      }
      let empty_pl = Graphics.create_pipeline_layout device {
        label = "empty_pl"
        bind_group_layouts = []
      }
      let _tri_pipe = Graphics.create_render_pipeline device {
        label = "triangle"
        layout = Some empty_pl
        vertex = {
          shader = tri_shader
          entry_point = "vs_tri"
          buffers = [
            {
              array_stride = 20
              step_mode = Graphics.StepVertex
              attributes = [
                { format = Graphics.Float32x2; offset = 0; shader_location = 0 },
                { format = Graphics.Float32x3; offset = 8; shader_location = 1 },
              ]
            },
          ]
        }
        fragment = Some {
          shader = tri_shader
          entry_point = "fs_tri"
          targets = [{ format = surface_fmt; blend = Graphics.BlendNone }]
        }
        primitive = Graphics.default_primitive
        depth_stencil = None
      }

      let ubo = Graphics.create_buffer device {
        size = 256
        usage = [Graphics.BufferUniform, Graphics.BufferCopyDst]
      }
      let tex = Graphics.create_texture device (
        Graphics.texture_2d 4 4 Graphics.Rgba8Unorm [
          Graphics.TextureBinding,
          Graphics.TextureCopyDst,
        ]
      )
      let view = Graphics.create_texture_view device tex Graphics.default_texture_view
      let sampler = Graphics.create_sampler device Graphics.default_sampler
      let bgl = Graphics.create_bind_group_layout device {
        label = "quad_bgl"
        entries = [
          { binding = 0; visibility = Graphics.StageVertex; binding_type = Graphics.UniformBuffer },
          { binding = 1; visibility = Graphics.StageFragment; binding_type = Graphics.Texture2D },
          { binding = 2; visibility = Graphics.StageFragment; binding_type = Graphics.SamplerBinding },
        ]
      }
      let pl = Graphics.create_pipeline_layout device {
        label = "quad_pl"
        bind_group_layouts = [bgl]
      }
      let bg = Graphics.create_bind_group device {
        label = "quad_bg"
        layout = bgl
        entries = [
          { binding = 0; resource = Graphics.BufferResource { buffer = ubo; offset = 0; size = 64 } },
          { binding = 1; resource = Graphics.TextureViewResource view },
          { binding = 2; resource = Graphics.SamplerResource sampler },
        ]
      }
      let quad_shader = Graphics.create_shader_module device {
        label = "quad.wgsl"
        source = quad_wgsl
      }
      let quad_pipe = Graphics.create_render_pipeline device {
        label = "instanced_quad"
        layout = Some pl
        vertex = {
          shader = quad_shader
          entry_point = "vs_quad"
          buffers = [
            {
              array_stride = 16
              step_mode = Graphics.StepVertex
              attributes = [
                { format = Graphics.Float32x2; offset = 0; shader_location = 0 },
                { format = Graphics.Float32x2; offset = 8; shader_location = 1 },
              ]
            },
            {
              array_stride = 20
              step_mode = Graphics.StepInstance
              attributes = [
                { format = Graphics.Float32x4; offset = 0; shader_location = 2 },
                { format = Graphics.Unorm8x4; offset = 16; shader_location = 3 },
              ]
            },
          ]
        }
        fragment = Some {
          shader = quad_shader
          entry_point = "fs_quad"
          targets = [{ format = surface_fmt; blend = Graphics.BlendAlpha }]
        }
        primitive = {
          topology = Graphics.TriangleStrip
          cull_mode = Graphics.CullBack
          front_face = Graphics.Ccw
        }
        depth_stencil = Some {
          format = Graphics.Depth24Plus
          depth_write_enabled = true
          depth_compare = Graphics.CompareLess
        }
      }

      // Reuse pipeline and bind group across multiple frames without recreating them.
      let draw_frame = fun _ ->
        Window.with_frame window (fun frame ->
          let _ = (quad_pipe, bg)
          Graphics.clear frame { r = 0.1; g = 0.2; b = 0.3; a = 1.0 }
          Window.Present
        )
      draw_frame ()
      draw_frame ()
      ()
    }
  with
  | GraphicsError failure -> App.fail failure.message
"#;

#[test]
fn triangle_and_instanced_quad_pipelines_reuse_across_frames_and_clean_up_lifo() {
    use H::*;
    let (program, root) = lower(PIPELINES_PROGRAM);
    for tier in TIERS {
        let trace = tier.run(&program, &root, None);
        assert_eq!(trace.sim.live_handles(), 0, "{tier:?} leaked handles");
        assert_eq!(trace.finishes, ["Vm.Window.Decision.Present"; 2]);
        assert!(
            trace.ops.contains(&WindowSurfaceFormat),
            "{tier:?} expected WindowSurfaceFormat"
        );
        assert!(
            trace.ops.ends_with(&[
                GraphicsRenderPipelineDestroy,
                GraphicsShaderModuleDestroy,
                GraphicsBindGroupDestroy,
                GraphicsPipelineLayoutDestroy,
                GraphicsBindGroupLayoutDestroy,
                GraphicsSamplerDestroy,
                GraphicsTextureViewDestroy,
                GraphicsTextureDestroy,
                GraphicsBufferDestroy,
                GraphicsRenderPipelineDestroy,
                GraphicsPipelineLayoutDestroy,
                GraphicsShaderModuleDestroy,
                WindowClose,
                GraphicsClose,
            ]),
            "{tier:?} unexpected LIFO cleanup tail: {:?}",
            trace.ops
        );
    }
}

#[test]
fn mid_scope_pipeline_faults_release_only_already_acquired_handles() {
    use H::*;
    let (program, root) = lower(PIPELINES_PROGRAM);
    for tier in TIERS {
        for fault in [
            GraphicsShaderModuleCreate,
            GraphicsBindGroupLayoutCreate,
            GraphicsPipelineLayoutCreate,
            GraphicsBindGroupCreate,
            GraphicsRenderPipelineCreate,
            WindowSurfaceFormat,
        ] {
            let trace = tier.run(&program, &root, Some(fault));
            assert_eq!(trace.sim.live_handles(), 0, "{tier:?} fault={fault:?}");
            assert_eq!(
                trace.ops.last().copied(),
                Some(GraphicsClose),
                "{tier:?} fault={fault:?}"
            );
        }
    }
}

#[test]
fn capabilities_are_enforced_for_all_pipeline_and_surface_format_ops() {
    use H::*;
    install();
    let (program, _) = lower(PIPELINES_PROGRAM);
    let grants = CapabilitySet::all().deny(Capability::Graphics);
    let sandbox = SandboxConfig {
        capabilities: grants,
        ..SandboxConfig::untrusted()
    };
    let mut heap = Heap::new();
    for tier in TIERS {
        let entry = main_name();
        let report = match tier {
            Tier::Reference => reference::execute_sandboxed_main_program_outcome(
                &mut heap,
                &program,
                &entry,
                HostMode::LiveOs,
                &sandbox,
            ),
            Tier::Engine => engine::execute_sandboxed_main_program_outcome(
                &mut heap,
                &program,
                &entry,
                HostMode::LiveOs,
                &sandbox,
            )
            .expect("prepare"),
        };
        assert!(
            matches!(
                report.outcome,
                ProgramOutcome::Fault(Error::CapabilityDenied {
                    capability: Capability::Graphics,
                    ..
                })
            ),
            "{tier:?} {report:?}"
        );
    }
    let mut fuel = u64::MAX;
    let mut stdout = String::new();
    let mut hooks =
        HostContext::new(&mut fuel, HostMode::LiveOs, &mut stdout).with_capabilities(grants);
    for op in [
        GraphicsShaderModuleCreate,
        GraphicsShaderModuleDestroy,
        GraphicsBindGroupLayoutCreate,
        GraphicsBindGroupLayoutDestroy,
        GraphicsPipelineLayoutCreate,
        GraphicsPipelineLayoutDestroy,
        GraphicsBindGroupCreate,
        GraphicsBindGroupDestroy,
        GraphicsRenderPipelineCreate,
        GraphicsRenderPipelineDestroy,
        WindowSurfaceFormat,
    ] {
        let args: Vec<Value> = (0..op.arity()).map(|_| Value::Unit).collect();
        assert!(
            matches!(
                eval_host_service(&mut heap, op, &args, &mut hooks),
                Err(Error::CapabilityDenied {
                    capability: Capability::Graphics,
                    ..
                })
            ),
            "{op:?} must require Capability::Graphics"
        );
    }
    let no_win = CapabilitySet::all().deny(Capability::Window);
    let mut win_hooks =
        HostContext::new(&mut fuel, HostMode::LiveOs, &mut stdout).with_capabilities(no_win);
    assert!(matches!(
        eval_host_service(
            &mut heap,
            WindowSurfaceFormat,
            &[Value::Unit],
            &mut win_hooks
        ),
        Err(Error::CapabilityDenied {
            capability: Capability::Window,
            ..
        })
    ));
    assert!(TRACE.take().ops.is_empty());
    heap.finish().expect("no leaks");
}
