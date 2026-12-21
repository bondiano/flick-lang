//! Live offscreen `wgpu` tests for WGSL shader compilation, bind group layouts,
//! pipeline layouts, bind groups, render pipelines (triangle + instanced
//! textured quad), error diagnostics, and post-failure session recovery on both
//! Reference and Engine tiers.

use std::env;

use flick_vm_core::{Heap, ProgramOutcome};
use flick_vm_engine as engine;
use flick_vm_reference as reference;
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::host::error_format::app_error_message;

use super::{TIERS, Tier, USE_NATIVE, install, lower, main_name};

struct NativeGuard;
impl NativeGuard {
    fn enter() -> Self {
        USE_NATIVE.set(true);
        Self
    }
}
impl Drop for NativeGuard {
    fn drop(&mut self) {
        USE_NATIVE.set(false);
    }
}

const LIVE_PIPELINES_PROGRAM: &str = r#"module App.Main exposing (main)
import App
import String
import Vm.Graphics as Graphics exposing (GraphicsError(..))

expect_err :
  String -> Graphics.Reason -> String -> (Unit ->{IO, Async; GraphicsError} Unit)^c ->{IO, Async; AppError}
  Unit
let expect_err label wanted needle op =
  let got =
    try
      op ()
      None
    with
    | GraphicsError failure -> Some failure
  match got with
  | None -> App.fail (label ++ ": expected failure")
  | Some failure ->
    if failure.reason != wanted then
      App.fail (label ++ ": wrong reason: " ++ failure.message)
    else if needle != "" && not (String.contains needle failure.message) then
      App.fail (label ++ ": message missing '" ++ needle ++ "': " ++ failure.message)

tri_wgsl : String
let tri_wgsl = """
struct VsOut {
  @builtin(position) pos: vec4<f32>,
  @location(0) color: vec3<f32>,
}

@vertex
fn vs_main(@location(0) pos: vec2<f32>, @location(1) color: vec3<f32>) -> VsOut {
  var out: VsOut;
  out.pos = vec4<f32>(pos, 0.0, 1.0);
  out.color = color;
  return out;
}

@fragment
fn fs_main(in: VsOut) -> @location(0) vec4<f32> {
  return vec4<f32>(in.color, 1.0);
}
"""

quad_wgsl : String
let quad_wgsl = """
struct Camera {
  view_proj: mat4x4<f32>,
}

@group(0) @binding(0) var<uniform> camera: Camera;
@group(0) @binding(1) var sprite_tex: texture_2d<f32>;
@group(0) @binding(2) var sprite_sampler: sampler;

struct VsOut {
  @builtin(position) pos: vec4<f32>,
  @location(0) uv: vec2<f32>,
  @location(1) tint: vec4<f32>,
}

@vertex
fn vs_quad(
  @location(0) corner: vec2<f32>,
  @location(1) uv: vec2<f32>,
  @location(2) rect: vec4<f32>,
  @location(3) tint: vec4<f32>,
  @location(4) depth: f32,
  @location(5) flags: u32,
  @location(6) layer: i32,
) -> VsOut {
  var out: VsOut;
  let world = vec4<f32>(rect.xy + corner * rect.zw, depth + f32(layer) * 0.001 + f32(flags) * 0.0, 1.0);
  out.pos = camera.view_proj * world;
  out.uv = uv;
  out.tint = tint;
  return out;
}

@fragment
fn fs_quad(in: VsOut) -> @location(0) vec4<f32> {
  return textureSample(sprite_tex, sprite_sampler, in.uv) * in.tint;
}
"""

main : Unit ->{IO, Async; AppError} Unit
let main () =
  try
    scope {
      let d1 = Graphics.open_device Graphics.defaults
      let d2 = Graphics.open_device Graphics.defaults

      // 1. Valid untextured triangle pipeline (both implicit None layout and explicit empty layout).
      let tri_shader = Graphics.create_shader_module d1 { label = "tri.wgsl"; source = tri_wgsl }
      let empty_pl = Graphics.create_pipeline_layout d1 { label = "empty_pl"; bind_group_layouts = [] }
      let _tri_auto = Graphics.create_render_pipeline d1 {
        label = "triangle_auto"
        layout = None
        vertex = {
          shader = tri_shader
          entry_point = "vs_main"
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
          entry_point = "fs_main"
          targets = [{ format = Graphics.Bgra8UnormSrgb; blend = Graphics.BlendNone }]
        }
        primitive = Graphics.default_primitive
        depth_stencil = None
      }
      let _tri_explicit = Graphics.create_render_pipeline d1 {
        label = "triangle_lines"
        layout = Some empty_pl
        vertex = {
          shader = tri_shader
          entry_point = "vs_main"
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
          entry_point = "fs_main"
          targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendAdditive }]
        }
        primitive = {
          topology = Graphics.LineList
          cull_mode = Graphics.CullFront
          front_face = Graphics.Cw
        }
        depth_stencil = None
      }

      // 2. Valid instanced textured quad pipeline (all 7 VertexFormats, UBO + Texture2D + Sampler, alpha blend + depth).
      let quad_shader = Graphics.create_shader_module d1 { label = "quad.wgsl"; source = quad_wgsl }
      let bgl = Graphics.create_bind_group_layout d1 {
        label = "quad_bgl"
        entries = [
          { binding = 0; visibility = Graphics.StageVertex; binding_type = Graphics.UniformBuffer },
          { binding = 1; visibility = Graphics.StageFragment; binding_type = Graphics.Texture2D },
          { binding = 2; visibility = Graphics.StageFragment; binding_type = Graphics.SamplerBinding },
        ]
      }
      let quad_pl = Graphics.create_pipeline_layout d1 {
        label = "quad_pl"
        bind_group_layouts = [bgl]
      }
      let ubo = Graphics.create_buffer d1 {
        size = 512
        usage = [Graphics.BufferUniform, Graphics.BufferCopyDst]
      }
      let tex = Graphics.create_texture d1 (
        Graphics.texture_2d 4 4 Graphics.Rgba8Unorm [
          Graphics.TextureBinding,
          Graphics.TextureCopyDst,
        ]
      )
      let view = Graphics.create_texture_view d1 tex Graphics.default_texture_view
      let sampler = Graphics.create_sampler d1 Graphics.default_sampler
      let _bg = Graphics.create_bind_group d1 {
        label = "quad_bg"
        layout = bgl
        entries = [
          { binding = 0; resource = Graphics.BufferResource { buffer = ubo; offset = 256; size = 64 } },
          { binding = 1; resource = Graphics.TextureViewResource view },
          { binding = 2; resource = Graphics.SamplerResource sampler },
        ]
      }
      let _quad_pipe = Graphics.create_render_pipeline d1 {
        label = "instanced_quad"
        layout = Some quad_pl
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
              array_stride = 32
              step_mode = Graphics.StepInstance
              attributes = [
                { format = Graphics.Float32x4; offset = 0; shader_location = 2 },
                { format = Graphics.Unorm8x4; offset = 16; shader_location = 3 },
                { format = Graphics.Float32; offset = 20; shader_location = 4 },
                { format = Graphics.Uint32; offset = 24; shader_location = 5 },
                { format = Graphics.Sint32; offset = 28; shader_location = 6 },
              ]
            },
          ]
        }
        fragment = Some {
          shader = quad_shader
          entry_point = "fs_quad"
          targets = [{ format = Graphics.Rgba8UnormSrgb; blend = Graphics.BlendAlpha }]
        }
        primitive = {
          topology = Graphics.TriangleStrip
          cull_mode = Graphics.CullBack
          front_face = Graphics.Ccw
        }
        depth_stencil = Some {
          format = Graphics.Depth24Plus
          depth_write_enabled = true
          depth_compare = Graphics.CompareLessEqual
        }
      }

      // 3. Negative checks against live wgpu: invalid WGSL, absent entry points, incompatible layout,
      //    missing binding, wrong-device resources.
      expect_err "invalid wgsl label" Graphics.Invalid "bad_shader.wgsl" (fun () -> scope {
        let _ = Graphics.create_shader_module d1 {
          label = "bad_shader.wgsl"
          source = "@vertex\nfn vs_bad() -> @builtin(position) vec4<f32> {\n  return unknown_ident;\n}"
        }
        ()
      })
      expect_err "invalid wgsl location" Graphics.Invalid "3:" (fun () -> scope {
        let _ = Graphics.create_shader_module d1 {
          label = "loc_shader.wgsl"
          source = "@vertex\nfn vs_bad() -> @builtin(position) vec4<f32> {\n  return unknown_ident;\n}"
        }
        ()
      })
      expect_err "absent vertex entry" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_render_pipeline d1 {
          label = "bad_vs"
          layout = None
          vertex = { shader = tri_shader; entry_point = "does_not_exist"; buffers = [] }
          fragment = Some {
            shader = tri_shader
            entry_point = "fs_main"
            targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendNone }]
          }
          primitive = Graphics.default_primitive
          depth_stencil = None
        }
        ()
      })
      expect_err "absent fragment entry" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_render_pipeline d1 {
          label = "bad_fs"
          layout = None
          vertex = {
            shader = tri_shader
            entry_point = "vs_main"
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
            entry_point = "missing_fs"
            targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendNone }]
          }
          primitive = Graphics.default_primitive
          depth_stencil = None
        }
        ()
      })
      expect_err "incompatible layout" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_render_pipeline d1 {
          label = "bad_layout"
          layout = Some empty_pl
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
                array_stride = 32
                step_mode = Graphics.StepInstance
                attributes = [
                  { format = Graphics.Float32x4; offset = 0; shader_location = 2 },
                  { format = Graphics.Unorm8x4; offset = 16; shader_location = 3 },
                  { format = Graphics.Float32; offset = 20; shader_location = 4 },
                  { format = Graphics.Uint32; offset = 24; shader_location = 5 },
                  { format = Graphics.Sint32; offset = 28; shader_location = 6 },
                ]
              },
            ]
          }
          fragment = Some {
            shader = quad_shader
            entry_point = "fs_quad"
            targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendNone }]
          }
          primitive = Graphics.default_primitive
          depth_stencil = None
        }
        ()
      })
      expect_err "missing binding" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_bind_group d1 {
          label = "incomplete"
          layout = bgl
          entries = [
            { binding = 0; resource = Graphics.BufferResource { buffer = ubo; offset = 0; size = 64 } },
          ]
        }
        ()
      })
      let d2_ubo = Graphics.create_buffer d2 { size = 64; usage = [Graphics.BufferUniform] }
      expect_err "wrong device resource" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_bind_group d1 {
          label = "wrong_dev"
          layout = bgl
          entries = [
            { binding = 0; resource = Graphics.BufferResource { buffer = d2_ubo; offset = 0; size = 64 } },
            { binding = 1; resource = Graphics.TextureViewResource view },
            { binding = 2; resource = Graphics.SamplerResource sampler },
          ]
        }
        ()
      })

      // 4. Recovery: after all failed creations above, d1 still builds a fresh valid pipeline.
      let recovered_shader = Graphics.create_shader_module d1 { label = "recovered.wgsl"; source = tri_wgsl }
      let _recovered_pipe = Graphics.create_render_pipeline d1 {
        label = "recovered_pipe"
        layout = None
        vertex = {
          shader = recovered_shader
          entry_point = "vs_main"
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
          shader = recovered_shader
          entry_point = "fs_main"
          targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendNone }]
        }
        primitive = Graphics.default_primitive
        depth_stencil = None
      }
      ()
    }
  with
  | GraphicsError failure ->
    match failure.reason with
    | Graphics.Unavailable -> App.fail ("NO_ADAPTER:" ++ failure.message)
    | _ -> App.fail failure.message
"#;

#[test]
fn offscreen_wgpu_shaders_bind_groups_and_render_pipelines_on_both_tiers() {
    install();
    let require_gpu = env::var_os("FLICK_TEST_GPU").is_some();
    let (program, root) = lower(LIVE_PIPELINES_PROGRAM);
    let _guard = NativeGuard::enter();
    for tier in TIERS {
        let mut heap = Heap::new();
        let entry = main_name();
        let report = match tier {
            Tier::Reference => reference::execute_rooted_main_program_outcome_with_args(
                &mut heap,
                &program,
                &entry,
                &root,
                5_000_000,
                HostMode::LiveOs,
                vec![],
            ),
            Tier::Engine => engine::execute_rooted_main_program_outcome_with_args(
                &mut heap,
                &program,
                &entry,
                &root,
                5_000_000,
                HostMode::LiveOs,
                vec![],
            )
            .expect("prepare"),
        };
        match &report.outcome {
            ProgramOutcome::Returned(_) => {}
            ProgramOutcome::Raised(err) => {
                let msg = app_error_message(&heap, err).unwrap_or_default();
                report.outcome.release(&mut heap).expect("release");
                heap.finish().expect("leak");
                if !require_gpu && msg.starts_with("NO_ADAPTER:") {
                    return;
                }
                panic!("{tier:?} failed: {msg}");
            }
            other => panic!("{tier:?} unexpected outcome: {other:?}"),
        }
        report.outcome.release(&mut heap).expect("release");
        heap.finish().expect("no leaked heap objects");
    }
}
