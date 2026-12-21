//! Recorder-based negative validation and post-failure session recovery tests
//! for shaders, bind group layouts, pipeline layouts, bind groups, and render
//! pipelines on both Reference and Engine tiers.

use super::{TIERS, lower};

const VALIDATION_AND_RECOVERY_PROGRAM: &str = r#"module App.Main exposing (main)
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
      App.fail (label ++ ": message missing needle '" ++ needle ++ "': " ++ failure.message)

valid_wgsl : String
let valid_wgsl =
  "@vertex fn vs_ok() -> @builtin(position) vec4<f32> { return vec4<f32>(0.0); }\n@fragment fn fs_ok() -> @location(0) vec4<f32> { return vec4<f32>(1.0); }"

main : Unit ->{IO, Async; AppError} Unit
let main () =
  try
    scope {
      let d1 = Graphics.open_device Graphics.defaults
      let d2 = Graphics.open_device Graphics.defaults

      // Invalid WGSL preserves label and does not poison the device.
      expect_err "bad wgsl" Graphics.Invalid "broken.wgsl" (fun () -> scope {
        let _ = Graphics.create_shader_module d1 { label = "broken.wgsl"; source = "SYNTAX_ERR" }
        ()
      })
      expect_err "empty wgsl" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_shader_module d1 { label = "empty"; source = "   " }
        ()
      })

      let s1 = Graphics.create_shader_module d1 { label = "ok1"; source = valid_wgsl }
      let s2 = Graphics.create_shader_module d2 { label = "ok2"; source = valid_wgsl }

      // Absent entry points.
      expect_err "missing vs" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_render_pipeline d1 {
          label = "p"
          layout = None
          vertex = { shader = s1; entry_point = "no_such_vs"; buffers = [] }
          fragment = Some {
            shader = s1
            entry_point = "fs_ok"
            targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendNone }]
          }
          primitive = Graphics.default_primitive
          depth_stencil = None
        }
        ()
      })
      expect_err "missing fs" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_render_pipeline d1 {
          label = "p"
          layout = None
          vertex = { shader = s1; entry_point = "vs_ok"; buffers = [] }
          fragment = Some {
            shader = s1
            entry_point = "no_such_fs"
            targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendNone }]
          }
          primitive = Graphics.default_primitive
          depth_stencil = None
        }
        ()
      })

      // Duplicate bind group layout slot.
      expect_err "dup bgl slot" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_bind_group_layout d1 {
          label = "dup"
          entries = [
            { binding = 0; visibility = Graphics.StageVertex; binding_type = Graphics.UniformBuffer },
            { binding = 0; visibility = Graphics.StageFragment; binding_type = Graphics.Texture2D },
          ]
        }
        ()
      })

      let bgl1 = Graphics.create_bind_group_layout d1 {
        label = "bgl1"
        entries = [
          { binding = 0; visibility = Graphics.StageVertex; binding_type = Graphics.UniformBuffer },
          { binding = 1; visibility = Graphics.StageFragment; binding_type = Graphics.Texture2D },
          { binding = 2; visibility = Graphics.StageFragment; binding_type = Graphics.SamplerBinding },
        ]
      }
      let bgl2 = Graphics.create_bind_group_layout d2 { label = "bgl2"; entries = [] }
      let ubo1 = Graphics.create_buffer d1 { size = 512; usage = [Graphics.BufferUniform] }
      let vbuf1 = Graphics.create_buffer d1 { size = 64; usage = [Graphics.BufferVertex] }
      let ubo2 = Graphics.create_buffer d2 { size = 64; usage = [Graphics.BufferUniform] }
      let tex1 = Graphics.create_texture d1 (
        Graphics.texture_2d 2 2 Graphics.Rgba8Unorm [Graphics.TextureBinding]
      )
      let view1 = Graphics.create_texture_view d1 tex1 Graphics.default_texture_view
      let depth_tex = Graphics.create_texture d1 (
        Graphics.texture_2d 2 2 Graphics.Depth24Plus [Graphics.TextureBinding]
      )
      let depth_view = Graphics.create_texture_view d1 depth_tex Graphics.default_texture_view
      let samp1 = Graphics.create_sampler d1 Graphics.default_sampler

      expect_err "missing binding" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_bind_group d1 {
          label = "bg"
          layout = bgl1
          entries = [
            { binding = 0; resource = Graphics.BufferResource { buffer = ubo1; offset = 0; size = 64 } },
          ]
        }
        ()
      })
      expect_err "type mismatch" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_bind_group d1 {
          label = "bg"
          layout = bgl1
          entries = [
            { binding = 0; resource = Graphics.BufferResource { buffer = ubo1; offset = 0; size = 64 } },
            { binding = 1; resource = Graphics.SamplerResource samp1 },
            { binding = 2; resource = Graphics.SamplerResource samp1 },
          ]
        }
        ()
      })
      expect_err "unaligned ubo" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_bind_group d1 {
          label = "bg"
          layout = bgl1
          entries = [
            { binding = 0; resource = Graphics.BufferResource { buffer = ubo1; offset = 16; size = 64 } },
            { binding = 1; resource = Graphics.TextureViewResource view1 },
            { binding = 2; resource = Graphics.SamplerResource samp1 },
          ]
        }
        ()
      })
      expect_err "non uniform buffer" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_bind_group d1 {
          label = "bg"
          layout = bgl1
          entries = [
            { binding = 0; resource = Graphics.BufferResource { buffer = vbuf1; offset = 0; size = 64 } },
            { binding = 1; resource = Graphics.TextureViewResource view1 },
            { binding = 2; resource = Graphics.SamplerResource samp1 },
          ]
        }
        ()
      })
      expect_err "depth view in Texture2D" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_bind_group d1 {
          label = "bg"
          layout = bgl1
          entries = [
            { binding = 0; resource = Graphics.BufferResource { buffer = ubo1; offset = 0; size = 64 } },
            { binding = 1; resource = Graphics.TextureViewResource depth_view },
            { binding = 2; resource = Graphics.SamplerResource samp1 },
          ]
        }
        ()
      })
      expect_err "wrong device ubo" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_bind_group d1 {
          label = "bg"
          layout = bgl1
          entries = [
            { binding = 0; resource = Graphics.BufferResource { buffer = ubo2; offset = 0; size = 64 } },
            { binding = 1; resource = Graphics.TextureViewResource view1 },
            { binding = 2; resource = Graphics.SamplerResource samp1 },
          ]
        }
        ()
      })
      expect_err "wrong device bgl in pl" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_pipeline_layout d1 { label = "pl"; bind_group_layouts = [bgl2] }
        ()
      })
      expect_err "wrong device shader" Graphics.Invalid "" (fun () -> scope {
        let _ = Graphics.create_render_pipeline d1 {
          label = "p"
          layout = None
          vertex = { shader = s2; entry_point = "vs_ok"; buffers = [] }
          fragment = Some {
            shader = s1
            entry_point = "fs_ok"
            targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendNone }]
          }
          primitive = Graphics.default_primitive
          depth_stencil = None
        }
        ()
      })
      expect_err "color format as depth" Graphics.Unsupported "" (fun () -> scope {
        let _ = Graphics.create_render_pipeline d1 {
          label = "p"
          layout = None
          vertex = { shader = s1; entry_point = "vs_ok"; buffers = [] }
          fragment = Some {
            shader = s1
            entry_point = "fs_ok"
            targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendNone }]
          }
          primitive = Graphics.default_primitive
          depth_stencil = Some {
            format = Graphics.Rgba8Unorm
            depth_write_enabled = true
            depth_compare = Graphics.CompareLess
          }
        }
        ()
      })

      // Session recovery: d1 still creates a valid bind group, layout and pipeline.
      let pl1 = Graphics.create_pipeline_layout d1 { label = "ok_pl"; bind_group_layouts = [bgl1] }
      let _bg1 = Graphics.create_bind_group d1 {
        label = "ok_bg"
        layout = bgl1
        entries = [
          { binding = 0; resource = Graphics.BufferResource { buffer = ubo1; offset = 256; size = 64 } },
          { binding = 1; resource = Graphics.TextureViewResource view1 },
          { binding = 2; resource = Graphics.SamplerResource samp1 },
        ]
      }
      let _pipe1 = Graphics.create_render_pipeline d1 {
        label = "recovered"
        layout = Some pl1
        vertex = { shader = s1; entry_point = "vs_ok"; buffers = [] }
        fragment = Some {
          shader = s1
          entry_point = "fs_ok"
          targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendAdditive }]
        }
        primitive = {
          topology = Graphics.LineList
          cull_mode = Graphics.CullFront
          front_face = Graphics.Cw
        }
        depth_stencil = None
      }
      ()
    }
  with
  | GraphicsError failure -> App.fail failure.message
"#;

#[test]
fn invalid_wgsl_layouts_bindings_and_wrong_device_leave_session_healthy() {
    let (program, root) = lower(VALIDATION_AND_RECOVERY_PROGRAM);
    for tier in TIERS {
        let trace = tier.run(&program, &root, None);
        assert_eq!(trace.sim.live_handles(), 0, "{tier:?} leaked handles");
    }
}
