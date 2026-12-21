//! Live offscreen `wgpu` rendering tests executing real Flick render-pass
//! programs on BOTH Reference and Engine tiers (no window/display server):
//! 1. Clear color (`Rgba8Unorm`) pixel readback vs exact expected RGBA (±1/255).
//! 2. WGSL colored triangle interior & background readback (±2/255).
//! 3. Indexed + instanced textured quads with uniform bind group, viewport,
//!    scissor clip, and `Depth24Plus` depth occlusion (±2/255).
//! 4. Scratch buffer reuse across frames (both `write_buffer` reuse and
//!    inner-scope scratch buffers dropped right after `submit`) without waits.
//! 5. Rejected batches submit zero partial GPU work (prior target preserved).

#[path = "live_render_reject.rs"]
mod reject;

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

const LIVE_RENDER_PROGRAM: &str = r#"module App.Main exposing (main)
import App
import Bytes
import Int
import List
import Result
import Vm.Graphics as Graphics exposing (GraphicsError(..))

mk_bytes : List Int ->{} Bytes.Bytes
let mk_bytes xs = Result.with_default Bytes.empty (Bytes.from_list xs)

// IEEE-754 little-endian f32 constants for vertex and uniform buffers.
f_0 : List Int
let f_0 = [0, 0, 0, 0]
f_p02 : List Int
let f_p02 = [205, 204, 76, 62]
f_p04 : List Int
let f_p04 = [205, 204, 204, 62]
f_p05 : List Int
let f_p05 = [0, 0, 0, 63]
f_n05 : List Int
let f_n05 = [0, 0, 0, 191]
f_p08 : List Int
let f_p08 = [205, 204, 76, 63]
f_p1 : List Int
let f_p1 = [0, 0, 128, 63]
f_n1 : List Int
let f_n1 = [0, 0, 128, 191]
f_p12 : List Int
let f_p12 = [154, 153, 153, 63]
f_p2 : List Int
let f_p2 = [0, 0, 0, 64]

byte_at : List Int -> Int -> Int
let byte_at xs i =
  match List.get i xs with
  | Some v -> v
  | None -> -999

abs_diff : Int -> Int -> Int
let abs_diff a b = if a >= b then a - b else b - a

type alias PixelExpect = {
  width : Int
  x : Int
  y : Int
  r : Int
  g : Int
  b : Int
  tol : Int
}

check_pixel : String -> List Int -> PixelExpect ->{; AppError} Unit
let check_pixel label pixels exp =
  let base = (exp.y * exp.width + exp.x) * 4
  let r = byte_at pixels base
  let g = byte_at pixels (base + 1)
  let b = byte_at pixels (base + 2)
  let a = byte_at pixels (base + 3)
  if
    abs_diff r exp.r > exp.tol
    || abs_diff g exp.g > exp.tol
    || abs_diff b exp.b > exp.tol
    || abs_diff a 255 > exp.tol
  then
    App.fail (
      label
      ++ " got ("
      ++ Int.to_string r
      ++ ","
      ++ Int.to_string g
      ++ ","
      ++ Int.to_string b
      ++ ","
      ++ Int.to_string a
      ++ ")"
    )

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
struct Uniforms {
  tint: vec4<f32>,
}

@group(0) @binding(0) var<uniform> u: Uniforms;
@group(0) @binding(1) var tex: texture_2d<f32>;
@group(0) @binding(2) var samp: sampler;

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
  @location(3) depth: f32,
  @location(4) inst_tint: vec4<f32>,
) -> VsOut {
  var out: VsOut;
  let xy = rect.xy + corner * rect.zw;
  out.pos = vec4<f32>(xy, depth, 1.0);
  out.uv = uv;
  out.tint = inst_tint;
  return out;
}

@fragment
fn fs_quad(in: VsOut) -> @location(0) vec4<f32> {
  return textureSample(tex, samp, in.uv) * u.tint * in.tint;
}
"""

tri_bytes : List Int -> List Int -> List Int -> Bytes.Bytes
let tri_bytes cr cg cb =
  let v0 = f_0 ++ f_p05 ++ cr ++ cg ++ cb
  let v1 = f_n05 ++ f_n05 ++ cr ++ cg ++ cb
  let v2 = f_p05 ++ f_n05 ++ cr ++ cg ++ cb
  mk_bytes (v0 ++ v1 ++ v2)

type alias TriCtx (c : CaptureRow) = {
  d : Graphics.Device^c
  q : Graphics.Queue^c
  view : Graphics.TextureView^c
  pipe : Graphics.RenderPipeline^c
}

draw_tri : TriCtx c -> Graphics.Buffer^b ->{IO; GraphicsError} Unit
let draw_tri ctx vb =
  let enc = Graphics.create_command_encoder ctx.d
  Graphics.with_render_pass enc {
    color_attachments = [
      Graphics.color_attachment
        ctx.view
        (Graphics.Clear { r = 0.0; g = 0.0; b = 0.0; a = 1.0 })
        Graphics.Store,
    ]
    depth_stencil = None
  } (fun p ->
    Graphics.set_pipeline p ctx.pipe
    Graphics.set_vertex_buffer p 0 vb Graphics.entire_buffer
    Graphics.draw p (Graphics.draw_vertices 3)
  )
  let _ = Graphics.submit ctx.q [Graphics.finish enc]
  ()

main : Unit ->{IO, Async; AppError} Unit
let main () =
  try
    scope {
      let d = Graphics.open_device Graphics.defaults
      let q = Graphics.queue d

      // 1. Clear color (Rgba8Unorm): exact expected RGBA [64, 128, 191, 255] within +-1/255.
      let t1 = Graphics.create_texture d (
        Graphics.texture_2d 16 16 Graphics.Rgba8Unorm [
          Graphics.RenderAttachment,
          Graphics.TextureCopySrc,
        ]
      )
      let v1 = Graphics.create_texture_view d t1 Graphics.default_texture_view
      let enc1 = Graphics.create_command_encoder d
      Graphics.with_render_pass enc1 {
        color_attachments = [
          Graphics.color_attachment
            v1
            (Graphics.Clear { r = 0.25; g = 0.5; b = 0.75; a = 1.0 })
            Graphics.Store,
        ]
        depth_stencil = None
      } (fun _ -> ())
      let _sub1 = Graphics.submit q [Graphics.finish enc1]
      let px1 = Bytes.to_list (Graphics.read_texture d t1 (Graphics.full_region 16 16))
      check_pixel "clear corner0" px1 { width = 16; x = 0; y = 0; r = 64; g = 128; b = 191; tol = 1 }
      check_pixel "clear center" px1 { width = 16; x = 8; y = 8; r = 64; g = 128; b = 191; tol = 1 }
      check_pixel "clear corner1" px1 { width = 16; x = 15; y = 15; r = 64; g = 128; b = 191; tol = 1 }

      // 2. WGSL colored triangle: interior [204,102,51,255], outside [26,51,77,255] (+-2/255).
      let tri_shader = Graphics.create_shader_module d { label = "tri.wgsl"; source = tri_wgsl }
      let tri_pipe = Graphics.create_render_pipeline d {
        label = "tri_pipe"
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
          targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendNone }]
        }
        primitive = Graphics.default_primitive
        depth_stencil = None
      }
      let tri_vb = Graphics.create_buffer d {
        size = 60
        usage = [Graphics.BufferVertex, Graphics.BufferCopyDst]
      }
      Graphics.write_buffer d tri_vb 0 (tri_bytes f_p08 f_p04 f_p02)
      let t2 = Graphics.create_texture d (
        Graphics.texture_2d 32 32 Graphics.Rgba8Unorm [
          Graphics.RenderAttachment,
          Graphics.TextureCopySrc,
        ]
      )
      let v2 = Graphics.create_texture_view d t2 Graphics.default_texture_view
      let enc2 = Graphics.create_command_encoder d
      Graphics.with_render_pass enc2 {
        color_attachments = [
          Graphics.color_attachment
            v2
            (Graphics.Clear { r = 0.1; g = 0.2; b = 0.3; a = 1.0 })
            Graphics.Store,
        ]
        depth_stencil = None
      } (fun p ->
        Graphics.set_pipeline p tri_pipe
        Graphics.set_vertex_buffer p 0 tri_vb Graphics.entire_buffer
        Graphics.draw p (Graphics.draw_vertices 3)
      )
      let _sub2 = Graphics.submit q [Graphics.finish enc2]
      let px2 = Bytes.to_list (Graphics.read_texture d t2 (Graphics.full_region 32 32))
      check_pixel "tri interior" px2 { width = 32; x = 16; y = 16; r = 204; g = 102; b = 51; tol = 2 }
      check_pixel "tri outside" px2 { width = 32; x = 1; y = 1; r = 26; g = 51; b = 77; tol = 2 }

      // 3. Indexed + instanced textured quads + UBO + viewport + scissor + Depth24Plus depth test.
      let quad_shader = Graphics.create_shader_module d { label = "quad.wgsl"; source = quad_wgsl }
      let bgl = Graphics.create_bind_group_layout d {
        label = "quad_bgl"
        entries = [
          { binding = 0; visibility = Graphics.StageFragment; binding_type = Graphics.UniformBuffer },
          { binding = 1; visibility = Graphics.StageFragment; binding_type = Graphics.Texture2D },
          { binding = 2; visibility = Graphics.StageFragment; binding_type = Graphics.SamplerBinding },
        ]
      }
      let pl = Graphics.create_pipeline_layout d { label = "quad_pl"; bind_group_layouts = [bgl] }
      let quad_pipe = Graphics.create_render_pipeline d {
        label = "quad_pipe"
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
              array_stride = 24
              step_mode = Graphics.StepInstance
              attributes = [
                { format = Graphics.Float32x4; offset = 0; shader_location = 2 },
                { format = Graphics.Float32; offset = 16; shader_location = 3 },
                { format = Graphics.Unorm8x4; offset = 20; shader_location = 4 },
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
        depth_stencil = Some {
          format = Graphics.Depth24Plus
          depth_write_enabled = true
          depth_compare = Graphics.CompareLess
        }
      }
      let src_tex = Graphics.create_texture d (
        Graphics.texture_2d 2 2 Graphics.Rgba8Unorm [
          Graphics.TextureBinding,
          Graphics.TextureCopyDst,
        ]
      )
      let tex_row = [200, 160, 120, 255, 200, 160, 120, 255]
      let tex_pad = List.repeat 248 0
      Graphics.write_texture
        d
        src_tex
        { region = Graphics.full_region 2 2; layout = { offset = 0; bytes_per_row = 256 } }
        (mk_bytes (tex_row ++ tex_pad ++ tex_row ++ tex_pad))
      let src_view = Graphics.create_texture_view d src_tex Graphics.default_texture_view
      let samp = Graphics.create_sampler d Graphics.default_sampler
      let ubo = Graphics.create_buffer d {
        size = 16
        usage = [Graphics.BufferUniform, Graphics.BufferCopyDst]
      }
      Graphics.write_buffer d ubo 0 (mk_bytes (f_p05 ++ f_p05 ++ f_p1 ++ f_p1))
      let bg = Graphics.create_bind_group d {
        label = "quad_bg"
        layout = bgl
        entries = [
          { binding = 0; resource = Graphics.BufferResource { buffer = ubo; offset = 0; size = 16 } },
          { binding = 1; resource = Graphics.TextureViewResource src_view },
          { binding = 2; resource = Graphics.SamplerResource samp },
        ]
      }
      let qvb = Graphics.create_buffer d {
        size = 64
        usage = [Graphics.BufferVertex, Graphics.BufferCopyDst]
      }
      let qv0 = f_0 ++ f_0 ++ f_0 ++ f_0
      let qv1 = f_p1 ++ f_0 ++ f_p1 ++ f_0
      let qv2 = f_p1 ++ f_p1 ++ f_p1 ++ f_p1
      let qv3 = f_0 ++ f_p1 ++ f_0 ++ f_p1
      Graphics.write_buffer d qvb 0 (mk_bytes (qv0 ++ qv1 ++ qv2 ++ qv3))
      let qib = Graphics.create_buffer d {
        size = 12
        usage = [Graphics.BufferIndex, Graphics.BufferCopyDst]
      }
      Graphics.write_buffer d qib 0 (mk_bytes [0, 0, 1, 0, 2, 0, 0, 0, 2, 0, 3, 0])
      let inst_buf = Graphics.create_buffer d {
        size = 48
        usage = [Graphics.BufferVertex, Graphics.BufferCopyDst]
      }
      let inst0 = f_n1 ++ f_n1 ++ f_p12 ++ f_p2 ++ f_p02 ++ [255, 128, 128, 255]
      let inst1 = f_n1 ++ f_n1 ++ f_p2 ++ f_p2 ++ f_p08 ++ [64, 255, 255, 255]
      Graphics.write_buffer d inst_buf 0 (mk_bytes (inst0 ++ inst1))
      let t3 = Graphics.create_texture d (
        Graphics.texture_2d 32 32 Graphics.Rgba8Unorm [
          Graphics.RenderAttachment,
          Graphics.TextureCopySrc,
        ]
      )
      let v3 = Graphics.create_texture_view d t3 Graphics.default_texture_view
      let depth_tex = Graphics.create_texture d (
        Graphics.texture_2d 32 32 Graphics.Depth24Plus [Graphics.RenderAttachment]
      )
      let depth_view = Graphics.create_texture_view d depth_tex Graphics.default_texture_view
      let enc3 = Graphics.create_command_encoder d
      Graphics.with_render_pass enc3 {
        color_attachments = [
          Graphics.color_attachment
            v3
            (Graphics.Clear { r = 0.0392; g = 0.0784; b = 0.1176; a = 1.0 })
            Graphics.Store,
        ]
        depth_stencil =
          Some (Graphics.depth_attachment depth_view (Graphics.Clear 1.0) Graphics.Store)
      } (fun p ->
        Graphics.set_viewport p {
          x = 0.0
          y = 0.0
          width = 32.0
          height = 32.0
          min_depth = 0.0
          max_depth = 1.0
        }
        Graphics.set_scissor_rect p { x = 4; y = 4; width = 24; height = 24 }
        Graphics.set_pipeline p quad_pipe
        Graphics.set_bind_group p 0 bg
        Graphics.set_vertex_buffer p 0 qvb Graphics.entire_buffer
        Graphics.set_vertex_buffer p 1 inst_buf Graphics.entire_buffer
        Graphics.set_index_buffer p qib Graphics.IndexUint16 Graphics.entire_buffer
        Graphics.draw_indexed p (Graphics.draw_indices_instanced 6 2)
      )
      let _sub3 = Graphics.submit q [Graphics.finish enc3]
      let px3 = Bytes.to_list (Graphics.read_texture d t3 (Graphics.full_region 32 32))
      check_pixel "scissor top-left" px3 { width = 32; x = 1; y = 1; r = 10; g = 20; b = 30; tol = 2 }
      check_pixel "scissor bottom-right" px3 { width = 32; x = 30; y = 30; r = 10; g = 20; b = 30; tol = 2 }
      check_pixel "depth near occludes far" px3 { width = 32; x = 10; y = 16; r = 100; g = 40; b = 60; tol = 2 }
      check_pixel "far instance visible" px3 { width = 32; x = 24; y = 16; r = 25; g = 80; b = 120; tol = 2 }

      // 4. Scratch buffer reuse across 3 frames WITHOUT per-frame waits:
      //    (a) write_buffer reuse, (b) inner-scope scratch buffer dropped right after submit.
      let ctx = { d; q; view = v2; pipe = tri_pipe }
      Graphics.write_buffer d tri_vb 0 (tri_bytes f_p08 f_0 f_0)
      draw_tri ctx tri_vb
      Graphics.write_buffer d tri_vb 0 (tri_bytes f_0 f_p08 f_0)
      draw_tri ctx tri_vb
      Graphics.write_buffer d tri_vb 0 (tri_bytes f_0 f_0 f_p08)
      draw_tri ctx tri_vb
      let px4a = Bytes.to_list (Graphics.read_texture d t2 (Graphics.full_region 32 32))
      check_pixel "write_buffer reuse" px4a { width = 32; x = 16; y = 16; r = 0; g = 0; b = 204; tol = 2 }

      let run_scoped_scratch = fun cr cg cb -> scope {
        let scratch = Graphics.create_buffer d {
          size = 60
          usage = [Graphics.BufferVertex, Graphics.BufferCopyDst]
        }
        Graphics.write_buffer d scratch 0 (tri_bytes cr cg cb)
        draw_tri ctx scratch
      }
      run_scoped_scratch f_p08 f_0 f_0
      run_scoped_scratch f_0 f_p08 f_0
      run_scoped_scratch f_p04 f_p08 f_p02
      Graphics.on_submitted_work_done q
      let px4b = Bytes.to_list (Graphics.read_texture d t2 (Graphics.full_region 32 32))
      check_pixel "inner-scope scratch" px4b { width = 32; x = 16; y = 16; r = 102; g = 204; b = 51; tol = 2 }

      // 5. Rejected batch submits ZERO partial work: target t1 keeps [64, 128, 191, 255].
      let enc_ok = Graphics.create_command_encoder d
      Graphics.with_render_pass enc_ok {
        color_attachments = [
          Graphics.color_attachment
            v1
            (Graphics.Clear { r = 1.0; g = 0.0; b = 0.0; a = 1.0 })
            Graphics.Store,
        ]
        depth_stencil = None
      } (fun _ -> ())
      let cb_ok = Graphics.finish enc_ok
      let enc_bad = Graphics.create_command_encoder d
      Graphics.with_render_pass enc_bad {
        color_attachments = [Graphics.color_attachment v1 Graphics.Load Graphics.Store]
        depth_stencil = None
      } (fun p ->
        Graphics.set_scissor_rect p { x = 0; y = 0; width = 999; height = 999 }
      )
      let cb_bad = Graphics.finish enc_bad
      let rejected =
        try
          let _ = Graphics.submit q [cb_ok, cb_bad]
          false
        with
        | GraphicsError failure -> failure.reason == Graphics.Invalid
      if not rejected then
        App.fail "expected invalid second CB in batch to fail with Invalid"
      let px5 = Bytes.to_list (Graphics.read_texture d t1 (Graphics.full_region 16 16))
      check_pixel "rejected batch preserved pixels" px5 { width = 16; x = 8; y = 8; r = 64; g = 128; b = 191; tol = 1 }
      ()
    }
  with
  | GraphicsError failure ->
    match failure.reason with
    | Graphics.Unavailable -> App.fail ("NO_ADAPTER:" ++ failure.message)
    | _ -> App.fail failure.message
"#;

#[test]
fn offscreen_wgpu_render_passes_and_batched_submission_on_both_tiers() {
    install();
    let require_gpu = env::var_os("FLICK_TEST_GPU").is_some();
    let (program, root) = lower(LIVE_RENDER_PROGRAM);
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
