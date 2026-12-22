//! Lowering and scope checks for `Vm.Graphics` render pass commands,
//! batched submissions, `FrameTarget`, and the triangle example.
#![cfg(feature = "native-project")]

use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Severity, codes};
use flick_core::ir::memory::Name;
use flick_core::project::{self, Host};
use flick_core::repl;
use flick_core::source::SourceMap;

use super::vm_graphics::{App, frame_error};

const COMMANDS_LOWER_SOURCE: &str = r#"module App.Main exposing (main)
import Vm.Graphics as Graphics exposing (GraphicsError(..))

main : Unit ->{IO, Async; GraphicsError} Unit
let main () = scope {
  let d = Graphics.open_device Graphics.defaults
  let q = Graphics.queue d
  let shader = Graphics.create_shader_module d {
    label = "cmd_shader"
    source = "@vertex fn vs() -> @builtin(position) vec4<f32> { return vec4<f32>(0.0); }\n@fragment fn fs() -> @location(0) vec4<f32> { return vec4<f32>(1.0); }"
  }
  let vbuf = Graphics.create_buffer d { size = 64; usage = [Graphics.BufferVertex] }
  let ibuf = Graphics.create_buffer d { size = 16; usage = [Graphics.BufferIndex] }
  let ubo = Graphics.create_buffer d { size = 64; usage = [Graphics.BufferUniform] }
  let target = Graphics.create_texture d (
    Graphics.texture_2d 16 16 Graphics.Rgba8Unorm [Graphics.RenderAttachment, Graphics.TextureCopySrc]
  )
  let target_view = Graphics.create_texture_view d target Graphics.default_texture_view
  let depth_tex = Graphics.create_texture d (
    Graphics.texture_2d 16 16 Graphics.Depth24Plus [Graphics.RenderAttachment]
  )
  let depth_view = Graphics.create_texture_view d depth_tex Graphics.default_texture_view
  let bgl = Graphics.create_bind_group_layout d {
    label = "bgl"
    entries = [
      { binding = 0; visibility = Graphics.StageVertex; binding_type = Graphics.UniformBuffer },
    ]
  }
  let pl = Graphics.create_pipeline_layout d { label = "pl"; bind_group_layouts = [bgl] }
  let bg = Graphics.create_bind_group d {
    label = "bg"
    layout = bgl
    entries = [
      { binding = 0; resource = Graphics.BufferResource { buffer = ubo; offset = 0; size = 64 } },
    ]
  }
  let pipe = Graphics.create_render_pipeline d {
    label = "pipe"
    layout = Some pl
    vertex = { shader = shader; entry_point = "vs"; buffers = [] }
    fragment = Some {
      shader = shader
      entry_point = "fs"
      targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendNone }]
    }
    primitive = Graphics.default_primitive
    depth_stencil = Some {
      format = Graphics.Depth24Plus
      depth_write_enabled = true
      depth_compare = Graphics.CompareLess
    }
  }
  let desc = {
    color_attachments = [
      Graphics.color_attachment
        target_view
        (Graphics.Clear { r = 0.0; g = 0.0; b = 0.0; a = 1.0 })
        Graphics.Store,
    ]
    depth_stencil = Some (Graphics.depth_attachment depth_view (Graphics.Clear 1.0) Graphics.Store)
  }
  let enc1 = Graphics.create_command_encoder d
  let pass1 = Graphics.begin_render_pass enc1 desc
  Graphics.set_viewport pass1 {
    x = 0.0
    y = 0.0
    width = 16.0
    height = 16.0
    min_depth = 0.0
    max_depth = 1.0
  }
  Graphics.set_scissor_rect pass1 { x = 0; y = 0; width = 16; height = 16 }
  Graphics.set_pipeline pass1 pipe
  Graphics.set_bind_group pass1 0 bg
  Graphics.set_vertex_buffer pass1 0 vbuf Graphics.entire_buffer
  Graphics.set_index_buffer pass1 ibuf Graphics.IndexUint16 Graphics.entire_buffer
  Graphics.draw pass1 (Graphics.draw_vertices 3)
  Graphics.draw pass1 (Graphics.draw_instanced 3 2)
  Graphics.draw_indexed pass1 (Graphics.draw_indices 6)
  Graphics.draw_indexed pass1 (Graphics.draw_indices_instanced 6 2)
  Graphics.end_render_pass pass1
  let cmd1 = Graphics.finish enc1
  let enc1b = Graphics.create_command_encoder d
  let cmd1b = Graphics.finish enc1b
  let _batch_sub = Graphics.submit q [cmd1, cmd1b]

  let sub = scope {
    let scratch = Graphics.create_buffer d { size = 64; usage = [Graphics.BufferVertex] }
    let enc2 = Graphics.create_command_encoder d
    Graphics.with_render_pass enc2 {
      color_attachments = [
        Graphics.color_attachment
          target_view
          (Graphics.Clear { r = 0.0; g = 0.0; b = 0.0; a = 1.0 })
          Graphics.Store,
      ]
      depth_stencil = Some (Graphics.depth_attachment depth_view (Graphics.Clear 1.0) Graphics.Store)
    } (fun p ->
      Graphics.set_pipeline p pipe
      Graphics.set_vertex_buffer p 0 scratch Graphics.entire_buffer
      Graphics.draw p (Graphics.draw_vertices 3)
    )
    let cmd2 = Graphics.finish enc2
    Graphics.submit q [cmd2]
  }
  let _done = Graphics.submission_done sub
  Graphics.await_submission sub
  let _latest = Graphics.latest_submission q
  Graphics.on_submitted_work_done q
  ()
}
"#;

#[test]
fn render_pass_commands_and_batched_submission_lower_without_a_foreign_bridge() {
    let (diagnostics, compilation) = project::compile(
        &App(COMMANDS_LOWER_SOURCE),
        &mut SourceMap::default(),
        None,
        &[PathBuf::from("App/Main.fl")],
    );
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{diagnostics:?}"
    );
    repl::lower_compilation(&compilation, &[Name::new("App.Main", "main")], false)
        .expect("all command encoding, render pass, and submission bindings lower");
}

#[test]
fn a_command_encoder_cannot_escape_its_owning_scope() {
    let error = frame_error(
        r"module App.Main exposing (escape)
import Ref
import Vm.Graphics as Graphics exposing (GraphicsError)

escape : Unit ->{IO, Async; GraphicsError} Unit
let escape () =
  let cell = Ref.make None
  scope {
    let d = Graphics.open_device Graphics.defaults
    let enc = Graphics.create_command_encoder d
    Ref.set cell (Some enc)
  }
",
    );
    assert_eq!(error.code, codes::G002, "{error:?}");
}

#[test]
fn a_command_buffer_referencing_an_inner_buffer_cannot_escape_the_inner_scope() {
    let error = frame_error(
        r"module App.Main exposing (escape)
import Ref
import Vm.Graphics as Graphics exposing (GraphicsError)

escape : Graphics.Device^{outer} ->{IO, Scope outer; GraphicsError} Unit
let escape d =
  let tex = Graphics.create_texture d (
    Graphics.texture_2d 4 4 Graphics.Rgba8Unorm [Graphics.RenderAttachment]
  )
  let view = Graphics.create_texture_view d tex Graphics.default_texture_view
  let cell = Ref.make None
  scope {
    let scratch = Graphics.create_buffer d { size = 16; usage = [Graphics.BufferVertex] }
    let enc = Graphics.create_command_encoder d
    Graphics.with_render_pass enc {
      color_attachments = [
        Graphics.color_attachment view (Graphics.Clear { r = 0.0; g = 0.0; b = 0.0; a = 1.0 }) Graphics.Store,
      ]
      depth_stencil = None
    } (Graphics.set_vertex_buffer _ 0 scratch Graphics.entire_buffer)
    let cmd = Graphics.finish enc
    Ref.set cell (Some cmd)
  }
",
    );
    assert_eq!(error.code, codes::G002, "{error:?}");
}

struct TriangleApp;

impl Host for TriangleApp {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == Path::new("App/Scene.fl") {
            Ok(
                include_str!("../../../examples/vm-triangle/src/App/Scene.fl")
                    .as_bytes()
                    .to_vec(),
            )
        } else if path == Path::new("App/Main.fl") {
            Ok(
                include_str!("../../../examples/vm-triangle/src/App/Main.fl")
                    .as_bytes()
                    .to_vec(),
            )
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(&["std", "vm-host"])
    }
}

#[test]
fn the_triangle_example_lowers_without_a_foreign_bridge() {
    let (diagnostics, compilation) = project::compile(
        &TriangleApp,
        &mut SourceMap::default(),
        None,
        &[PathBuf::from("App/Scene.fl"), PathBuf::from("App/Main.fl")],
    );
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{diagnostics:?}"
    );
    repl::lower_compilation(&compilation, &[Name::new("App.Main", "main")], false)
        .expect("all triangle shader, render pass, window and input bindings lower");
}

#[test]
fn a_frame_target_command_buffer_cannot_escape_with_frame() {
    let error = frame_error(
        r"module App.Main exposing (escape)
import Ref
import Vm.Graphics as Graphics exposing (GraphicsError)
import Vm.Window as Window

escape : Graphics.Device^{s} -> Window.Window^{s} ->{IO, Async; GraphicsError} Unit
let escape d window =
  let cell = Ref.make None
  Window.with_frame window (fun frame ->
    let enc = Graphics.create_command_encoder d
    Graphics.with_render_pass enc {
      color_attachments = [
        Graphics.frame_attachment
          frame
          (Graphics.Clear { r = 0.0; g = 0.0; b = 0.0; a = 1.0 })
          Graphics.Store,
      ]
      depth_stencil = None
    } (fun _ -> ())
    let cmd = Graphics.finish enc
    Ref.set cell (Some cmd)
    Window.Discard
  )
",
    );
    assert!(
        error.code == codes::T007 || error.code == codes::G002,
        "{error:?}"
    );
}
