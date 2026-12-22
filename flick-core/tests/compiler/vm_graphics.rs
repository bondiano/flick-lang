//! The native graphics API uses ordinary scope and forall checking.
#![cfg(feature = "native-project")]

use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::memory::Name;
use flick_core::project::{self, Host};
use flick_core::repl;
use flick_core::source::SourceMap;

pub(super) struct App(pub(super) &'static str);

impl Host for App {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == Path::new("App/Main.fl") {
            Ok(self.0.as_bytes().to_vec())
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
fn the_window_example_lowers_without_a_foreign_bridge() {
    let source = include_str!("../../../examples/vm-window/src/App/Main.fl");
    let (diagnostics, compilation) = project::compile(
        &App(source),
        &mut SourceMap::default(),
        None,
        &[PathBuf::from("App/Main.fl")],
    );
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{diagnostics:?}"
    );
    repl::lower_compilation(&compilation, &[Name::new("App.Main", "main")], false)
        .expect("all drawing, window and input bindings lower for the native VM");
}

pub(super) fn frame_error(source: &'static str) -> Diagnostic {
    let (diagnostics, _) = project::compile(
        &App(source),
        &mut SourceMap::default(),
        None,
        &[PathBuf::from("App/Main.fl")],
    );
    let mut errors = diagnostics
        .into_iter()
        .filter(|d| d.severity == Severity::Error);
    let error = errors.next().expect("frame escapes its callback");
    assert!(errors.next().is_none(), "{error:?}");
    error
}

#[test]
fn a_frame_cannot_be_returned_in_place_of_a_decision() {
    let error = frame_error(
        r"module App.Main exposing (escape)
import Vm.Graphics as Graphics exposing (GraphicsError)
import Vm.Window as Window

escape : Window.Window^{s} -> Graphics.Color ->{Async, IO; GraphicsError} Unit
let escape window color =
  Window.with_frame window (fun frame ->
    Graphics.clear frame color
    frame
  )
",
    );
    assert_eq!(error.code, codes::T003);
    assert!(
        error.message.contains("Decision") && error.message.contains("Frame"),
        "{error:?}"
    );
}

#[test]
fn a_frame_cannot_be_stored_beyond_its_callback() {
    let error = frame_error(
        r"module App.Main exposing (escape)
import Ref
import Vm.Graphics exposing (GraphicsError)
import Vm.Window as Window

escape : Window.Window^{s} ->{Async, IO; GraphicsError} Unit
let escape window =
  let cell = Ref.make None
  Window.with_frame window (fun frame ->
    Ref.set cell (Some frame)
    Window.Discard
  )
",
    );
    assert_eq!(error.code, codes::T007);
    assert!(error.message.contains("would escape"), "{error:?}");
}

#[test]
fn gpu_resources_and_transfers_lower_without_a_foreign_bridge() {
    let source = r"module App.Main exposing (main)
import Bytes
import Vm.Graphics as Graphics exposing (GraphicsError(..))

main : Unit ->{IO, Async; GraphicsError} Unit
let main () = scope {
  let d = Graphics.open_device Graphics.defaults
  let b = Graphics.create_buffer d { size = 16; usage = [Graphics.BufferCopyDst, Graphics.BufferCopySrc] }
  let b2 = Graphics.create_buffer d { size = 16; usage = [Graphics.BufferCopyDst] }
  Graphics.write_buffer d b 0 Bytes.empty
  Graphics.copy_buffer d b b2 { src_offset = 0; dst_offset = 0; size = 0 }
  let _ = Graphics.read_buffer d b 0 4
  let t = Graphics.create_texture d (Graphics.texture_2d 2 2 Graphics.Rgba8Unorm [Graphics.TextureCopyDst, Graphics.TextureCopySrc])
  let _v = Graphics.create_texture_view d t Graphics.default_texture_view
  let _s = Graphics.create_sampler d Graphics.default_sampler
  Graphics.write_texture d t { region = Graphics.full_region 0 0; layout = { offset = 0; bytes_per_row = 0 } } Bytes.empty
  Graphics.copy_buffer_to_texture d b t { region = Graphics.full_region 0 0; layout = { offset = 0; bytes_per_row = 0 } }
  Graphics.copy_texture_to_buffer d t b2 { region = Graphics.full_region 0 0; layout = { offset = 0; bytes_per_row = 0 } }
  let _ = Graphics.read_texture d t (Graphics.full_region 2 2)
  ()
}
";
    let (diagnostics, compilation) = project::compile(
        &App(source),
        &mut SourceMap::default(),
        None,
        &[PathBuf::from("App/Main.fl")],
    );
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{diagnostics:?}"
    );
    repl::lower_compilation(&compilation, &[Name::new("App.Main", "main")], false)
        .expect("all GPU resource and transfer bindings lower for the native VM");
}

#[test]
fn a_gpu_buffer_cannot_escape_its_owning_scope() {
    let error = frame_error(
        r"module App.Main exposing (escape)
import Ref
import Vm.Graphics as Graphics exposing (GraphicsError)

escape : Graphics.Device^{s} ->{IO; GraphicsError} Unit
let escape device =
  let cell = Ref.make None
  scope {
    let buf = Graphics.create_buffer device { size = 16; usage = [Graphics.BufferCopyDst] }
    Ref.set cell (Some buf)
  }
",
    );
    assert_eq!(error.code, codes::G002, "{error:?}");
    assert!(
        error.message.contains("scope") || error.message.contains("region"),
        "{error:?}"
    );
}

const PIPELINE_LOWER_SOURCE: &str = r#"module App.Main exposing (main)
import Vm.Graphics as Graphics exposing (GraphicsError(..))
import Vm.Window as Window

main : Unit ->{IO, Async; GraphicsError} Unit
let main () = scope {
  let d = Graphics.open_device Graphics.defaults
  let w = Window.open_window d Window.defaults
  let fmt = Window.surface_format w
  let shader = Graphics.create_shader_module d {
    label = "quad"
    source = "@vertex fn vs() -> @builtin(position) vec4<f32> { return vec4<f32>(0.0); }"
  }
  let ubo = Graphics.create_buffer d {
    size = 64
    usage = [Graphics.BufferUniform, Graphics.BufferCopyDst]
  }
  let tex = Graphics.create_texture d (
    Graphics.texture_2d 2 2 Graphics.Rgba8Unorm [
      Graphics.TextureBinding,
      Graphics.TextureCopyDst,
    ]
  )
  let view = Graphics.create_texture_view d tex Graphics.default_texture_view
  let sampler = Graphics.create_sampler d Graphics.default_sampler
  let bgl = Graphics.create_bind_group_layout d {
    label = "quad_bgl"
    entries = [
      { binding = 0; visibility = Graphics.StageVertex; binding_type = Graphics.UniformBuffer },
      { binding = 1; visibility = Graphics.StageFragment; binding_type = Graphics.Texture2D },
      { binding = 2; visibility = Graphics.StageFragment; binding_type = Graphics.SamplerBinding },
    ]
  }
  let pl = Graphics.create_pipeline_layout d {
    label = "quad_pl"
    bind_group_layouts = [bgl]
  }
  let _bg = Graphics.create_bind_group d {
    label = "quad_bg"
    layout = bgl
    entries = [
      { binding = 0; resource = Graphics.BufferResource { buffer = ubo; offset = 0; size = 64 } },
      { binding = 1; resource = Graphics.TextureViewResource view },
      { binding = 2; resource = Graphics.SamplerResource sampler },
    ]
  }
  let _tri = Graphics.create_render_pipeline d {
    label = "tri"
    layout = None
    vertex = {
      shader = shader
      entry_point = "vs"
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
      shader = shader
      entry_point = "fs"
      targets = [{ format = fmt; blend = Graphics.BlendNone }]
    }
    primitive = Graphics.default_primitive
    depth_stencil = None
  }
  let _quad = Graphics.create_render_pipeline d {
    label = "instanced_quad"
    layout = Some pl
    vertex = {
      shader = shader
      entry_point = "vs"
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
      shader = shader
      entry_point = "fs"
      targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendAlpha }]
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
  ()
}
"#;

#[test]
fn shaders_bind_groups_and_render_pipelines_lower_without_a_foreign_bridge() {
    let (diagnostics, compilation) = project::compile(
        &App(PIPELINE_LOWER_SOURCE),
        &mut SourceMap::default(),
        None,
        &[PathBuf::from("App/Main.fl")],
    );
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{diagnostics:?}"
    );
    repl::lower_compilation(&compilation, &[Name::new("App.Main", "main")], false)
        .expect("all shader, bind group, pipeline and window format bindings lower");
}

#[test]
fn a_shader_module_cannot_escape_its_owning_scope() {
    let error = frame_error(
        r#"module App.Main exposing (escape)
import Ref
import Vm.Graphics as Graphics exposing (GraphicsError)

escape : Graphics.Device^{s} ->{IO; GraphicsError} Unit
let escape device =
  let cell = Ref.make None
  scope {
    let shader = Graphics.create_shader_module device { label = "s"; source = "fn a() {}" }
    Ref.set cell (Some shader)
  }
"#,
    );
    assert_eq!(error.code, codes::G002, "{error:?}");
    assert!(
        error.message.contains("scope") || error.message.contains("region"),
        "{error:?}"
    );
}

#[test]
fn a_render_pipeline_cannot_escape_its_owning_scope() {
    let error = frame_error(
        r#"module App.Main exposing (escape)
import Ref
import Vm.Graphics as Graphics exposing (GraphicsError)

escape : Graphics.Device^{s} ->{IO; GraphicsError} Unit
let escape device =
  let cell = Ref.make None
  scope {
    let shader = Graphics.create_shader_module device { label = "s"; source = "fn a() {}" }
    let pipe = Graphics.create_render_pipeline device {
      label = "p"
      layout = None
      vertex = { shader = shader; entry_point = "vs"; buffers = [] }
      fragment = Some {
        shader = shader
        entry_point = "fs"
        targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendNone }]
      }
      primitive = Graphics.default_primitive
      depth_stencil = None
    }
    Ref.set cell (Some pipe)
  }
"#,
    );
    assert_eq!(error.code, codes::G002, "{error:?}");
    assert!(
        error.message.contains("scope") || error.message.contains("region"),
        "{error:?}"
    );
}

#[test]
fn a_bind_group_cannot_reference_a_buffer_from_a_shorter_inner_scope() {
    let error = frame_error(
        r#"module App.Main exposing (escape)
import Vm.Graphics as Graphics exposing (GraphicsError)

escape : Graphics.Device^{outer} ->{IO, Scope outer; GraphicsError} Unit
let escape device =
  let bgl = Graphics.create_bind_group_layout device {
    label = "l"
    entries = [
      { binding = 0; visibility = Graphics.StageVertex; binding_type = Graphics.UniformBuffer },
    ]
  }
  scope {
    let inner_buf = Graphics.create_buffer device {
      size = 64
      usage = [Graphics.BufferUniform]
    }
    let _bad : Graphics.BindGroup^{outer} = Graphics.create_bind_group device {
      label = "bg"
      layout = bgl
      entries = [
        {
          binding = 0
          resource = Graphics.BufferResource { buffer = inner_buf; offset = 0; size = 64 }
        },
      ]
    }
    ()
  }
"#,
    );
    assert!(
        error.code == codes::G002 || error.code == codes::T007 || error.code == codes::G001,
        "{error:?}"
    );
}
