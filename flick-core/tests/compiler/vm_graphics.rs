//! The native graphics API uses ordinary scope and forall checking.
#![cfg(feature = "native-project")]

use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::memory::Name;
use flick_core::project::{self, Host};
use flick_core::repl;
use flick_core::source::SourceMap;

struct App(&'static str);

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

fn frame_error(source: &'static str) -> Diagnostic {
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
