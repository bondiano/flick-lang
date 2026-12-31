//! Recording-host tests of `examples/vm-triangle` and `FrameTarget` passes on
//! both Reference and Engine tiers without requiring a display or GPU driver.

use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::iface::Interface;
use flick_core::ir::memory::{HostServiceIntrinsic as H, Name, Program};
use flick_core::source::SourceMap;
use flick_core::{project, repl};

use super::{TIERS, lower, main_name};

pub(crate) const TRIANGLE_SCENE: &str =
    include_str!("../../../../examples/vm-triangle/src/App/Scene.fl");
pub(crate) const TRIANGLE_MAIN: &str =
    include_str!("../../../../examples/vm-triangle/src/App/Main.fl");

struct TriangleFiles<'a> {
    scene: &'a str,
    main: &'a str,
}

impl project::Host for TriangleFiles<'_> {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == Path::new("App/Scene.fl") {
            Ok(self.scene.as_bytes().to_vec())
        } else if path == Path::new("App/Main.fl") {
            Ok(self.main.as_bytes().to_vec())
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

pub(crate) fn lower_triangle_full(scene: &str, main: &str) -> (Program, Name, Vec<Interface>) {
    let (diagnostics, compilation) = project::compile(
        &TriangleFiles { scene, main },
        &mut SourceMap::default(),
        None,
        &[PathBuf::from("App/Scene.fl"), PathBuf::from("App/Main.fl")],
    );
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{diagnostics:?}"
    );
    let interfaces: Vec<Interface> = compilation
        .modules
        .iter()
        .map(|m| m.interface.as_ref().clone())
        .collect();
    let lowered = repl::lower_compilation(&compilation, &[main_name()], false).expect("lower");
    (
        lowered.program,
        lowered.root.expect("Host.live"),
        interfaces,
    )
}

pub(crate) fn lower_triangle_with(scene: &str, main: &str) -> (Program, Name) {
    let (program, root, _) = lower_triangle_full(scene, main);
    (program, root)
}

#[test]
fn triangle_example_draws_via_frame_target_across_present_resize_and_close_on_both_tiers() {
    let (program, root) = lower_triangle_with(TRIANGLE_SCENE, TRIANGLE_MAIN);
    for tier in TIERS {
        let trace = tier.run(&program, &root, None);
        assert_eq!(
            trace
                .ops
                .iter()
                .filter(|&&op| op == H::WindowSurfaceFormat)
                .count(),
            1,
            "{tier:?}: surface_format queried once"
        );
        assert_eq!(
            trace
                .ops
                .iter()
                .filter(|&&op| op == H::GraphicsRenderPipelineCreate)
                .count(),
            1,
            "{tier:?}: pipeline built once and reused across frames"
        );
        assert_eq!(
            trace.finishes, ["Vm.Window.Decision.Present"; 4],
            "{tier:?}: initial, first space toggle, resize, second space toggle"
        );
        assert_eq!(trace.sim.cmds.frame_passes, 4, "{tier:?}");
        assert_eq!(trace.sim.cmds.submissions.len(), 4, "{tier:?}");
        for sub in &trace.sim.cmds.submissions {
            assert_eq!(sub.passes.len(), 1);
            assert!(sub.passes[0].targets_frame);
            assert_eq!(sub.passes[0].commands.len(), 3);
            assert!(sub.passes[0].commands[0].starts_with("set_pipeline("));
            assert!(sub.passes[0].commands[1].starts_with("set_vertex_buffer(0,"));
            assert_eq!(sub.passes[0].commands[2], "draw(3,1,0,0)");
        }
        assert_eq!(
            trace.sim.live_handles(),
            0,
            "{tier:?}: zero open GPU handles after close"
        );
        assert!(trace.sim.cmds.window_device.is_none());
        assert!(trace.sim.cmds.active_frame.is_none());
        assert!(
            trace.ops.ends_with(&[H::WindowClose, H::GraphicsClose]),
            "{tier:?}: LIFO scope cleanup"
        );
    }
}

#[test]
fn triangle_frame_target_discard_and_submit_fault_release_all_handles() {
    let discard_main = TRIANGLE_MAIN.replace("Window.Present", "Window.Discard");
    let (discard_prog, discard_root) = lower_triangle_with(TRIANGLE_SCENE, &discard_main);
    for tier in TIERS {
        let trace = tier.run(&discard_prog, &discard_root, None);
        assert_eq!(trace.finishes, ["Vm.Window.Decision.Discard"; 4]);
        assert_eq!(trace.sim.cmds.frame_passes, 4);
        assert_eq!(trace.sim.live_handles(), 0);
        assert!(trace.sim.cmds.active_frame.is_none());
    }

    let (program, root) = lower_triangle_with(TRIANGLE_SCENE, TRIANGLE_MAIN);
    for tier in TIERS {
        let trace = tier.run(&program, &root, Some(H::GraphicsQueueSubmit));
        assert!(trace.finishes.is_empty());
        assert_eq!(trace.sim.cmds.frame_passes, 0);
        assert_eq!(trace.sim.live_handles(), 0);
        assert!(trace.sim.cmds.window_device.is_none());
        assert!(trace.sim.cmds.active_frame.is_none());
        assert!(trace.ops.contains(&H::WindowAbandon));
        assert!(trace.ops.ends_with(&[H::WindowClose, H::GraphicsClose]));
    }
}

#[test]
fn frame_target_validation_rejects_duplicate_and_oob_scissor_without_recording_pass() {
    let (program, root) = lower(
        r#"module App.Main exposing (main)
import App
import Vm.Graphics as Graphics exposing (GraphicsError(..))
import Vm.Window as Window

main : Unit ->{IO, Async; AppError} Unit
let main () =
  try
    scope {
      let d = Graphics.open_device Graphics.defaults
      let q = Graphics.queue d
      let w = Window.open_window d Window.defaults
      Window.with_frame w (fun frame ->
        let clear = Graphics.Clear { r = 0.0; g = 0.0; b = 0.0; a = 1.0 }

        // Duplicate FrameTarget in the same pass must reject as Invalid.
        let e1 = Graphics.create_command_encoder d
        Graphics.with_render_pass e1 {
          color_attachments = [
            Graphics.frame_attachment frame clear Graphics.Store,
            Graphics.frame_attachment frame clear Graphics.Store,
          ]
          depth_stencil = None
        } (fun _ -> ())
        let dup_rejected =
          try
            let _ = Graphics.submit q [Graphics.finish e1]
            false
          with
          | GraphicsError failure -> failure.reason == Graphics.Invalid
        if not dup_rejected then App.fail "expected duplicate FrameTarget rejection"

        // Scissor exceeding simulated (800, 500) frame size must reject as Invalid.
        let e2 = Graphics.create_command_encoder d
        Graphics.with_render_pass e2 {
          color_attachments = [Graphics.frame_attachment frame clear Graphics.Store]
          depth_stencil = None
        } (fun p ->
          Graphics.set_scissor_rect p { x = 0; y = 0; width = 801; height = 500 }
        )
        let oob_rejected =
          try
            let _ = Graphics.submit q [Graphics.finish e2]
            false
          with
          | GraphicsError failure -> failure.reason == Graphics.Invalid
        if not oob_rejected then App.fail "expected oob scissor rejection"

        // Valid FrameTarget pass succeeds and records exactly 1 frame pass.
        let e3 = Graphics.create_command_encoder d
        Graphics.with_render_pass e3 {
          color_attachments = [Graphics.frame_attachment frame clear Graphics.Store]
          depth_stencil = None
        } (fun p ->
          Graphics.set_scissor_rect p { x = 0; y = 0; width = 800; height = 500 }
        )
        let _ = Graphics.submit q [Graphics.finish e3]
        Window.Present
      )
    }
  with
  | GraphicsError failure -> App.fail failure.message
"#,
    );
    for tier in TIERS {
        let trace = tier.run(&program, &root, None);
        assert_eq!(trace.sim.cmds.frame_passes, 1, "{tier:?}");
        assert_eq!(trace.sim.live_handles(), 0, "{tier:?}");
    }
}
