//! Recorder-based GPU buffer, texture, texture-view, sampler, transfer,
//! budget, cancellation, and capability tests on both Reference and Engine tiers.

use flick_core::ir::memory::HostServiceIntrinsic as H;
use flick_vm_core::sandbox::{Capability, CapabilitySet, SandboxConfig};
use flick_vm_core::{Error, Heap, ProgramOutcome, Value};
use flick_vm_engine as engine;
use flick_vm_reference as reference;
use flick_vm_stdlib::{HostContext, HostMode, eval_host_service};

use super::sim::SimGpu;
use super::{TIERS, TRACE, Tier, Trace, install, lower, main_name};

const ROUNDTRIP_PROGRAM: &str = r#"module App.Main exposing (main)
import App
import Bytes
import List
import Result
import Vm.Graphics as Graphics exposing (GraphicsError(..))

mk_bytes : List Int ->{} Bytes.Bytes
let mk_bytes xs = Result.with_default Bytes.empty (Bytes.from_list xs)

assert_eq_bytes : String -> List Int -> Bytes.Bytes ->{; AppError} Unit
let assert_eq_bytes label expected actual =
  if Bytes.to_list actual == expected then
    ()
  else
    App.fail (label ++ ": byte mismatch")

main : Unit ->{IO, Async; AppError} Unit
let main () =
  try
    scope {
      let device = Graphics.open_device Graphics.defaults
      let dev_info = Graphics.info device
      if dev_info.max_buffer_size <= 0 || dev_info.max_uniform_buffer_binding_size <= 0 then
        App.fail "expected positive device limits"
      else
        ()

      let src = Graphics.create_buffer device {
        size = 16
        usage = [Graphics.BufferCopyDst, Graphics.BufferCopySrc, Graphics.BufferVertex]
      }
      let dst = Graphics.create_buffer device {
        size = 16
        usage = [Graphics.BufferCopyDst, Graphics.BufferCopySrc]
      }
      let map_buf = Graphics.create_buffer device {
        size = 16
        usage = [Graphics.BufferMapRead, Graphics.BufferCopyDst]
      }

      let pattern = [1, 2, 3, 4, 10, 20, 30, 40, 99, 98, 97, 96, 255, 0, 128, 64]
      Graphics.write_buffer device src 0 (mk_bytes pattern)
      Graphics.write_buffer device src 16 Bytes.empty
      Graphics.copy_buffer device src dst { src_offset = 4; dst_offset = 8; size = 8 }
      let got_sub = Graphics.read_buffer device dst 8 8
      assert_eq_bytes "buffer copy subrange" [10, 20, 30, 40, 99, 98, 97, 96] got_sub
      let got_empty = Graphics.read_buffer device dst 16 0
      assert_eq_bytes "buffer empty read" [] got_empty

      Graphics.write_buffer device map_buf 0 (mk_bytes pattern)
      let got_map = Graphics.read_buffer device map_buf 4 8
      assert_eq_bytes "map_read offset 4" [10, 20, 30, 40, 99, 98, 97, 96] got_map

      // 3x2 Rgba8Unorm texture (unpadded row = 12 bytes, padded = 256 bytes).
      let tex = Graphics.create_texture device (
        Graphics.texture_2d 3 2 Graphics.Rgba8Unorm [
          Graphics.TextureCopyDst,
          Graphics.TextureCopySrc,
          Graphics.TextureBinding,
        ]
      )
      let view = Graphics.create_texture_view device tex Graphics.default_texture_view
      let sampler = Graphics.create_sampler device Graphics.default_sampler
      let _ = (view, sampler)

      let row0 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
      let row1 = [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
      let pad = List.repeat 244 238
      let padded = row0 ++ pad ++ row1 ++ pad
      let region = Graphics.full_region 3 2
      Graphics.write_texture device tex { region; layout = { offset = 0; bytes_per_row = 256 } } (mk_bytes padded)
      let pixels = Graphics.read_texture device tex region
      assert_eq_bytes "padded rgba8 texture roundtrip" (row0 ++ row1) pixels

      let staging = Graphics.create_buffer device {
        size = 512
        usage = [Graphics.BufferCopyDst, Graphics.BufferCopySrc]
      }
      Graphics.copy_texture_to_buffer device tex staging { region; layout = { offset = 0; bytes_per_row = 256 } }
      let row1_via_buf = Graphics.read_buffer device staging 256 12
      assert_eq_bytes "copy_texture_to_buffer row1" row1 row1_via_buf

      let tex2 = Graphics.create_texture device (
        Graphics.texture_2d 3 2 Graphics.Rgba8Unorm [
          Graphics.TextureCopyDst,
          Graphics.TextureCopySrc,
        ]
      )
      Graphics.copy_buffer_to_texture device staging tex2 { region; layout = { offset = 0; bytes_per_row = 256 } }
      let pixels2 = Graphics.read_texture device tex2 region
      assert_eq_bytes "copy_buffer_to_texture roundtrip" (row0 ++ row1) pixels2
      ()
    }
  with
  | GraphicsError failure -> App.fail failure.message
"#;

#[test]
fn resources_roundtrip_bytes_and_padded_textures_and_release_in_scope_order() {
    use H::*;
    let (program, root) = lower(ROUNDTRIP_PROGRAM);
    for tier in TIERS {
        let trace = tier.run(&program, &root, None);
        assert_eq!(trace.sim.live_handles(), 0, "{tier:?} leaked handles");
        assert_eq!(
            trace.sim.persistent_bytes(),
            0,
            "{tier:?} leaked persistent"
        );
        assert_eq!(trace.sim.staging_bytes(), 0, "{tier:?} leaked staging");
        assert!(
            trace.ops.ends_with(&[
                GraphicsTextureDestroy,
                GraphicsBufferDestroy,
                GraphicsSamplerDestroy,
                GraphicsTextureViewDestroy,
                GraphicsTextureDestroy,
                GraphicsBufferDestroy,
                GraphicsBufferDestroy,
                GraphicsBufferDestroy,
                GraphicsClose,
            ]),
            "{tier:?} unexpected cleanup tail: {:?}",
            trace.ops
        );
    }
}

const VALIDATION_PROGRAM: &str = r#"module App.Main exposing (main)
import App
import Bytes
import Result
import Vm.Graphics as Graphics exposing (GraphicsError(..))

expect_reason :
  String -> Graphics.Reason -> (Unit ->{IO, Async; GraphicsError} Unit)^c ->{IO, Async; AppError}
  Unit
let expect_reason label wanted run_op =
  let got =
    try
      run_op ()
      None
    with
    | GraphicsError failure -> Some failure.reason
  if got == Some wanted then
    ()
  else
    App.fail (label ++ ": unexpected reason")

mk_bytes : List Int ->{} Bytes.Bytes
let mk_bytes xs = Result.with_default Bytes.empty (Bytes.from_list xs)

main : Unit ->{IO, Async; AppError} Unit
let main () =
  try
    scope {
      let d1 = Graphics.open_device Graphics.defaults
      let d2 = Graphics.open_device Graphics.defaults

      // Descriptor validation.
      expect_reason "zero buffer" Graphics.Invalid (fun () -> scope {
        let _ = Graphics.create_buffer d1 { size = 0; usage = [Graphics.BufferCopyDst] }
        ()
      })
      expect_reason "empty buffer usage" Graphics.Invalid (fun () -> scope {
        let _ = Graphics.create_buffer d1 { size = 16; usage = [] }
        ()
      })
      expect_reason "map_read+copy_src" Graphics.Invalid (fun () -> scope {
        let _ = Graphics.create_buffer d1 {
          size = 16
          usage = [Graphics.BufferMapRead, Graphics.BufferCopySrc]
        }
        ()
      })
      expect_reason "depth copy unsupported" Graphics.Unsupported (fun () -> scope {
        let _ = Graphics.create_texture d1 (
          Graphics.texture_2d 4 4 Graphics.Depth24Plus [Graphics.TextureCopySrc]
        )
        ()
      })

      let b1 = Graphics.create_buffer d1 {
        size = 16
        usage = [Graphics.BufferCopyDst, Graphics.BufferCopySrc]
      }
      let t1 = Graphics.create_texture d1 (
        Graphics.texture_2d 2 2 Graphics.Rgba8Unorm [
          Graphics.TextureCopyDst,
          Graphics.TextureCopySrc,
        ]
      )

      // Bounds, alignment, self-copy, and wrong-device checks.
      expect_reason "unaligned write" Graphics.Invalid (fun () ->
        Graphics.write_buffer d1 b1 2 (mk_bytes [1, 2, 3, 4])
      )
      expect_reason "oob write" Graphics.Invalid (fun () ->
        Graphics.write_buffer d1 b1 12 (mk_bytes [1, 2, 3, 4, 5, 6, 7, 8])
      )
      expect_reason "self copy" Graphics.Invalid (fun () ->
        Graphics.copy_buffer d1 b1 b1 { src_offset = 0; dst_offset = 4; size = 4 }
      )
      expect_reason "wrong device write_buffer" Graphics.Invalid (fun () ->
        Graphics.write_buffer d2 b1 0 (mk_bytes [1, 2, 3, 4])
      )
      expect_reason "wrong device read_buffer" Graphics.Invalid (fun () ->
        let _ = Graphics.read_buffer d2 b1 0 4
        ()
      )
      expect_reason "wrong device read_texture" Graphics.Invalid (fun () ->
        let _ = Graphics.read_texture d2 t1 (Graphics.full_region 2 2)
        ()
      )
      expect_reason "short texture write" Graphics.Invalid (fun () ->
        Graphics.write_texture
          d1
          t1
          { region = Graphics.full_region 2 2; layout = { offset = 0; bytes_per_row = 8 } }
          (mk_bytes [1, 2, 3, 4])
      )
      expect_reason "unaligned copy_buffer_to_texture" Graphics.Invalid (fun () ->
        Graphics.copy_buffer_to_texture
          d1
          b1
          t1
          { region = Graphics.full_region 2 2; layout = { offset = 0; bytes_per_row = 8 } }
      )
      expect_reason "bad view mip" Graphics.Invalid (fun () -> scope {
        let _ = Graphics.create_texture_view d1 t1 { base_mip_level = 1; mip_level_count = None }
        ()
      })

      // Budget enforcement and deterministic reclamation when inner scope exits.
      scope {
        let _big = Graphics.create_buffer d1 { size = 192; usage = [Graphics.BufferCopyDst] }
        expect_reason "over budget" Graphics.OutOfMemory (fun () -> scope {
          let _too_much = Graphics.create_buffer d1 { size = 64; usage = [Graphics.BufferCopyDst] }
          ()
        })
      }
      // After inner scope exits, the 192 bytes were freed so 200 bytes now fits.
      scope {
        let _ok = Graphics.create_buffer d1 { size = 200; usage = [Graphics.BufferCopyDst] }
        ()
      }
      ()
    }
  with
  | GraphicsError failure -> App.fail failure.message
"#;

#[test]
fn validation_wrong_device_and_budget_exhaustion_report_typed_reasons() {
    let (program, root) = lower(VALIDATION_PROGRAM);
    for tier in TIERS {
        let trace = tier.run_with(
            &program,
            &root,
            Trace {
                sim: SimGpu::with_budget(256),
                ..Trace::default()
            },
        );
        assert_eq!(trace.sim.live_handles(), 0, "{tier:?} leaked handles");
        assert_eq!(trace.sim.persistent_bytes(), 0);
        assert_eq!(trace.sim.staging_bytes(), 0);
    }
}

const INTERRUPT_BUFFER_READBACK: &str = r"module App.Main exposing (main)
import App
import Effect
import Vm.Graphics as Graphics exposing (GraphicsError(..))

main : Unit ->{IO, Async; AppError} Unit
let main () = scope s {
  let reader = Fiber.spawn s (fun _ -> ()) (task {
    try
      scope {
        let device = Graphics.open_device Graphics.defaults
        let buf = Graphics.create_buffer device {
          size = 16
          usage = [Graphics.BufferCopyDst, Graphics.BufferCopySrc]
        }
        let _ = Graphics.read_buffer device buf 0 16
        ()
      }
    with
    | GraphicsError failure -> App.fail failure.message
  })
  Effect.yield_now ()
  Effect.yield_now ()
  Effect.yield_now ()
  Effect.yield_now ()
  Fiber.interrupt reader
}
";

const INTERRUPT_TEXTURE_READBACK: &str = r"module App.Main exposing (main)
import App
import Effect
import Vm.Graphics as Graphics exposing (GraphicsError(..))

main : Unit ->{IO, Async; AppError} Unit
let main () = scope s {
  let reader = Fiber.spawn s (fun _ -> ()) (task {
    try
      scope {
        let device = Graphics.open_device Graphics.defaults
        let tex = Graphics.create_texture device (
          Graphics.texture_2d 2 2 Graphics.Rgba8Unorm [
            Graphics.TextureCopyDst,
            Graphics.TextureCopySrc,
          ]
        )
        let _ = Graphics.read_texture device tex (Graphics.full_region 2 2)
        ()
      }
    with
    | GraphicsError failure -> App.fail failure.message
  })
  Effect.yield_now ()
  Effect.yield_now ()
  Effect.yield_now ()
  Effect.yield_now ()
  Fiber.interrupt reader
}
";

#[test]
fn interrupting_a_pending_buffer_or_texture_readback_cancels_and_frees_staging() {
    use H::*;
    let (buf_prog, buf_root) = lower(INTERRUPT_BUFFER_READBACK);
    let (tex_prog, tex_root) = lower(INTERRUPT_TEXTURE_READBACK);
    for tier in TIERS {
        let tb = tier.run_with(
            &buf_prog,
            &buf_root,
            Trace {
                pending: Some(GraphicsReadbackPoll),
                ..Trace::default()
            },
        );
        assert_eq!(
            tb.ops,
            vec![
                GraphicsOpen,
                GraphicsReady,
                GraphicsBufferCreate,
                GraphicsBufferRead,
                GraphicsReadbackPoll,
                GraphicsReadbackCancel,
                GraphicsBufferDestroy,
                GraphicsClose,
            ],
            "{tier:?} buffer readback interrupt"
        );
        assert_eq!(tb.sim.live_handles(), 0);
        assert_eq!(tb.sim.staging_bytes(), 0);

        let tt = tier.run_with(
            &tex_prog,
            &tex_root,
            Trace {
                pending: Some(GraphicsReadbackPoll),
                ..Trace::default()
            },
        );
        assert_eq!(
            tt.ops,
            vec![
                GraphicsOpen,
                GraphicsReady,
                GraphicsTextureCreate,
                GraphicsTextureRead,
                GraphicsReadbackPoll,
                GraphicsReadbackCancel,
                GraphicsTextureDestroy,
                GraphicsClose,
            ],
            "{tier:?} texture readback interrupt"
        );
        assert_eq!(tt.sim.live_handles(), 0);
        assert_eq!(tt.sim.staging_bytes(), 0);
    }
}

#[test]
fn mid_scope_faults_release_only_already_created_gpu_resources() {
    use H::*;
    let (program, root) = lower(ROUNDTRIP_PROGRAM);
    for tier in TIERS {
        for fault in [
            GraphicsBufferWrite,
            GraphicsTextureCreate,
            GraphicsReadbackPoll,
            GraphicsSamplerCreate,
        ] {
            let trace = tier.run(&program, &root, Some(fault));
            assert_eq!(trace.sim.live_handles(), 0, "{tier:?} fault={fault:?}");
            assert_eq!(trace.sim.persistent_bytes(), 0, "{tier:?} fault={fault:?}");
            assert_eq!(trace.sim.staging_bytes(), 0, "{tier:?} fault={fault:?}");
            assert_eq!(
                trace.ops.last().copied(),
                Some(GraphicsClose),
                "{tier:?} fault={fault:?}"
            );
        }
    }
}

#[test]
fn graphics_capability_is_enforced_for_every_new_resource_and_transfer_op() {
    use H::*;
    install();
    let (program, _) = lower(ROUNDTRIP_PROGRAM);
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
        GraphicsBufferCreate,
        GraphicsBufferDestroy,
        GraphicsBufferWrite,
        GraphicsBufferCopy,
        GraphicsBufferRead,
        GraphicsTextureCreate,
        GraphicsTextureDestroy,
        GraphicsTextureWrite,
        GraphicsTextureRead,
        GraphicsBufferToTexture,
        GraphicsTextureToBuffer,
        GraphicsTextureViewCreate,
        GraphicsTextureViewDestroy,
        GraphicsSamplerCreate,
        GraphicsSamplerDestroy,
        GraphicsReadbackPoll,
        GraphicsReadbackCancel,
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
    assert!(TRACE.take().ops.is_empty());
    heap.finish().expect("no leaks");
}
