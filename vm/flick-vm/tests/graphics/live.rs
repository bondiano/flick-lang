//! Live offscreen `wgpu` round-trip test running real Flick programs on both
//! Reference and Engine tiers. Runs whenever a `wgpu` adapter is available;
//! skips gracefully only if no adapter exists locally and `FLICK_TEST_GPU` is unset.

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

const OFFSCREEN_GPU_PROGRAM: &str = r#"module App.Main exposing (main)
import App
import Bytes
import List
import Result
import Vm.Graphics as Graphics exposing (GraphicsError(..))

mk_bytes : List Int ->{} Bytes.Bytes
let mk_bytes xs = Result.with_default Bytes.empty (Bytes.from_list xs)

assert_bytes : String -> List Int -> Bytes.Bytes ->{; AppError} Unit
let assert_bytes label expected actual =
  if Bytes.to_list actual == expected then
    ()
  else
    App.fail (label ++ ": byte mismatch")

expect_reason :
  String -> Graphics.Reason -> (Unit ->{IO, Async; GraphicsError} Unit)^c ->{IO, Async; AppError}
  Unit
let expect_reason label wanted op =
  let got =
    try
      op ()
      None
    with
    | GraphicsError failure -> Some failure.reason
  if got == Some wanted then
    ()
  else
    App.fail (label ++ ": unexpected error reason")

main : Unit ->{IO, Async; AppError} Unit
let main () =
  try
    scope {
      let device = Graphics.open_device Graphics.defaults
      let info = Graphics.info device
      if info.max_buffer_size <= 0 || info.max_texture_dimension_2d <= 0 then
        App.fail "invalid device limits"
      else
        ()

      // 1. Buffer upload, copy, staging readback, empty boundary, and MapRead offset 4.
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
      let pattern = [17, 34, 51, 68, 85, 102, 119, 136, 153, 170, 187, 204, 221, 238, 255, 1]
      Graphics.write_buffer device src 0 (mk_bytes pattern)
      Graphics.write_buffer device src 16 Bytes.empty
      Graphics.copy_buffer device src dst { src_offset = 4; dst_offset = 4; size = 8 }
      assert_bytes "staging buffer readback" [85, 102, 119, 136, 153, 170, 187, 204] (
        Graphics.read_buffer device dst 4 8
      )
      assert_bytes "empty buffer readback" [] (Graphics.read_buffer device dst 16 0)

      Graphics.write_buffer device map_buf 0 (mk_bytes pattern)
      assert_bytes "map_read offset 4" [85, 102, 119, 136, 153, 170, 187, 204] (
        Graphics.read_buffer device map_buf 4 8
      )

      // 2. Padded-row 3x2 Rgba8Unorm texture round-trip (12-byte rows padded to 256).
      let tex = Graphics.create_texture device (
        Graphics.texture_2d 3 2 Graphics.Rgba8Unorm [
          Graphics.TextureCopyDst,
          Graphics.TextureCopySrc,
          Graphics.TextureBinding,
        ]
      )
      let _view = Graphics.create_texture_view device tex Graphics.default_texture_view
      let _sampler = Graphics.create_sampler device Graphics.default_sampler
      let row0 = [10, 20, 30, 255, 40, 50, 60, 255, 70, 80, 90, 255]
      let row1 = [100, 110, 120, 255, 130, 140, 150, 255, 160, 170, 180, 255]
      let pad = List.repeat 244 238
      let padded = row0 ++ pad ++ row1 ++ pad
      let region = Graphics.full_region 3 2
      Graphics.write_texture device tex { region; layout = { offset = 0; bytes_per_row = 256 } } (mk_bytes padded)
      assert_bytes "padded rgba8 read_texture" (row0 ++ row1) (
        Graphics.read_texture device tex region
      )

      // 3. Padded-row 5x3 R8Unorm texture round-trip + buffer-texture copies.
      let r8 = Graphics.create_texture device (
        Graphics.texture_2d 5 3 Graphics.R8Unorm [
          Graphics.TextureCopyDst,
          Graphics.TextureCopySrc,
        ]
      )
      let r0 = [1, 2, 3, 4, 5]
      let r1 = [6, 7, 8, 9, 10]
      let r2 = [11, 12, 13, 14, 15]
      let rpad = List.repeat 251 170
      let r8_buf = Graphics.create_buffer device {
        size = 768
        usage = [Graphics.BufferCopyDst, Graphics.BufferCopySrc]
      }
      Graphics.write_buffer device r8_buf 0 (mk_bytes (r0 ++ rpad ++ r1 ++ rpad ++ r2 ++ rpad))
      Graphics.copy_buffer_to_texture
        device
        r8_buf
        r8
        { region = Graphics.full_region 5 3; layout = { offset = 0; bytes_per_row = 256 } }
      assert_bytes "r8 padded copy_buffer_to_texture" (r0 ++ r1 ++ r2) (
        Graphics.read_texture device r8 (Graphics.full_region 5 3)
      )

      // 4. Negative validation checks on the live wgpu host.
      expect_reason "zero buffer" Graphics.Invalid (fun () -> scope {
        let _ = Graphics.create_buffer device { size = 0; usage = [Graphics.BufferCopyDst] }
        ()
      })
      expect_reason "unaligned write" Graphics.Invalid (fun () ->
        Graphics.write_buffer device src 2 (mk_bytes [1, 2, 3, 4])
      )
      expect_reason "depth copy" Graphics.Unsupported (fun () -> scope {
        let _ = Graphics.create_texture device (
          Graphics.texture_2d 4 4 Graphics.Depth24Plus [Graphics.TextureCopySrc]
        )
        ()
      })
      ()
    }
  with
  | GraphicsError failure ->
    match failure.reason with
    | Graphics.Unavailable -> App.fail ("NO_ADAPTER:" ++ failure.message)
    | _ -> App.fail failure.message
"#;

#[test]
fn offscreen_wgpu_buffer_and_padded_texture_roundtrip_on_both_tiers() {
    install();
    let require_gpu = env::var_os("FLICK_TEST_GPU").is_some();
    let (program, root) = lower(OFFSCREEN_GPU_PROGRAM);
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
