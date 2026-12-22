//! Live `wgpu` offscreen tests of the 10,000-sprite benchmark (`vm/bench/sprites`):
//! - Verifies deterministic textured offscreen pixel output (background, all 4
//!   atlas quadrants, >70% non-background coverage, and pixel checksum) for both
//!   the 64-sprite comparison scene and the 10,000-sprite scene.
//! - Verifies `RunStats.gpu` counters directly on live Lavapipe/Vulkan: exact
//!   upload count, bytes copied, 1 `draw_indexed` & 1 `submit` per frame,
//!   identical steady-state resource/submission/upload counts for 64 vs 10,000
//!   sprites, and zero leaked VM heap objects or native GPU handles on exit.

use std::env;

use flick_vm::engine::RunStats;
use flick_vm::image::{
    VmImage, build_static_image, execute_sandboxed_image_main_engine_with_sink_measured,
    execute_sandboxed_image_main_native_with_sink_measured,
    execute_sandboxed_image_main_with_sink_measured,
};
use flick_vm_core::sandbox::SandboxConfig;
use flick_vm_core::{Heap, ProgramOutcome};
use flick_vm_stdlib::host::error_format::app_error_message;
use flick_vm_stdlib::{ConsoleSink, HostMode};

use super::live_triangle::live_gpu_lock;
use super::sprites_bench::lower_sprites_full;
use super::{USE_NATIVE, install, main_name};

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

#[derive(Debug, Default)]
struct CaptureSink {
    stdout: String,
    stderr: String,
}

impl ConsoleSink for CaptureSink {
    fn write_stdout(&mut self, text: &str) {
        self.stdout.push_str(text);
    }
    fn write_stderr(&mut self, text: &str) {
        self.stderr.push_str(text);
    }
}

#[derive(Copy, Clone, Debug)]
enum Mode {
    Reference,
    EngineInterpreted,
    EngineNative,
}

enum Outcome {
    Ok(String, Box<RunStats>),
    Unavailable(String),
}

fn run_live_measured(mode: Mode, image: &VmImage, args: &[&str]) -> Outcome {
    let mut heap = Heap::new();
    let mut sink = CaptureSink::default();
    let entry = main_name();
    let sandbox = SandboxConfig::unrestricted();
    let program_args: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    let (report, mut stats) = match mode {
        Mode::Reference => {
            let (report, gpu) = execute_sandboxed_image_main_with_sink_measured(
                &mut heap,
                image,
                &entry,
                HostMode::LiveOs,
                program_args,
                &mut sink,
                &sandbox,
            )
            .expect("reference measured run");
            let mut stats = RunStats::from_heap_only("reference", false, heap.stats());
            stats.set_gpu(gpu);
            (report, stats)
        }
        Mode::EngineInterpreted => execute_sandboxed_image_main_engine_with_sink_measured(
            &mut heap,
            image,
            &entry,
            HostMode::LiveOs,
            program_args,
            &mut sink,
            &sandbox,
        )
        .expect("engine interpreted measured run"),
        Mode::EngineNative => execute_sandboxed_image_main_native_with_sink_measured(
            &mut heap,
            image,
            &entry,
            HostMode::LiveOs,
            program_args,
            &mut sink,
            &sandbox,
        )
        .expect("engine native measured run"),
    };
    let res = match report.outcome {
        ProgramOutcome::Returned(val) => {
            heap.drop_value(val).expect("drop return");
            Ok(())
        }
        ProgramOutcome::Raised(err) => {
            let msg = app_error_message(&heap, &err).unwrap_or_default();
            heap.drop_value(err).expect("drop error");
            Err(msg)
        }
        other => {
            let _ = other.release(&mut heap);
            panic!("{mode:?} unexpected outcome");
        }
    };
    heap.finish().expect("zero leaked VM heap objects");
    stats.refresh_heap(heap.stats());
    stats.refresh_peak_bytes(heap.peak_live_bytes());
    match res {
        Ok(()) => Outcome::Ok(sink.stdout, Box::new(stats)),
        Err(msg) if msg.starts_with("Unavailable:") => Outcome::Unavailable(msg),
        Err(msg) => panic!("{mode:?} failed: {msg} (stdout={})", sink.stdout),
    }
}

fn assert_live_scene_counters(
    mode: Mode,
    stdout: &str,
    stats: &RunStats,
    sprites: u64,
    target_dim: u64,
    expected_checksum: &mut Option<i64>,
) {
    let parsed: serde_json::Value = serde_json::from_str(stdout.trim()).expect("scene json");
    assert_eq!(parsed["verify"]["verified"], true, "{mode:?}: {parsed}");
    let non_bg = parsed["verify"]["non_bg_samples"]
        .as_u64()
        .expect("non_bg_samples");
    assert!(
        non_bg >= 700,
        "{mode:?}: expected >= 700 non-bg samples, got {non_bg}"
    );
    let checksum = parsed["verify"]["checksum"].as_i64().expect("checksum");
    if let Some(prev) = *expected_checksum {
        assert_eq!(checksum, prev, "{mode:?}: deterministic checksum mismatch");
    } else {
        *expected_checksum = Some(checksum);
    }
    assert_eq!(stats.allocations, stats.frees, "{mode:?}: zero VM leaks");
    assert!(stats.peak_live_bytes > 0);
    assert!(stats.peak_live_objects > 0);
    let gpu = stats.gpu.as_ref().expect("gpu stats recorded");
    assert!(!gpu.adapter_name.is_empty());
    assert!(!gpu.adapter_backend.is_empty());
    assert_eq!(gpu.live_resources_at_exit, 0, "{mode:?}: zero GPU leaks");
    assert_eq!(gpu.outstanding_submissions_at_exit, 0, "{mode:?}");
    assert_eq!(gpu.draw_calls, 0);
    assert_eq!(gpu.draw_indexed_calls, 2);
    assert_eq!(gpu.render_submissions, 2);
    assert_eq!(gpu.render_passes, 2);
    assert_eq!(gpu.instances_drawn, 2 * sprites);
    assert_eq!(gpu.buffer_writes, 4);
    assert_eq!(gpu.buffer_write_bytes, 64 + 12 + 2 * (sprites * 16));
    assert_eq!(gpu.texture_writes, 1);
    assert_eq!(gpu.texture_write_bytes, 64 * 64 * 4);
    assert_eq!(gpu.readbacks, 1);
    assert_eq!(gpu.readback_bytes, target_dim * target_dim * 4);
    assert!(
        gpu.peak_outstanding_submissions >= 1 && gpu.peak_outstanding_submissions <= 2,
        "unexpected peak outstanding submissions: {}",
        gpu.peak_outstanding_submissions
    );
}

#[test]
fn live_sprites_small_and_10000_verify_textured_pixels_and_gpu_counters() {
    install();
    let _lock = live_gpu_lock();
    let require_gpu = env::var_os("FLICK_TEST_GPU").is_some();
    let (program, root, ifaces) = lower_sprites_full();
    let image = build_static_image(program, ifaces, Some(main_name()), Some(root)).expect("image");
    let _guard = NativeGuard::enter();

    let args_64 = [
        "--sprites",
        "64",
        "--warmup",
        "1",
        "--frames",
        "1",
        "--width",
        "256",
        "--height",
        "256",
        "--verify",
        "on",
    ];
    let mut expected_checksum_64 = None;
    let mut stats_64_native = None;
    for mode in [Mode::Reference, Mode::EngineInterpreted, Mode::EngineNative] {
        let (stdout, stats) = match run_live_measured(mode, &image, &args_64) {
            Outcome::Ok(s, st) => (s, st),
            Outcome::Unavailable(msg) if !require_gpu => {
                eprintln!("skipping live_sprites (no adapter): {msg}");
                return;
            }
            Outcome::Unavailable(msg) => panic!("FLICK_TEST_GPU=1 set but no GPU adapter: {msg}"),
        };
        assert_live_scene_counters(mode, &stdout, &stats, 64, 256, &mut expected_checksum_64);
        if matches!(mode, Mode::EngineNative) {
            stats_64_native = Some(*stats);
        }
    }

    let args_10k = [
        "--sprites",
        "10000",
        "--warmup",
        "1",
        "--frames",
        "1",
        "--width",
        "512",
        "--height",
        "512",
        "--verify",
        "on",
    ];
    let mut expected_checksum_10k = None;
    let mut stats_10k_native = None;
    for mode in [Mode::EngineInterpreted, Mode::EngineNative] {
        let (stdout, stats) = match run_live_measured(mode, &image, &args_10k) {
            Outcome::Ok(s, st) => (s, st),
            Outcome::Unavailable(msg) => panic!("adapter vanished mid-test: {msg}"),
        };
        assert_live_scene_counters(
            mode,
            &stdout,
            &stats,
            10_000,
            512,
            &mut expected_checksum_10k,
        );
        if matches!(mode, Mode::EngineNative) {
            stats_10k_native = Some(*stats);
        }
    }

    // Steady-state GPU uploads, draws, submits, and peak live resources are
    // identical between 64 and 10,000 sprites (O(1) batching).
    let g64 = stats_64_native.expect("64 stats").gpu.expect("64 gpu");
    let g10k = stats_10k_native.expect("10k stats").gpu.expect("10k gpu");
    assert_eq!(g64.buffer_writes, g10k.buffer_writes);
    assert_eq!(g64.texture_writes, g10k.texture_writes);
    assert_eq!(g64.render_submissions, g10k.render_submissions);
    assert_eq!(g64.draw_indexed_calls, g10k.draw_indexed_calls);
    assert_eq!(g64.peak_live_resources, g10k.peak_live_resources);
}
