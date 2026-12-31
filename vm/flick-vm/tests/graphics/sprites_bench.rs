//! Hardware-independent regression tests for the application-level 10,000-sprite
//! benchmark (`vm/bench/sprites`) executing against `SimGpu`:
//! - Runs both small (64 sprites) and full (10,000 sprites) steady-state scenes.
//! - Asserts GPU host transitions per steady-state frame are IDENTICAL for 64 vs
//!   10,000 sprites (zero per-sprite host calls).
//! - Asserts exactly 1 `draw_indexed(6, sprite_count, 0, 0, 0)` and 1 `submit`
//!   per steady-state frame, with `sprite_count * 16` bytes uploaded per frame.
//! - Asserts live GPU handles and outstanding submissions stay constant and
//!   bounded across repeated steady-state frames, with zero leaks on exit.

use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::iface::Interface;
use flick_core::ir::memory::{HostServiceIntrinsic as H, Name, Program};
use flick_core::source::SourceMap;
use flick_core::{project, repl};
use flick_vm_core::{Heap, ProgramOutcome};
use flick_vm_engine as engine;
use flick_vm_reference as reference;
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::host::error_format::app_error_message;

use super::{TIERS, TRACE, Tier, Trace, install, main_name};

const SPRITES_MODULE: &str = include_str!("../../../bench/sprites/src/App/Sprites.fl");
const SPRITES_MAIN: &str = include_str!("../../../bench/sprites/src/App/Main.fl");

struct SpritesFiles;

impl project::Host for SpritesFiles {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == Path::new("App/Sprites.fl") {
            Ok(SPRITES_MODULE.as_bytes().to_vec())
        } else if path == Path::new("App/Main.fl") {
            Ok(SPRITES_MAIN.as_bytes().to_vec())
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

pub(crate) fn lower_sprites_full() -> (Program, Name, Vec<Interface>) {
    let (diagnostics, compilation) = project::compile(
        &SpritesFiles,
        &mut SourceMap::default(),
        None,
        &[
            PathBuf::from("App/Sprites.fl"),
            PathBuf::from("App/Main.fl"),
        ],
    );
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "compile vm/bench/sprites failed: {diagnostics:?}"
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

fn run_sim(tier: Tier, program: &Program, root: &Name, args: &[&str]) -> (Trace, String) {
    install();
    TRACE.set(Trace::default());
    let mut heap = Heap::new();
    let entry = main_name();
    let program_args: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    let report = match tier {
        Tier::Reference => reference::execute_rooted_main_program_outcome_with_args(
            &mut heap,
            program,
            &entry,
            root,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
        ),
        Tier::Engine => engine::execute_rooted_main_program_outcome_with_args(
            &mut heap,
            program,
            &entry,
            root,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
        )
        .expect("prepare"),
    };
    let trace = TRACE.take();
    let stdout = report.stdout.clone();
    match &report.outcome {
        ProgramOutcome::Returned(_) => {}
        ProgramOutcome::Raised(err) => {
            let msg = app_error_message(&heap, err).unwrap_or_default();
            panic!("{tier:?} raised AppError: {msg}");
        }
        other => panic!("{tier:?} unexpected outcome: {other:?}"),
    }
    report.outcome.release(&mut heap).expect("release");
    heap.finish().expect("zero leaked VM heap objects");
    (trace, stdout)
}

fn assert_steady_state_trace(
    label: &str,
    trace: &Trace,
    sprite_count: usize,
    total_frames: usize,
    max_outstanding: i64,
) {
    assert_eq!(
        trace.sim.cmds.submissions.len(),
        total_frames,
        "{label}: expected 1 submit per steady-state frame"
    );
    let expected_draw = format!("draw_indexed(6,{sprite_count},0,0,0)");
    let expected_live = trace.sim.cmds.submissions[0].live_handles;
    assert!(expected_live > 0, "{label}: expected live GPU resources");
    for (idx, sub) in trace.sim.cmds.submissions.iter().enumerate() {
        assert_eq!(
            sub.passes.len(),
            1,
            "{label} frame {idx}: single render pass"
        );
        assert!(!sub.passes[0].targets_frame, "{label}: offscreen target");
        let cmds = &sub.passes[0].commands;
        assert_eq!(cmds.len(), 6, "{label} frame {idx}: {cmds:?}");
        assert!(cmds[0].starts_with("set_pipeline("));
        assert!(cmds[1].starts_with("set_bind_group(0,"));
        assert!(cmds[2].starts_with("set_vertex_buffer(0,"));
        assert!(cmds[3].starts_with("set_vertex_buffer(1,"));
        assert!(cmds[4].starts_with("set_index_buffer("));
        assert_eq!(cmds[5], expected_draw, "{label} frame {idx}");
        assert_eq!(
            sub.live_handles, expected_live,
            "{label} frame {idx}: live GPU resources drifted across steady-state frames"
        );
        assert!(
            sub.outstanding_before <= max_outstanding,
            "{label} frame {idx}: outstanding submissions {} exceeded bound {max_outstanding}",
            sub.outstanding_before
        );
    }
    // 2 init buffer writes (quad VB 64B, quad IB 12B) + 1 instance upload per steady-state frame.
    let expected_bytes = sprite_count * 16;
    assert_eq!(
        trace.sim.cmds.write_buffer_sizes.len(),
        2 + total_frames,
        "{label}: expected 2 init + {total_frames} steady-state write_buffer calls"
    );
    assert_eq!(trace.sim.cmds.write_buffer_sizes[0], 64);
    assert_eq!(trace.sim.cmds.write_buffer_sizes[1], 12);
    for (idx, &sz) in trace.sim.cmds.write_buffer_sizes[2..].iter().enumerate() {
        assert_eq!(
            sz, expected_bytes,
            "{label} frame {idx}: expected {expected_bytes} instance bytes uploaded"
        );
    }
    assert_eq!(
        trace.sim.live_handles(),
        0,
        "{label}: zero GPU handle leaks"
    );
    assert_eq!(
        trace.sim.persistent_bytes(),
        0,
        "{label}: zero persistent GPU bytes leaked"
    );
    assert_eq!(
        trace.sim.staging_bytes(),
        0,
        "{label}: zero staging GPU bytes leaked"
    );
    assert_eq!(
        trace.sim.cmds.outstanding_total(),
        0,
        "{label}: zero outstanding GPU submissions at exit"
    );
}

fn assert_steady_frame_deltas(program: &Program, root: &Name, two_frame_ops: usize) {
    let (init_only, _) = run_sim(
        Tier::Engine,
        program,
        root,
        &[
            "--sprites",
            "10000",
            "--warmup",
            "0",
            "--frames",
            "0",
            "--width",
            "256",
            "--height",
            "256",
            "--verify",
            "off",
        ],
    );
    assert!(init_only.sim.cmds.submissions.is_empty());
    assert_eq!(init_only.sim.live_handles(), 0);

    let (three_frames, _) = run_sim(
        Tier::Engine,
        program,
        root,
        &[
            "--sprites",
            "10000",
            "--warmup",
            "1",
            "--frames",
            "2",
            "--width",
            "256",
            "--height",
            "256",
            "--verify",
            "off",
        ],
    );
    assert_steady_state_trace("engine-10000-3f", &three_frames, 10_000, 3, 0);
    assert_eq!(
        two_frame_ops - init_only.ops.len(),
        2 * 3,
        "2 steady-state frames must add exactly 6 GPU host ops (3/frame)"
    );
    assert_eq!(
        three_frames.ops.len() - two_frame_ops,
        3,
        "1 additional steady-state frame must add exactly 3 GPU host ops"
    );

    let first_submit = three_frames
        .ops
        .iter()
        .position(|&op| op == H::GraphicsQueueSubmit)
        .expect("submit op");
    let steady_start = first_submit - 1;
    let expected_frame_ops = [
        H::GraphicsBufferWrite,
        H::GraphicsQueueSubmit,
        H::GraphicsSubmissionPoll,
    ];
    for frame in 0..3 {
        let slice = &three_frames.ops[steady_start + frame * 3..steady_start + (frame + 1) * 3];
        assert_eq!(slice, expected_frame_ops, "steady-state frame {frame} ops");
    }
}

fn assert_pipelined_bounded(program: &Program, root: &Name) {
    for tier in TIERS {
        let (pipelined, _) = run_sim(
            tier,
            program,
            root,
            &[
                "--sprites",
                "64",
                "--warmup",
                "1",
                "--frames",
                "5",
                "--width",
                "256",
                "--height",
                "256",
                "--sync",
                "pipelined",
                "--verify",
                "off",
            ],
        );
        assert_steady_state_trace("pipelined-64", &pipelined, 64, 6, 3);
    }
}

#[test]
fn sprites_bench_has_identical_host_crossings_for_64_vs_10000_sprites_and_zero_leaks() {
    let (program, root, _) = lower_sprites_full();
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
        "off",
    ];
    let args_10k = [
        "--sprites",
        "10000",
        "--warmup",
        "1",
        "--frames",
        "1",
        "--width",
        "256",
        "--height",
        "256",
        "--verify",
        "off",
    ];

    let (ref_64, ref_out) = run_sim(Tier::Reference, &program, &root, &args_64);
    assert_steady_state_trace("ref-64", &ref_64, 64, 2, 0);
    let parsed_ref: serde_json::Value = serde_json::from_str(ref_out.trim()).expect("ref json");
    assert_eq!(parsed_ref["sprites"], 64);
    assert_eq!(parsed_ref["measured_frames"], 1);

    let (eng_64, _) = run_sim(Tier::Engine, &program, &root, &args_64);
    assert_steady_state_trace("engine-64", &eng_64, 64, 2, 0);
    assert_eq!(
        ref_64.ops, eng_64.ops,
        "Reference and Engine GPU op traces match"
    );

    let (eng_10k, eng_out) = run_sim(Tier::Engine, &program, &root, &args_10k);
    assert_steady_state_trace("engine-10000", &eng_10k, 10_000, 2, 0);
    assert_eq!(
        eng_64.ops, eng_10k.ops,
        "increasing sprite count from 64 to 10,000 must add ZERO GPU host transitions"
    );
    let parsed_10k: serde_json::Value = serde_json::from_str(eng_out.trim()).expect("10k json");
    assert_eq!(parsed_10k["sprites"], 10_000);
    assert_eq!(parsed_10k["instance_stride_bytes"], 16);
    assert_eq!(parsed_10k["pack_ns"].as_array().map(Vec::len), Some(1));
    assert_eq!(
        parsed_10k["encode_submit_ns"].as_array().map(Vec::len),
        Some(1)
    );
    assert_eq!(parsed_10k["gpu_sync_ns"].as_array().map(Vec::len), Some(1));

    assert_steady_frame_deltas(&program, &root, eng_10k.ops.len());
    assert_pipelined_bounded(&program, &root);
}
