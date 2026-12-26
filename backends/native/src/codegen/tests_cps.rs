//! Acceptance tests for `#2532` selective CPS and compact one-shot continuation frames
//! across both `linux-x86_64` and freestanding core `wasm32`.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs, process};

use crate::runtime_assets::RuntimeUsage;

use super::emit;
use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_cps_abort::build_abort_and_chain_program;
use super::tests_cps_fixtures::{build_dead_vs_live_program, build_suspend_pressure_program};

fn materialize_runtime(dir: &Path, usage: RuntimeUsage) -> Vec<PathBuf> {
    let mut c_files = Vec::new();
    for (rel, body) in usage.selected_files() {
        let dest = dir.join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).expect("mkdir rt");
        }
        fs::write(&dest, body).expect("write rt");
        if dest.extension().is_some_and(|e| e == "c") {
            c_files.push(dest);
        }
    }
    c_files
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end native and freestanding wasm32 compilation + execution check for #2532"
)]
fn suspend_pressure_sync_fast_path_and_return_clause_execute_native_and_wasm32() {
    let program = build_suspend_pressure_program();
    let roots = vec![
        ("CpsTest".into(), "run".into()),
        ("CpsTest".into(), "fast_sync".into()),
        ("CpsTest".into(), "ret_clause".into()),
    ];

    let emitted = emit(
        &program,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        false,
    )
    .expect("emit native cps");
    assert!(emitted.runtime_usage.has_effects());
    assert!(emitted.llvm_ir.contains("@flick_cps_frame_drive"));

    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }

    let tmp = env::temp_dir().join(format!("flick-native-cps-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    let ll = tmp.join("cps.ll");
    let bc = tmp.join("cps.bc");
    let obj = tmp.join("cps.o");
    let driver = tmp.join("driver.c");
    let exe = tmp.join("cps.bin");
    fs::write(&ll, &emitted.llvm_ir).expect("write ll");
    let rt_srcs = materialize_runtime(&tmp, emitted.runtime_usage);

    fs::write(
        &driver,
        r#"#include "flick_native.h"
#include <stdio.h>
#include <stdint.h>

extern int32_t run(int32_t);
extern int32_t fast_sync(int32_t);
extern int32_t ret_clause(int32_t);

int main(void) {
  /* 1. Zero-allocation synchronous fast path */
  flick_cont_stats_reset();
  if (fast_sync(0) != 42) { fprintf(stderr, "fast_sync(0) failed\n"); return 1; }
  flick_cont_stats_t s0 = flick_cont_stats();
  if (s0.frames_allocated != 0 || s0.frames_reused != 0 || s0.live_frames != 0) {
    fprintf(stderr, "expected 0 frames on sync fast path, got alloc=%llu reuse=%llu live=%llu\n",
      (unsigned long long)s0.frames_allocated,
      (unsigned long long)s0.frames_reused,
      (unsigned long long)s0.live_frames);
    return 2;
  }

  /* 2. Non-tail resume on branch + return clause */
  if (fast_sync(1) != 12) { fprintf(stderr, "fast_sync(1) failed\n"); return 3; }
  if (ret_clause(5) != 61) { fprintf(stderr, "ret_clause(5) failed\n"); return 4; }

  /* 3. suspend_pressure (4096 iterations -> 32762) with bounded pool reuse & 0 leaks */
  flick_cont_pool_drain();
  flick_cont_stats_reset();
  flick_alloc_stats_reset();
  int32_t got = run(4096);
  if (got != 32762) { fprintf(stderr, "run(4096)=%d != 32762\n", got); return 5; }
  flick_cont_stats_t s1 = flick_cont_stats();
  flick_alloc_stats_t rc = flick_alloc_stats();
  if (s1.live_frames != 0 || s1.frames_reused < 4000 || s1.pooled_bytes > FLICK_CONT_POOL_DEFAULT_MAX_BYTES) {
    fprintf(stderr, "pool stats bad: alloc=%llu reuse=%llu live=%llu bytes=%llu\n",
      (unsigned long long)s1.frames_allocated,
      (unsigned long long)s1.frames_reused,
      (unsigned long long)s1.live_frames,
      (unsigned long long)s1.pooled_bytes);
    return 6;
  }
  if (rc.live_allocations != 0) {
    fprintf(stderr, "rc leak: %llu\n", (unsigned long long)rc.live_allocations);
    return 7;
  }
  return 0;
}
"#,
    )
    .expect("write driver");

    assert!(
        Command::new("opt")
            .args([
                "-passes=verify,default<O2>",
                ll.to_str().expect("p"),
                "-o",
                bc.to_str().expect("p"),
            ])
            .status()
            .expect("opt")
            .success()
    );
    assert!(
        Command::new("llc")
            .args([
                "-mtriple=x86_64-unknown-linux-gnu",
                "-relocation-model=pic",
                "-filetype=obj",
                "-O2",
                bc.to_str().expect("p"),
                "-o",
                obj.to_str().expect("p"),
            ])
            .status()
            .expect("llc")
            .success()
    );
    let mut clang = Command::new("clang");
    clang
        .env("NIX_HARDENING_ENABLE", "")
        .arg("-std=c99")
        .arg("-O2")
        .arg("-I")
        .arg(tmp.join("runtime/include"))
        .arg(&obj)
        .arg(&driver);
    for src in &rt_srcs {
        clang.arg(src);
    }
    clang.arg("-o").arg(&exe);
    assert!(clang.status().expect("clang").success());
    assert!(Command::new(&exe).status().expect("run").success());

    // 4. Freestanding core wasm32 build & execution via wasmtime (0 imports!).
    let w_emitted = emit(
        &program,
        &roots,
        TargetProfile::wasm32(),
        &SourceIndex::default(),
        false,
    )
    .expect("emit wasm32 cps");
    let w_ll = tmp.join("cps_w.ll");
    let w_bc = tmp.join("cps_w.bc");
    let w_obj = tmp.join("cps_w.o");
    let w_wasm = tmp.join("cps.wasm");
    fs::write(&w_ll, &w_emitted.llvm_ir).expect("write w_ll");

    assert!(
        Command::new("opt")
            .args([
                "-passes=verify,default<O2>",
                w_ll.to_str().expect("p"),
                "-o",
                w_bc.to_str().expect("p"),
            ])
            .status()
            .expect("opt w")
            .success()
    );
    assert!(
        Command::new("llc")
            .args([
                "-mtriple=wasm32-unknown-unknown",
                "-filetype=obj",
                "-O2",
                w_bc.to_str().expect("p"),
                "-o",
                w_obj.to_str().expect("p"),
            ])
            .status()
            .expect("llc w")
            .success()
    );

    let mut wasm_objs = vec![w_obj];
    for (idx, src) in rt_srcs.iter().enumerate() {
        let rt_o = tmp.join(format!("rt_w_{idx}.o"));
        assert!(
            Command::new("clang")
                .env("NIX_HARDENING_ENABLE", "")
                .args([
                    "--target=wasm32-unknown-unknown",
                    "-std=c99",
                    "-O2",
                    "-ffreestanding",
                    "-fno-builtin",
                    "-Wno-unused-command-line-argument",
                    "-I",
                    tmp.join("runtime/include").to_str().expect("inc"),
                    "-c",
                    src.to_str().expect("src"),
                    "-o",
                    rt_o.to_str().expect("o"),
                ])
                .status()
                .expect("clang wasm rt")
                .success()
        );
        wasm_objs.push(rt_o);
    }

    let mut ld = Command::new("wasm-ld");
    ld.args([
        "--no-entry",
        "--export=run",
        "--export=fast_sync",
        "--export=ret_clause",
        "--gc-sections",
    ]);
    for o in &wasm_objs {
        ld.arg(o);
    }
    ld.arg("-o").arg(&w_wasm);
    assert!(ld.status().expect("wasm-ld").success());

    if let Ok(out) = Command::new("wasmtime")
        .args([
            "run",
            "--invoke",
            "run",
            w_wasm.to_str().expect("w"),
            "4096",
        ])
        .output()
    {
        assert!(
            out.status.success(),
            "wasmtime failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "32762");
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn dead_locals_excluded_from_continuation_frame_slots() {
    let dead_prog = build_dead_vs_live_program(false);
    let live_prog = build_dead_vs_live_program(true);
    let roots = vec![("FrameSize".into(), "work".into())];

    let dead_ir = emit(
        &dead_prog,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        false,
    )
    .expect("emit dead")
    .llvm_ir;
    let live_ir = emit(
        &live_prog,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        false,
    )
    .expect("emit live")
    .llvm_ir;

    let dead_slots = max_cont_live_slots(&dead_ir);
    let live_slots = max_cont_live_slots(&live_ir);
    assert_eq!(
        dead_slots, 0,
        "dead locals must NOT enter continuation frame slots (got {dead_slots}):\n{dead_ir}"
    );
    assert_eq!(
        live_slots, 6,
        "6 live locals across suspension must occupy exactly 6 slots (got {live_slots})"
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end recursive continuation chain and abort LIFO cleanup check"
)]
fn recursive_chain_and_abort_cleanup_free_managed_slots_to_zero() {
    let program = build_abort_and_chain_program();
    let roots = vec![
        ("AbortTest".into(), "run_resume".into()),
        ("AbortTest".into(), "run_abort".into()),
    ];
    let emitted = emit(
        &program,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        false,
    )
    .expect("emit abort/chain");

    assert!(
        emitted.llvm_ir.contains("@__flick_cps_drop_"),
        "expected managed live slot drop helper in IR"
    );

    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }

    let tmp = env::temp_dir().join(format!("flick-native-cps-abort-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    let ll = tmp.join("abort.ll");
    let bc = tmp.join("abort.bc");
    let obj = tmp.join("abort.o");
    let driver = tmp.join("driver.c");
    let exe = tmp.join("abort.bin");
    fs::write(&ll, &emitted.llvm_ir).expect("write ll");
    let rt_srcs = materialize_runtime(&tmp, emitted.runtime_usage);

    // For d = 4:
    // walk(4) suspends at 4,3,2,1; each step resumes with 2*d and adds +1 outside resume,
    // plus node_val(n) = d: sum_{k=1..4} (2k + k + 1) = (3+1)+(6+1)+(9+1)+(12+1) = 34.
    // run_abort(4) aborts on first suspension -> 999, dropping live `n = Link(4, Leaf(4, "hi"))`!
    fs::write(
        &driver,
        r#"#include "flick_native.h"
#include <stdio.h>
#include <stdint.h>

extern int32_t run_resume(int32_t);
extern int32_t run_abort(int32_t);

int main(void) {
  flick_cont_pool_drain();
  flick_cont_stats_reset();
  flick_alloc_stats_reset();

  int32_t r1 = run_resume(4);
  if (r1 != 34) { fprintf(stderr, "run_resume(4)=%d != 34\n", r1); return 1; }
  flick_alloc_stats_t rc1 = flick_alloc_stats();
  flick_cont_stats_t cs1 = flick_cont_stats();
  if (rc1.live_allocations != 0 || cs1.live_frames != 0) {
    fprintf(stderr, "resume leak: rc=%llu frames=%llu\n",
      (unsigned long long)rc1.live_allocations, (unsigned long long)cs1.live_frames);
    return 2;
  }

  flick_alloc_stats_reset();
  flick_cont_stats_reset();
  int32_t r2 = run_abort(4);
  if (r2 != 999) { fprintf(stderr, "run_abort(4)=%d != 999\n", r2); return 3; }
  flick_alloc_stats_t rc2 = flick_alloc_stats();
  flick_cont_stats_t cs2 = flick_cont_stats();
  if (rc2.allocations == 0 || rc2.live_allocations != 0 || cs2.live_frames != 0) {
    fprintf(stderr, "abort leak: allocs=%llu rc_live=%llu frames=%llu\n",
      (unsigned long long)rc2.allocations,
      (unsigned long long)rc2.live_allocations,
      (unsigned long long)cs2.live_frames);
    return 4;
  }
  return 0;
}
"#,
    )
    .expect("write driver");

    assert!(
        Command::new("opt")
            .args([
                "-passes=verify,default<O2>",
                ll.to_str().expect("p"),
                "-o",
                bc.to_str().expect("p"),
            ])
            .status()
            .expect("opt")
            .success()
    );
    assert!(
        Command::new("llc")
            .args([
                "-mtriple=x86_64-unknown-linux-gnu",
                "-relocation-model=pic",
                "-filetype=obj",
                "-O2",
                bc.to_str().expect("p"),
                "-o",
                obj.to_str().expect("p"),
            ])
            .status()
            .expect("llc")
            .success()
    );
    let mut clang = Command::new("clang");
    clang
        .env("NIX_HARDENING_ENABLE", "")
        .arg("-std=c99")
        .arg("-O2")
        .arg("-I")
        .arg(tmp.join("runtime/include"))
        .arg(&obj)
        .arg(&driver);
    for src in &rt_srcs {
        clang.arg(src);
    }
    clang.arg("-o").arg(&exe);
    assert!(clang.status().expect("clang").success());
    assert!(Command::new(&exe).status().expect("run").success());
    let _ = fs::remove_dir_all(&tmp);
}

fn max_cont_live_slots(ir: &str) -> u32 {
    let mut max_slots = 0u32;
    for line in ir.lines() {
        if let Some(idx) = line.find("@flick_cps_frame_alloc(") {
            let args = &line[idx..];
            let parts: Vec<&str> = args.split(',').collect();
            if parts.len() >= 3
                && let Some(num) = parts[2].trim().strip_prefix("i32 ")
                && let Ok(n) = num.trim().parse::<u32>()
            {
                max_slots = max_slots.max(n);
            }
        }
    }
    max_slots
}
