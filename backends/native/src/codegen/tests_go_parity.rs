//! Repeatable `#2540` regression checks verifying Go-parity codegen wins:
//! 1. Self-tail-recursive local control handler specialization (`@__flick_hspec_*`,
//!    zero CPS frame allocations, deep 50k-step execution).
//! 2. `List.initialize |> List.map |> List.fold_left` fusion with tuple-destructuring
//!    accumulator (zero heap allocations).
//! 3. POSIX parallel stream + typed error `try ... with` compilation, thread-safe RC
//!    fast-path emission, runtime execution with zero leaks, and `wasm32` refusal.

use std::path::Path;
use std::process::Command;
use std::{env, fs, process};

use flick_backend_support::opt::fuse_list::FusedLoopKind;

use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_go_parity_fixtures::{
    build_hspec_tail_control_program, build_list_init_tuple_fold_program,
    build_par_stream_and_error_program,
};
use super::{EmitOptions, EmittedModule, emit_with_options};

fn compile_and_run(emitted: &EmittedModule, tag: &str, driver_c: &str, pthread: bool) {
    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }
    let tmp = env::temp_dir().join(format!("flick-go-parity-{tag}-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    for (rel, body) in emitted.runtime_usage.selected_files() {
        let p = tmp.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("mkdir rt");
        }
        fs::write(p, body).expect("write rt");
    }
    let ll = tmp.join("mod.ll");
    let bc = tmp.join("mod.bc");
    let obj = tmp.join("mod.o");
    let drv = tmp.join("driver.c");
    let exe = tmp.join("app");
    fs::write(&ll, &emitted.llvm_ir).expect("write ll");
    fs::write(&drv, driver_c).expect("write driver");
    assert!(
        Command::new("opt")
            .args([
                "-passes=verify,default<O2>",
                ll.to_str().expect("ll"),
                "-o",
                bc.to_str().expect("bc"),
            ])
            .status()
            .expect("opt")
            .success()
    );
    assert!(
        Command::new("llc")
            .args([
                "-O2",
                "-relocation-model=pic",
                "-filetype=obj",
                bc.to_str().expect("bc"),
                "-o",
                obj.to_str().expect("obj"),
            ])
            .status()
            .expect("llc")
            .success()
    );
    let mut cc = Command::new("clang");
    cc.args([
        "-O2",
        "-std=c99",
        "-I",
        tmp.join("runtime/include").to_str().expect("inc"),
        drv.to_str().expect("drv"),
        obj.to_str().expect("obj"),
    ]);
    if pthread {
        cc.arg("-pthread");
    }
    for (rel, _) in emitted.runtime_usage.selected_files() {
        if Path::new(rel).extension().is_some_and(|e| e == "c") {
            cc.arg(tmp.join(rel));
        }
    }
    cc.args(["-o", exe.to_str().expect("exe")]);
    assert!(cc.status().expect("clang").success());
    let out = Command::new(&exe).output().expect("run");
    assert!(out.status.success(), "{tag} failed: {:?}", out.status);
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn self_tail_local_control_handler_specializes_without_cps_frames() {
    let prog = build_hspec_tail_control_program();
    let roots = vec![("GoParity".into(), "run_policy".into())];
    let emitted = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_fuse_pipelines(true),
    )
    .expect("emit hspec module");
    let hspec_pos = emitted
        .llvm_ir
        .find("define internal i32 @__flick_hspec_")
        .expect("expected specialized local control handler callee");
    let hspec_body = &emitted.llvm_ir[hspec_pos..];
    let hspec_end = hspec_body.find("\n}\n").unwrap_or(hspec_body.len());
    assert!(
        !hspec_body[..hspec_end].contains("flick_cps_frame"),
        "expected zero CPS frames in specialized callee:\n{}",
        &hspec_body[..hspec_end]
    );
    compile_and_run(
        &emitted,
        "hspec",
        "#include <stdint.h>\nextern int32_t run_policy(int32_t);\nint main(void) {\n  int32_t acc = 0;\n  for (int32_t n = 50000; n > 0; --n) acc = (acc + (n % 11) + 3) % 1000003;\n  return run_policy(50000) == acc + 7 ? 0 : 1;\n}\n",
        false,
    );
}

#[test]
fn list_initialize_tuple_fold_fuses_with_zero_allocations() {
    let prog = build_list_init_tuple_fold_program();
    let roots = vec![("FuseApp".into(), "sum_init".into())];
    let emitted = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_fuse_pipelines(true),
    )
    .expect("emit fused list init");
    assert!(
        emitted
            .fusion_report
            .loop_count(FusedLoopKind::ScalarIndexLoop)
            >= 1,
        "{:?}",
        emitted.fusion_report
    );
    assert!(!emitted.llvm_ir.contains("@flick_array_new"));
    compile_and_run(
        &emitted,
        "list-init",
        "#include <stdint.h>\nextern int32_t sum_init(int32_t);\nint main(void) {\n  int32_t n = 1000;\n  int32_t want = 3 * (n * (n + 1) / 2) + n;\n  return sum_init(n) == want ? 0 : 1;\n}\n",
        false,
    );
}

#[test]
fn posix_parallel_stream_executes_and_wasm32_refuses_cleanly() {
    let prog = build_par_stream_and_error_program();
    let roots = vec![("ParApp".into(), "run_par".into())];
    let emitted = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_fuse_pipelines(true),
    )
    .expect("emit posix par stream");
    assert!(emitted.runtime_usage.has_par_stream());
    assert!(emitted.llvm_ir.contains("@flick_par_stream_map_par"));
    assert!(emitted.llvm_ir.contains("tail call ptr @flick_rc_retain"));
    compile_and_run(
        &emitted,
        "par-stream",
        "#include <stdint.h>\n#include \"flick_native.h\"\nextern int32_t run_par(int32_t);\nint main(void) {\n  flick_alloc_stats_reset();\n  if (run_par(0) != 64 * 65) return 1;\n  if (run_par(5) != -5) return 2;\n  if (flick_alloc_stats().live_allocations != 0) return 3;\n  return 0;\n}\n",
        true,
    );

    let err = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::wasm32(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_fuse_pipelines(true),
    )
    .expect_err("freestanding wasm32 must refuse POSIX parallel stream");
    assert_eq!(err.code, "P012");
}
