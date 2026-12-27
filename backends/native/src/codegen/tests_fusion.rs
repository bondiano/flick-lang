//! End-to-end LLVM native tests for `#2561`: verifies that fused `Bytes`,
//! `OwnedArray`/`Slice`, `Seq`, and `List` pipelines compile cleanly through
//! `opt -passes=verify,default<O2> -> llc -O2 -> clang -O2`, execute with
//! zero leaks and zero per-element heap allocations (`flick_alloc_stats`),
//! honor `Each { stop }` early exit, and populate `EmittedModule::fusion_report`.

use std::path::Path;
use std::process::Command;
use std::{env, fs, process};

use flick_backend_support::opt::fuse_list::{FusedLoopKind, FusionSkipReason};

use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_fusion_fixtures::build_fusion_program;
use super::{EmitOptions, EmittedModule, emit_with_options};

const FUSION_TEST_DRIVER_C: &str = "\
#include <stdint.h>\n\
#include \"flick_native.h\"\n\
extern int32_t bytes_sum(int32_t);\n\
extern int32_t seq_pipeline(int32_t);\n\
extern int32_t owned_pipeline(int32_t);\n\
extern int32_t list_early_exit(int32_t);\n\
int main(void) {\n\
  flick_alloc_stats_reset();\n\
  if (seq_pipeline(10000) != 90) return 1;\n\
  flick_alloc_stats_t s = flick_alloc_stats();\n\
  if (s.allocations != 0 || s.live_allocations != 0) return 2;\n\
  flick_alloc_stats_reset();\n\
  int32_t b1 = bytes_sum(1);\n\
  flick_alloc_stats_t sb1 = flick_alloc_stats();\n\
  flick_alloc_stats_reset();\n\
  int32_t b2 = bytes_sum(1000);\n\
  flick_alloc_stats_t sb2 = flick_alloc_stats();\n\
  if (b1 != 788 || b2 != 788000) return 3;\n\
  if (sb1.live_allocations != 0 || sb2.live_allocations != 0) return 4;\n\
  if (sb2.allocations != sb1.allocations) return 5;\n\
  flick_alloc_stats_reset();\n\
  int32_t o1 = owned_pipeline(10);\n\
  flick_alloc_stats_t so1 = flick_alloc_stats();\n\
  flick_alloc_stats_reset();\n\
  int32_t o2 = owned_pipeline(1000);\n\
  flick_alloc_stats_t so2 = flick_alloc_stats();\n\
  if (o1 != 35 || o2 != 35) return 6;\n\
  if (so1.live_allocations != 0 || so2.live_allocations != 0) return 7;\n\
  if (so2.allocations != so1.allocations) return 8;\n\
  flick_alloc_stats_reset();\n\
  if (list_early_exit(4) != 6 || flick_alloc_stats().live_allocations != 0) return 9;\n\
  return 0;\n\
}\n";

#[test]
fn fused_bytes_owned_array_seq_and_early_exit_compile_and_execute_zero_allocs_per_elem() {
    let prog = build_fusion_program();
    let roots = vec![
        ("FusionApp".into(), "bytes_sum".into()),
        ("FusionApp".into(), "seq_pipeline".into()),
        ("FusionApp".into(), "owned_pipeline".into()),
        ("FusionApp".into(), "list_early_exit".into()),
    ];

    let emitted = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_fuse_pipelines(true),
    )
    .expect("emit fused native module");

    let rep = &emitted.fusion_report;
    assert_eq!(rep.loop_count(FusedLoopKind::BytesScalarLoop), 1, "{rep:?}");
    assert_eq!(rep.loop_count(FusedLoopKind::ScalarIndexLoop), 1, "{rep:?}");
    assert_eq!(
        rep.loop_count(FusedLoopKind::OwnedArrayScalarLoop),
        1,
        "{rep:?}"
    );
    assert_eq!(
        rep.loop_count(FusedLoopKind::CollectionEachLoop),
        1,
        "{rep:?}"
    );
    assert!(
        rep.reason_count(FusionSkipReason::IteratorCleanupProtocol) >= 1,
        "{rep:?}"
    );
    assert!(!emitted.llvm_ir.contains("call ptr @flick_bytes_to_list"));
    assert!(!emitted.llvm_ir.contains("call ptr @flick_owned_to_list"));

    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }
    compile_and_run_fusion_driver(&emitted);
}

fn compile_and_run_fusion_driver(emitted: &EmittedModule) {
    let tmp = env::temp_dir().join(format!("flick-native-fusion-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    for (rel, body) in emitted.runtime_usage.selected_files() {
        let p = tmp.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("mkdir rt");
        }
        fs::write(p, body).expect("write rt");
    }
    let ll = tmp.join("fusion.ll");
    let bc = tmp.join("fusion.bc");
    let obj = tmp.join("fusion.o");
    let driver = tmp.join("driver.c");
    let exe = tmp.join("fusion.bin");
    fs::write(&ll, &emitted.llvm_ir).expect("write ll");
    fs::write(&driver, FUSION_TEST_DRIVER_C).expect("write driver");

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
            .success(),
        "LLVM IR verify failed:\n{}",
        emitted.llvm_ir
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
    clang.env("NIX_HARDENING_ENABLE", "").args([
        "-std=c99",
        "-O2",
        &format!("-I{}", tmp.join("runtime/include").display()),
        obj.to_str().expect("p"),
    ]);
    for (rel, _) in emitted.runtime_usage.selected_files() {
        if Path::new(rel)
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("c"))
        {
            clang.arg(tmp.join(rel));
        }
    }
    clang.args([driver.to_str().expect("p"), "-o", exe.to_str().expect("p")]);
    assert!(clang.status().expect("clang").success());
    let run = Command::new(&exe).status().expect("run");
    assert!(run.success(), "fusion binary exited with {:?}", run.code());
    let _ = fs::remove_dir_all(&tmp);
}
