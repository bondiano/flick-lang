//! Acceptance tests for `#2534`: unboxed small aggregates, non-escaping closure
//! scalar replacement, Perceus RC/DropReuse/Reuse, aliasing safety, and zero-leak teardown.

use std::process::Command;
use std::{env, fs, process};

use super::emit;
use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_rc_fixtures::build_recursive_rc_program;
use super::tests_unboxed_fixtures::build_unboxed_zero_alloc_program;

#[test]
fn unboxed_pair_option_step_and_direct_closure_emit_zero_heap_ops() {
    let program = build_unboxed_zero_alloc_program();
    let emitted = emit(
        &program,
        &[("Unbox".into(), "run_all".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        false,
    )
    .expect("emit unboxed program");

    assert!(
        emitted.runtime_usage.is_empty(),
        "pure unboxed ADT + non-escaping closure module must link zero runtime slices, got {:?}",
        emitted.runtime_usage
    );
    assert!(
        !emitted.llvm_ir.contains("flick_rc_alloc"),
        "expected zero heap allocations in IR:\n{}",
        emitted.llvm_ir
    );
    assert!(
        !emitted.llvm_ir.contains("flick_rc_retain")
            && !emitted.llvm_ir.contains("flick_rc_release"),
        "expected zero RC calls in pure unboxed IR"
    );
    assert!(
        emitted.llvm_ir.contains("@__flick_sroa_cl_"),
        "expected non-escaping closure to be scalar-replaced"
    );
    assert!(
        emitted.llvm_ir.contains("%flick_agg_"),
        "expected named unboxed aggregate types"
    );

    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }

    let tmp = env::temp_dir().join(format!("flick-native-unbox-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    let ll = tmp.join("unbox.ll");
    let bc = tmp.join("unbox.bc");
    let obj = tmp.join("unbox.o");
    let driver = tmp.join("driver.c");
    let exe = tmp.join("unbox.bin");
    fs::write(&ll, &emitted.llvm_ir).expect("write ll");
    // Expected: adt_closure(100000)=47579 + pair(3+4=7) + imm(7+5=12) + some(10) + none(20) = 47628.
    fs::write(
        &driver,
        "#include <stdint.h>\n\
         extern int32_t run_all(int32_t);\n\
         int main(void) {\n\
           return run_all(100000) == 47628 ? 0 : 1;\n\
         }\n",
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
    // Notice: links ZERO runtime C files!
    assert!(
        Command::new("clang")
            .env("NIX_HARDENING_ENABLE", "")
            .args([
                "-std=c99",
                "-O2",
                obj.to_str().expect("p"),
                driver.to_str().expect("p"),
                "-o",
                exe.to_str().expect("p"),
            ])
            .status()
            .expect("clang")
            .success()
    );
    assert!(Command::new(&exe).status().expect("run").success());
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end compile, link, and execution check for DropReuse and zero-leak stats"
)]
fn recursive_adt_drop_reuse_aliasing_and_escaping_closure_free_to_zero() {
    let program = build_recursive_rc_program();

    let emitted = emit(
        &program,
        &[("RcTest".into(), "check_rc".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        false,
    )
    .expect("emit rc test");

    assert!(
        emitted.llvm_ir.contains("@flick_rc_drop_reuse"),
        "expected Perceus DropReuse in recursive ADT bump:\n{}",
        emitted.llvm_ir
    );
    assert!(
        emitted.llvm_ir.contains("@flick_rc_reuse"),
        "expected Perceus Reuse in recursive ADT bump"
    );

    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }

    let tmp = env::temp_dir().join(format!("flick-native-rctest-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("runtime/include")).expect("mkdir inc");
    fs::create_dir_all(tmp.join("runtime/src")).expect("mkdir src");
    for (rel, text) in emitted.runtime_usage.selected_files() {
        fs::write(tmp.join(rel), text).expect("write rt");
    }
    let ll = tmp.join("rctest.ll");
    let bc = tmp.join("rctest.bc");
    let obj = tmp.join("rctest.o");
    let driver = tmp.join("driver.c");
    let exe = tmp.join("rctest.bin");
    fs::write(&ll, &emitted.llvm_ir).expect("write ll");
    // Expected for k=4: u(21) + shared(10) + bumped(20) + f(4)(9) + f(1)(6) = 66.
    // Also asserts: stats.reuses >= 1 (unique bump reused in-place) AND live_allocations == 0!
    fs::write(
        &driver,
        "#include <stdio.h>\n\
         #include <stdint.h>\n\
         #include \"flick_native.h\"\n\
         extern int32_t check_rc(int32_t);\n\
         int main(void) {\n\
           flick_alloc_stats_reset();\n\
           int32_t r = check_rc(4);\n\
           flick_alloc_stats_t st = flick_alloc_stats();\n\
           if (r != 66) { fprintf(stderr, \"bad result: %d\\n\", r); return 1; }\n\
           if (st.reuses < 1) { fprintf(stderr, \"expected >= 1 reuse, got %llu\\n\", (unsigned long long)st.reuses); return 2; }\n\
           if (st.live_allocations != 0) { fprintf(stderr, \"leaked %llu allocs\\n\", (unsigned long long)st.live_allocations); return 3; }\n\
           return 0;\n\
         }\n",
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
    assert!(
        Command::new("clang")
            .env("NIX_HARDENING_ENABLE", "")
            .args([
                "-std=c99",
                "-O2",
                &format!("-I{}", tmp.join("runtime/include").display()),
                obj.to_str().expect("p"),
                tmp.join("runtime/src/rc.c").to_str().expect("p"),
                tmp.join("runtime/src/string_utf16.c").to_str().expect("p"),
                driver.to_str().expect("p"),
                "-o",
                exe.to_str().expect("p"),
            ])
            .status()
            .expect("clang")
            .success()
    );
    let out = Command::new(&exe).output().expect("run");
    assert!(
        out.status.success(),
        "rctest failed ({:?}): {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&tmp);
}
