//! End-to-end LLVM native acceptance tests and measurement harness for bounded
//! edit-token transient collection sessions (`#2563`).

use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;
use std::{env, fs, process};

use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_transients_fixtures::build_transient_program;
use super::tests_transients_safety::build_declined_safety_program;
use super::{EmitOptions, EmittedModule, emit_with_options};

fn compile_and_run_native(emitted: &EmittedModule, tag: &str, c_driver: &str) -> Option<String> {
    if Command::new("opt").arg("--version").output().is_err() {
        return None;
    }
    let tmp = env::temp_dir().join(format!("flick-native-transients-{tag}-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");

    let mut c_files: Vec<PathBuf> = Vec::new();
    for (rel, body) in emitted.runtime_usage.selected_files() {
        let dest = tmp.join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).expect("mkdir rt");
        }
        fs::write(&dest, body).expect("write rt");
        if dest.extension().is_some_and(|ext| ext == "c") {
            c_files.push(dest);
        }
    }

    let ll = tmp.join("mod.ll");
    let bc = tmp.join("mod.bc");
    let obj = tmp.join("mod.o");
    let driver = tmp.join("driver.c");
    let exe = tmp.join("run.bin");
    fs::write(&ll, &emitted.llvm_ir).expect("write ll");
    fs::write(&driver, c_driver).expect("write driver");

    let opt_out = Command::new("opt")
        .args([
            "-passes=verify,default<O2>",
            ll.to_str().expect("p"),
            "-o",
            bc.to_str().expect("p"),
        ])
        .output()
        .expect("opt");
    assert!(
        opt_out.status.success(),
        "opt verify failed for {tag}:\n{}\nIR:\n{}",
        String::from_utf8_lossy(&opt_out.stderr),
        emitted.llvm_ir
    );

    let llc_out = Command::new("llc")
        .args([
            "-mtriple=x86_64-unknown-linux-gnu",
            "-relocation-model=pic",
            "-filetype=obj",
            "-O2",
            bc.to_str().expect("p"),
            "-o",
            obj.to_str().expect("p"),
        ])
        .output()
        .expect("llc");
    assert!(
        llc_out.status.success(),
        "llc failed for {tag}: {}",
        String::from_utf8_lossy(&llc_out.stderr)
    );

    let mut cc = Command::new("clang");
    cc.env("NIX_HARDENING_ENABLE", "").args(["-std=c99", "-O2"]);
    if tmp.join("runtime/include").exists() {
        cc.arg(format!("-I{}", tmp.join("runtime/include").display()));
    }
    cc.arg(obj.to_str().expect("p"));
    for rt_c in &c_files {
        cc.arg(rt_c.to_str().expect("p"));
    }
    cc.args([driver.to_str().expect("p"), "-o", exe.to_str().expect("p")]);
    let cc_out = cc.output().expect("clang");
    assert!(
        cc_out.status.success(),
        "clang link failed for {tag}: {}",
        String::from_utf8_lossy(&cc_out.stderr)
    );

    let run_out = Command::new(&exe).output().expect("run");
    assert!(
        run_out.status.success(),
        "binary failed for {tag}: stdout={} stderr={}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&run_out.stdout).into_owned();
    let _ = fs::remove_dir_all(&tmp);
    Some(stdout)
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end compile, execute, and stats verification across on/off builds"
)]
fn native_transient_sessions_execute_with_zero_leaks_and_fewer_allocations() {
    let prog = build_transient_program();
    let roots = [
        ("App".to_owned(), "bench_map".to_owned()),
        ("App".to_owned(), "bench_all_colls".to_owned()),
    ];
    let emitted_on = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_transients(true),
    )
    .expect("emit with transients");
    let emitted_off = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_transients(false),
    )
    .expect("emit without transients");

    assert!(emitted_on.runtime_usage.has_collections());
    assert!(
        emitted_on.transient_stats.total_sessions() >= 4,
        "expected >=4 materialized sessions across HashMap/HashSet/Trie/HashRing: {:?}",
        emitted_on.transient_stats
    );
    assert_eq!(emitted_off.transient_stats.total_sessions(), 0);
    assert!(
        emitted_on
            .llvm_ir
            .contains("call ptr @flick_hamt_begin_transient")
    );
    assert!(
        emitted_on
            .llvm_ir
            .contains("call ptr @flick_trie_begin_transient")
    );
    assert!(
        emitted_on
            .llvm_ir
            .contains("call ptr @flick_hashring_begin_transient")
    );
    assert!(
        !emitted_off
            .llvm_ir
            .contains("call ptr @flick_hamt_begin_transient")
    );
    assert!(
        !emitted_off
            .llvm_ir
            .contains("call ptr @flick_trie_begin_transient")
    );
    assert!(
        !emitted_off
            .llvm_ir
            .contains("call ptr @flick_hashring_begin_transient")
    );

    let driver = r#"
#include <stdio.h>
#include <stdint.h>
#include "flick_native.h"
extern int32_t bench_map(int32_t n);
extern int32_t bench_all_colls(int32_t n);
int main(void) {
    flick_coll_stats_reset();
    int32_t r1 = bench_map(2000);
    int32_t r2 = bench_all_colls(500);
    flick_coll_stats_t st = flick_coll_stats();
    uint64_t live = flick_alloc_stats().live_allocations;
    printf("%d %d %llu %llu %llu %llu %llu %llu\n",
        r1, r2,
        (unsigned long long)st.sessions_entered,
        (unsigned long long)st.in_place_edits,
        (unsigned long long)st.copied_nodes,
        (unsigned long long)st.bytes_allocated,
        (unsigned long long)st.live_nodes,
        (unsigned long long)live);
    if (r1 != 30 + 9999 + 1800) return 10;
    if (r2 != 499 + 2 + 20 + 1) return 11;
    if (st.live_nodes != 0u || live != 0u) return 12;
    return 0;
}
"#;

    let Some(out_on) = compile_and_run_native(&emitted_on, "on", driver) else {
        return;
    };
    let out_off = compile_and_run_native(&emitted_off, "off", driver).expect("run off");
    let parse_nums = |s: &str| -> Vec<u64> {
        s.split_whitespace()
            .map(|tok| tok.parse::<u64>().expect("num"))
            .collect()
    };
    let on = parse_nums(&out_on);
    let off = parse_nums(&out_off);
    assert_eq!(on[0], off[0], "bench_map parity mismatch");
    assert_eq!(on[1], off[1], "bench_all_colls parity mismatch");
    assert!(
        on[2] >= 5,
        "expected >=5 transient sessions entered: {on:?}"
    );
    assert_eq!(
        off[2], 0,
        "persistent baseline must enter 0 sessions: {off:?}"
    );
    assert!(
        on[3] > on[4] * 4,
        "expected far more in-place edits than copied nodes: on={on:?}"
    );
    assert!(
        on[5] * 3 < off[5],
        "expected >3x byte allocation drop with transients: on_bytes={}, off_bytes={}",
        on[5],
        off[5]
    );
    assert_eq!(on[6], 0, "zero leaked collection nodes");
    assert_eq!(on[7], 0, "zero leaked RC allocations");
}

#[test]
fn native_declined_closure_and_record_alias_preserve_immutability_and_zero_leaks() {
    let prog = build_declined_safety_program();
    let roots = [("Safety".to_owned(), "check_alias".to_owned())];
    let emitted = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_transients(true),
    )
    .expect("emit safety program");

    assert_eq!(
        emitted.transient_stats.total_sessions(),
        0,
        "aliased/captured chain must not enter a transient session: {:?}",
        emitted.transient_stats
    );
    assert!(
        emitted.transient_stats.declined_stored + emitted.transient_stats.declined_captured >= 1,
        "expected stored/captured decline reason: {:?}",
        emitted.transient_stats
    );

    let driver = r#"
#include <stdio.h>
#include <stdint.h>
#include "flick_native.h"
extern int32_t check_alias(int32_t u);
int main(void) {
    flick_coll_stats_reset();
    int32_t r = check_alias(0);
    flick_coll_stats_t st = flick_coll_stats();
    uint64_t live = flick_alloc_stats().live_allocations;
    if (r != 10 + 10 + 99) return 20;
    if (st.sessions_entered != 0u) return 21;
    if (st.live_nodes != 0u || live != 0u) return 22;
    return 0;
}
"#;
    let _ = compile_and_run_native(&emitted, "safety", driver);
}

#[test]
#[ignore = "opt-in measurement harness for docs/backends/transients.md"]
fn measure_native_transients_before_after() {
    let prog = build_transient_program();
    let roots = [
        ("App".to_owned(), "bench_map".to_owned()),
        ("App".to_owned(), "bench_all_colls".to_owned()),
    ];
    let t0 = Instant::now();
    let emitted_on = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_transients(true),
    )
    .expect("emit on");
    let emit_on_us = t0.elapsed().as_micros();

    let t1 = Instant::now();
    let emitted_off = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_transients(false),
    )
    .expect("emit off");
    let emit_off_us = t1.elapsed().as_micros();

    let driver = r#"
#define _POSIX_C_SOURCE 199309L
#include <stdio.h>
#include <stdint.h>
#include <time.h>
#include "flick_native.h"
extern int32_t bench_map(int32_t n);
extern int32_t bench_all_colls(int32_t n);
int main(void) {
    flick_coll_stats_reset();
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    int32_t acc = 0;
    for (int rep = 0; rep < 5; ++rep) {
        acc += bench_map(10000);
        acc += bench_all_colls(2000);
    }
    clock_gettime(CLOCK_MONOTONIC, &b);
    double ms = ((double)(b.tv_sec - a.tv_sec) * 1e3) + ((double)(b.tv_nsec - a.tv_nsec) * 1e-6);
    flick_coll_stats_t cs = flick_coll_stats();
    flick_alloc_stats_t as = flick_alloc_stats();
    printf("acc=%d ms=%.3f sessions=%llu inplace=%llu copied=%llu coll_bytes=%llu peak_allocs=%llu live_allocs=%llu live_nodes=%llu\n",
        acc, ms,
        (unsigned long long)cs.sessions_entered,
        (unsigned long long)cs.in_place_edits,
        (unsigned long long)cs.copied_nodes,
        (unsigned long long)cs.bytes_allocated,
        (unsigned long long)as.peak_live_allocations,
        (unsigned long long)as.live_allocations,
        (unsigned long long)cs.live_nodes);
    return 0;
}
"#;
    let out_on = compile_and_run_native(&emitted_on, "meas-on", driver).expect("meas on");
    let out_off = compile_and_run_native(&emitted_off, "meas-off", driver).expect("meas off");
    println!(
        "LLVM emit_us: on={emit_on_us} off={emit_off_us} stats={:?}",
        emitted_on.transient_stats
    );
    println!("LLVM ON : {}", out_on.trim());
    println!("LLVM OFF: {}", out_off.trim());
}
