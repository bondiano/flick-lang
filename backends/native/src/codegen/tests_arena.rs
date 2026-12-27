//! Acceptance tests and A/B benchmark harness for `#2564` bounded auto-arenas
//! on LLVM native (`x86_64-unknown-linux-gnu`) and freestanding `wasm32`.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs, process};

use crate::runtime_assets::RuntimeUsage;

use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_arena_fixtures::{build_pure_scalar_program, build_request_parser_program};
use super::{EmitOptions, EmittedModule, emit_with_options};

fn compile_and_run_native(emitted: &EmittedModule, tag: &str, c_driver: &str) -> String {
    if Command::new("opt").arg("--version").output().is_err() {
        return String::new();
    }
    let tmp = env::temp_dir().join(format!("flick-native-arena-{tag}-{}", process::id()));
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
        "clang failed for {tag}: {}",
        String::from_utf8_lossy(&cc_out.stderr)
    );

    let run_out = Command::new(&exe).output().expect("run");
    assert!(
        run_out.status.success(),
        "native run failed for {tag} ({:?}):\nstdout: {}\nstderr: {}",
        run_out.status,
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&run_out.stdout).into_owned();
    let _ = fs::remove_dir_all(&tmp);
    stdout
}

#[test]
fn pure_scalar_module_links_zero_arena_runtime() {
    let prog = build_pure_scalar_program();
    let em = emit_with_options(
        &prog,
        None,
        &[("ScalarOnly".into(), "scalar_add".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_auto_arenas(true),
    )
    .expect("emit scalar");
    assert!(!em.runtime_usage.has_arena());
    assert!(em.runtime_usage.is_empty());
    assert_eq!(em.arena_report.admitted_functions, 0);
    assert_eq!(em.arena_report.fast_skipped_functions, 1);
    assert!(!em.llvm_ir.contains("flick_bump_arena"));
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "verifies A/B native execution across batch loop, slice promotion, mixed finalizers, and spike recovery"
)]
fn request_parser_loop_slice_promotion_mixed_finalizer_and_spike_recovery_execute_natively() {
    let prog = build_request_parser_program();
    let roots = vec![
        ("Parse".into(), "parse_batch".into()),
        ("Parse".into(), "parse_extract_token".into()),
        ("Parse".into(), "parse_mixed_child".into()),
        ("Parse".into(), "parse_with_spike".into()),
    ];

    let off = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_auto_arenas(false),
    )
    .expect("emit off");
    assert!(!off.runtime_usage.has_arena());
    assert!(!off.llvm_ir.contains("flick_bump_arena"));

    let on = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_auto_arenas(true),
    )
    .expect("emit on");
    assert!(on.runtime_usage.has_arena());
    assert!(on.arena_report.admitted_functions >= 4);
    assert!(on.arena_report.admitted_allocs >= 10);
    assert!(on.arena_report.mixed_finalizable_allocs >= 1);
    assert!(on.arena_report.slice_promotions >= 1);
    assert!(on.llvm_ir.contains("@flick_bump_arena_create"));
    assert!(on.llvm_ir.contains("@flick_bump_arena_reset"));
    assert!(on.llvm_ir.contains("@flick_bump_arena_destroy"));

    // Driver checks exact value parity AND verifies:
    // 1. parse_batch(200): auto-arenas -> 0 ordinary RC allocations, arena_resets >= 200, live == 0.
    // 2. parse_extract_token(9): returns "TOKEN_" on ordinary RC (1 live until released -> 0), arena live == 0.
    // 3. parse_mixed_child(caller_str): finalizers run deterministically, live_allocations == 0.
    // 4. parse_with_spike(40, 10): frees >= 1 oversized spike slab on reset, live_arena_bytes == 0.
    let driver_off = r#"#include <stdio.h>
#include <stdint.h>
#include "flick_native.h"
extern int32_t parse_batch(int32_t);
extern flick_utf16_t *parse_extract_token(int32_t);
extern int32_t parse_mixed_child(flick_utf16_t *);
extern int32_t parse_with_spike(int32_t, int32_t);
int main(void) {
  flick_alloc_stats_reset();
  int32_t b = parse_batch(200);
  flick_alloc_stats_t sb = flick_alloc_stats();
  if (sb.allocations < 1000 || sb.live_allocations != 0) {
    fprintf(stderr, "off batch alloc=%llu live=%llu\n", (unsigned long long)sb.allocations, (unsigned long long)sb.live_allocations);
    return 1;
  }
  flick_alloc_stats_reset();
  flick_utf16_t *tok = parse_extract_token(9);
  flick_utf16_t *exp = flick_utf16_from_ascii("TOKEN_", 6);
  if (!flick_utf16_eq(tok, exp)) { fprintf(stderr, "off token mismatch\n"); return 2; }
  flick_rc_release(&tok->header);
  flick_rc_release(&exp->header);
  if (flick_alloc_stats().live_allocations != 0) { fprintf(stderr, "off tok leak\n"); return 3; }

  flick_alloc_stats_reset();
  flick_utf16_t *tag = flick_utf16_from_ascii("caller-hdr", 10);
  int32_t m = parse_mixed_child(tag);
  if (flick_alloc_stats().live_allocations != 0) { fprintf(stderr, "off mixed leak\n"); return 4; }

  flick_alloc_stats_reset();
  int32_t sp = parse_with_spike(40, 10);
  if (flick_alloc_stats().live_allocations != 0) { fprintf(stderr, "off spike leak\n"); return 5; }
  printf("%d %d %d\n", b, m, sp);
  return 0;
}
"#;

    let driver_on = r#"#include <stdio.h>
#include <stdint.h>
#include "flick_native.h"
extern int32_t parse_batch(int32_t);
extern flick_utf16_t *parse_extract_token(int32_t);
extern int32_t parse_mixed_child(flick_utf16_t *);
extern int32_t parse_with_spike(int32_t, int32_t);
int main(void) {
  flick_alloc_stats_reset();
  flick_arena_stats_reset();
  int32_t b = parse_batch(200);
  flick_alloc_stats_t sb = flick_alloc_stats();
  flick_arena_stats_t ab = flick_arena_stats();
  if (sb.allocations != 0 || sb.live_allocations != 0) {
    fprintf(stderr, "on batch rc alloc=%llu live=%llu\n", (unsigned long long)sb.allocations, (unsigned long long)sb.live_allocations);
    return 1;
  }
  if (ab.arena_allocs < 1000 || ab.arena_resets < 200 || ab.live_arena_bytes != 0) {
    fprintf(stderr, "on batch arena allocs=%llu resets=%llu live=%llu\n", (unsigned long long)ab.arena_allocs, (unsigned long long)ab.arena_resets, (unsigned long long)ab.live_arena_bytes);
    return 2;
  }

  flick_alloc_stats_reset();
  flick_arena_stats_reset();
  flick_utf16_t *tok = parse_extract_token(9);
  flick_alloc_stats_t st = flick_alloc_stats();
  flick_arena_stats_t at = flick_arena_stats();
  if ((tok->header.flags & FLICK_FLAG_ARENA) != 0) { fprintf(stderr, "returned slice still arena-tagged\n"); return 3; }
  if (st.live_allocations != 1 || at.live_arena_bytes != 0 || at.arena_allocs < 4) {
    fprintf(stderr, "slice promotion bad rc_live=%llu arena_live=%llu arena_allocs=%llu\n",
      (unsigned long long)st.live_allocations, (unsigned long long)at.live_arena_bytes, (unsigned long long)at.arena_allocs);
    return 4;
  }
  flick_utf16_t *exp = flick_utf16_from_ascii("TOKEN_", 6);
  if (!flick_utf16_eq(tok, exp)) { fprintf(stderr, "on token mismatch\n"); return 5; }
  flick_rc_release(&tok->header);
  flick_rc_release(&exp->header);
  if (flick_alloc_stats().live_allocations != 0) { fprintf(stderr, "on tok leak\n"); return 6; }

  flick_alloc_stats_reset();
  flick_arena_stats_reset();
  flick_utf16_t *tag = flick_utf16_from_ascii("caller-hdr", 10);
  int32_t m = parse_mixed_child(tag);
  flick_alloc_stats_t sm = flick_alloc_stats();
  flick_arena_stats_t am = flick_arena_stats();
  if (sm.live_allocations != 0 || am.live_arena_bytes != 0 || am.finalizers_registered < 1 || am.finalizers_run != am.finalizers_registered) {
    fprintf(stderr, "mixed child rc_live=%llu arena_live=%llu fin_reg=%llu fin_run=%llu\n",
      (unsigned long long)sm.live_allocations, (unsigned long long)am.live_arena_bytes,
      (unsigned long long)am.finalizers_registered, (unsigned long long)am.finalizers_run);
    return 7;
  }

  flick_alloc_stats_reset();
  flick_arena_stats_reset();
  int32_t sp = parse_with_spike(40, 10);
  flick_alloc_stats_t ssp = flick_alloc_stats();
  flick_arena_stats_t asp = flick_arena_stats();
  if (ssp.live_allocations != 0 || asp.live_arena_bytes != 0 || asp.spike_slabs_freed < 1) {
    fprintf(stderr, "spike recovery rc_live=%llu arena_live=%llu spikes=%llu peak=%llu\n",
      (unsigned long long)ssp.live_allocations, (unsigned long long)asp.live_arena_bytes,
      (unsigned long long)asp.spike_slabs_freed, (unsigned long long)asp.peak_arena_bytes);
    return 8;
  }
  printf("%d %d %d\n", b, m, sp);
  return 0;
}
"#;

    let out_off = compile_and_run_native(&off, "parser_off", driver_off);
    let out_on = compile_and_run_native(&on, "parser_on", driver_on);
    if !out_off.is_empty() {
        assert_eq!(out_off, out_on, "A/B native output mismatch");
    }
}

fn compile_wasm_runtime_objs(usage: RuntimeUsage, tmp: &Path) -> Vec<PathBuf> {
    let mut objs = Vec::new();
    for (rel, body) in usage.selected_files() {
        let dest = tmp.join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).expect("mkdir rt");
        }
        fs::write(&dest, body).expect("write rt");
    }
    for (rel, _) in usage.selected_files() {
        if !Path::new(rel)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("c"))
            || rel.ends_with("/arena.c")
            || rel.ends_with("/effects.c")
        {
            continue;
        }
        let src = tmp.join(rel);
        let obj = tmp.join(format!("{}.o", rel.replace('/', "_")));
        let cc = Command::new("clang")
            .env("NIX_HARDENING_ENABLE", "")
            .args([
                "--target=wasm32-unknown-unknown",
                "-std=c99",
                "-ffreestanding",
                "-fno-builtin",
                "-O2",
                &format!("-I{}", tmp.join("runtime/include").display()),
                "-c",
                src.to_str().expect("p"),
                "-o",
                obj.to_str().expect("p"),
            ])
            .output()
            .expect("clang wasm");
        assert!(
            cc.status.success(),
            "wasm clang failed for {rel}: {}",
            String::from_utf8_lossy(&cc.stderr)
        );
        objs.push(obj);
    }
    objs
}

#[test]
fn request_parser_auto_arenas_link_freestanding_wasm32_with_zero_imports() {
    if Command::new("wasm-ld").arg("--version").output().is_err()
        || Command::new("opt").arg("--version").output().is_err()
    {
        return;
    }
    let prog = build_request_parser_program();
    let em = emit_with_options(
        &prog,
        None,
        &[("Parse".into(), "parse_batch".into())],
        TargetProfile::wasm32(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_auto_arenas(true),
    )
    .expect("emit wasm32");
    assert!(em.runtime_usage.has_arena());

    let tmp = env::temp_dir().join(format!("flick-wasm-arena-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    let mut objs = compile_wasm_runtime_objs(em.runtime_usage, &tmp);
    let ll = tmp.join("mod.ll");
    let bc = tmp.join("mod.bc");
    let mod_o = tmp.join("mod.o");
    let wasm = tmp.join("mod.wasm");
    fs::write(&ll, &em.llvm_ir).expect("write ll");
    assert!(
        Command::new("opt")
            .args([
                "-passes=verify,default<O2>",
                ll.to_str().expect("p"),
                "-o",
                bc.to_str().expect("p")
            ])
            .status()
            .expect("opt")
            .success()
    );
    assert!(
        Command::new("llc")
            .args([
                "-mtriple=wasm32-unknown-unknown",
                "-filetype=obj",
                "-O2",
                bc.to_str().expect("p"),
                "-o",
                mod_o.to_str().expect("p")
            ])
            .status()
            .expect("llc")
            .success()
    );
    objs.push(mod_o);
    let mut ld = Command::new("wasm-ld");
    ld.args(["--no-entry", "--export=parse_batch"]);
    for o in &objs {
        ld.arg(o);
    }
    ld.args(["-o", wasm.to_str().expect("p")]);
    let ld_out = ld.output().expect("wasm-ld");
    assert!(
        ld_out.status.success(),
        "wasm-ld failed: {}",
        String::from_utf8_lossy(&ld_out.stderr)
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
#[ignore = "opt-in A/B measurement harness for docs/backends/auto-arenas.md"]
fn measure_native_auto_arenas_before_after() {
    use std::time::Instant;
    let prog = build_request_parser_program();
    let roots = vec![
        ("Parse".into(), "parse_batch".into()),
        ("Parse".into(), "parse_extract_token".into()),
        ("Parse".into(), "parse_mixed_child".into()),
        ("Parse".into(), "parse_with_spike".into()),
    ];

    let bench_driver = |with_arena: bool| {
        let arena_block = if with_arena {
            r#"
  flick_arena_stats_t ast = flick_arena_stats();
  flick_arena_stats_reset();
  int32_t sp = parse_with_spike(200, 50);
  flick_arena_stats_t asp = flick_arena_stats();
  printf("arena_allocs=%llu arena_resets=%llu rc_skips=%llu peak_arena=%llu spike_freed=%llu spike_res=%d ",
    (unsigned long long)ast.arena_allocs, (unsigned long long)ast.arena_resets,
    (unsigned long long)ast.rc_ops_skipped, (unsigned long long)ast.peak_arena_bytes,
    (unsigned long long)asp.spike_slabs_freed, sp);
"#
        } else {
            r#"
  int32_t sp = parse_with_spike(200, 50);
  printf("arena_allocs=0 arena_resets=0 rc_skips=0 peak_arena=0 spike_freed=0 spike_res=%d ", sp);
"#
        };
        format!(
            r#"#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdint.h>
#include <time.h>
#include <sys/resource.h>
#include "flick_native.h"
extern int32_t parse_batch(int32_t);
extern int32_t parse_with_spike(int32_t, int32_t);
static uint64_t now_ns(void) {{
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}}
int main(void) {{
  flick_alloc_stats_reset();
  {reset_arena}
  uint64_t t0 = now_ns();
  int32_t total = parse_batch(50000);
  uint64_t dt_us = (now_ns() - t0) / 1000ull;
  flick_alloc_stats_t rc = flick_alloc_stats();
  struct rusage ru;
  getrusage(RUSAGE_SELF, &ru);
  {arena_block}
  printf("result=%d wall_us=%llu rc_allocs=%llu rc_live=%llu peak_rc_bytes=%llu peak_rss_kb=%ld\n",
    total, (unsigned long long)dt_us, (unsigned long long)rc.allocations,
    (unsigned long long)rc.live_allocations, (unsigned long long)rc.peak_live_bytes, ru.ru_maxrss);
  return 0;
}}
"#,
            reset_arena = if with_arena {
                "flick_arena_stats_reset();"
            } else {
                ""
            },
            arena_block = arena_block,
        )
    };

    for (label, enabled) in [("disabled", false), ("enabled", true)] {
        let t0 = Instant::now();
        let em = emit_with_options(
            &prog,
            None,
            &roots,
            TargetProfile::linux_x86_64(),
            &SourceIndex::default(),
            EmitOptions::new(false, true).with_auto_arenas(enabled),
        )
        .expect("emit");
        let emit_us = t0.elapsed().as_micros();
        let out = compile_and_run_native(&em, &format!("bench_{label}"), &bench_driver(enabled));
        eprintln!(
            "NATIVE_ARENA [{label}]: emit_us={emit_us} admitted_fns={} admitted_allocs={} omitted_rc={} slice_promos={} {out}",
            em.arena_report.admitted_functions,
            em.arena_report.admitted_allocs,
            em.arena_report.omitted_rc_ops,
            em.arena_report.slice_promotions,
        );
    }
}
