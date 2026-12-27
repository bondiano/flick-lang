//! Acceptance tests for `#2560` bounded closure-family defunctionalization on LLVM native.

use std::path::PathBuf;
use std::process::Command;
use std::{env, fs, process, slice};

use flick_backend_support::specialize::defunc::{DefuncSkipReason, DispatchStrategy};
use flick_ir::{Arith, BinOp, ExprKind, Num, Pat, Stmt};

use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_defunc_fixtures::{
    build_factory_worker_program, build_fallback_program, build_mixed_capture_branch_program,
};
use super::tests_fixtures::{
    app, bin, expr, fun_ty, int_ty, local, make_module, make_program, param, value_item,
};
use super::{EmitOptions, EmittedModule, emit_with_options};

fn has_closure_alloc(ir: &str) -> bool {
    ir.lines().any(|line| {
        line.contains("@flick_rc_alloc(") && (line.contains("i16 3,") || line.contains("i16 3)"))
    })
}

fn has_indirect_call(ir: &str) -> bool {
    ir.lines().any(|line| {
        let trimmed = line.trim();
        let Some(after_call) = trimmed.split("call ").nth(1) else {
            return false;
        };
        let Some(callee_part) = after_call.split('(').next() else {
            return false;
        };
        callee_part.contains(" %") && !callee_part.contains('@')
    })
}

fn compile_and_run_native(emitted: &EmittedModule, tag: &str, c_driver: &str) {
    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }
    let tmp = env::temp_dir().join(format!("flick-native-defunc-{tag}-{}", process::id()));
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
        "native run failed for {tag} ({:?}): {}",
        run_out.status,
        String::from_utf8_lossy(&run_out.stderr)
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn single_callee_stays_on_direct_sroa_path() {
    let i = int_ty();
    let closure_ty = fun_ty(slice::from_ref(&i), i.clone());
    let single_ty = fun_ty(&[i.clone(), i.clone()], i.clone());
    let item = value_item(
        "single",
        single_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("k", i.clone()), param("x", i.clone())],
                body: Box::new(expr(
                    ExprKind::Block(
                        vec![Stmt::let_typed(
                            Pat::Bind("f".into()),
                            vec![("f".into(), closure_ty.clone())],
                            expr(
                                ExprKind::Lambda {
                                    params: vec![param("y", i.clone())],
                                    body: Box::new(bin(
                                        BinOp::Arith(Arith::Add, Num::Int),
                                        local("y", i.clone()),
                                        local("k", i.clone()),
                                        i.clone(),
                                    )),
                                },
                                closure_ty.clone(),
                            ),
                        )],
                        Box::new(app(
                            local("f", closure_ty),
                            local("x", i.clone()),
                            i.clone(),
                        )),
                    ),
                    i,
                )),
            },
            single_ty,
        ),
    );
    let program = make_program(vec![make_module(
        "Single",
        vec![item],
        Vec::new(),
        Vec::new(),
    )]);
    let emitted = emit_with_options(
        &program,
        None,
        &[("Single".into(), "single".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit single");

    assert_eq!(emitted.defunc_report.admitted_sites, 0);
    assert_eq!(
        emitted
            .defunc_report
            .skipped
            .get(&DefuncSkipReason::SingleCalleeDirect),
        Some(&1)
    );
    assert!(emitted.llvm_ir.contains("@__flick_sroa_cl_"));
    assert!(!emitted.llvm_ir.contains("flick_rc_alloc"));
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "verifies baseline vs DispatchOutsideLoop vs TagSwitch IR and native execution"
)]
fn two_way_branch_mixed_capture_eliminates_closures_and_runs_natively() {
    let program = build_mixed_capture_branch_program();
    let roots = vec![("Defunc".into(), "run_branch".into())];

    let baseline = emit_with_options(
        &program,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_defunc(false),
    )
    .expect("emit baseline");
    assert!(
        has_closure_alloc(&baseline.llvm_ir),
        "baseline without defunc must allocate TAG_CLOSURE:\n{}",
        baseline.llvm_ir
    );
    assert!(
        has_indirect_call(&baseline.llvm_ir),
        "baseline without defunc must emit indirect call"
    );

    let driver = r#"#include <stdio.h>
#include <stdint.h>
#include <stdbool.h>
#include "flick_native.h"
extern int32_t run_branch(bool, int32_t, int32_t);
int main(void) {
  flick_alloc_stats_reset();
  int32_t r0 = run_branch(false, 3, 1000);
  flick_alloc_stats_t s0 = flick_alloc_stats();
  if (r0 != 1002000) { fprintf(stderr, "r0=%d\n", r0); return 1; }
  if (s0.allocations != 0 || s0.live_allocations != 0) {
    fprintf(stderr, "s0 alloc=%llu live=%llu\n", (unsigned long long)s0.allocations, (unsigned long long)s0.live_allocations);
    return 2;
  }

  flick_alloc_stats_reset();
  int32_t r1 = run_branch(true, 3, 1000);
  flick_alloc_stats_t s1 = flick_alloc_stats();
  if (r1 != 503500) { fprintf(stderr, "r1=%d\n", r1); return 3; }
  if (s1.allocations != 1 || s1.live_allocations != 0) {
    fprintf(stderr, "s1 alloc=%llu live=%llu\n", (unsigned long long)s1.allocations, (unsigned long long)s1.live_allocations);
    return 4;
  }

  flick_alloc_stats_reset();
  int32_t r2 = run_branch(false, 5, 100);
  flick_alloc_stats_t s2 = flick_alloc_stats();
  if (r2 != 10400 || s2.allocations != 0 || s2.live_allocations != 0) {
    fprintf(stderr, "r2=%d alloc=%llu live=%llu\n", r2, (unsigned long long)s2.allocations, (unsigned long long)s2.live_allocations);
    return 5;
  }
  return 0;
}
"#;

    let hoisted = emit_with_options(
        &program,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit hoisted");
    assert_eq!(hoisted.defunc_report.admitted_sites, 1);
    assert_eq!(hoisted.defunc_report.eliminated_closures, 2);
    assert_eq!(hoisted.defunc_report.eliminated_indirect_calls, 1);
    assert_eq!(
        hoisted.defunc_report.sites[0].strategy_used,
        Some(DispatchStrategy::DispatchOutsideLoop)
    );
    assert!(
        !has_closure_alloc(&hoisted.llvm_ir),
        "hoisted defunc must eliminate TAG_CLOSURE:\n{}",
        hoisted.llvm_ir
    );
    assert!(
        !has_indirect_call(&hoisted.llvm_ir),
        "hoisted defunc must eliminate indirect calls:\n{}",
        hoisted.llvm_ir
    );
    compile_and_run_native(&hoisted, "hoist", driver);

    let tagged = emit_with_options(
        &program,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_defunc_strategy(DispatchStrategy::TagSwitch),
    )
    .expect("emit tag switch");
    assert_eq!(tagged.defunc_report.admitted_sites, 1);
    assert_eq!(
        tagged.defunc_report.sites[0].strategy_used,
        Some(DispatchStrategy::TagSwitch)
    );
    assert!(
        tagged.llvm_ir.contains("%flick_agg_"),
        "tag switch must pack (tag, capture) into an unboxed aggregate:\n{}",
        tagged.llvm_ir
    );
    assert!(
        !has_closure_alloc(&tagged.llvm_ir),
        "tag switch must eliminate TAG_CLOSURE:\n{}",
        tagged.llvm_ir
    );
    assert!(
        !has_indirect_call(&tagged.llvm_ir),
        "tag switch must eliminate indirect calls:\n{}",
        tagged.llvm_ir
    );
    compile_and_run_native(&tagged, "tagswitch", driver);
}

#[test]
fn factory_helper_and_recursive_worker_emit_zero_alloc_tail_loop() {
    let program = build_factory_worker_program();
    let emitted = emit_with_options(
        &program,
        None,
        &[("FoldMod".into(), "run_fold".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit fold");
    assert_eq!(emitted.defunc_report.admitted_sites, 1);
    assert!(emitted.runtime_usage.is_empty());
    assert!(!emitted.llvm_ir.contains("flick_rc_alloc"));
    assert!(!has_indirect_call(&emitted.llvm_ir));

    let driver = r#"#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
extern int32_t run_fold(bool, int32_t, int32_t);
int main(void) {
  int32_t a = run_fold(true, 7, 10000);
  int32_t b = run_fold(false, 7, 10000);
  if (a != 50075000 || b != 100010000) {
    fprintf(stderr, "a=%d b=%d\n", a, b);
    return 1;
  }
  return 0;
}
"#;
    compile_and_run_native(&emitted, "fold", driver);
}

#[test]
fn declined_escaping_opaque_partial_and_effectful_closures_preserve_semantics() {
    let program = build_fallback_program();
    let emitted = emit_with_options(
        &program,
        None,
        &[
            ("Fallback".into(), "call_esc".into()),
            ("Fallback".into(), "call_opq".into()),
            ("Fallback".into(), "call_part".into()),
            ("Fallback".into(), "eff_branch".into()),
        ],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit fallback");

    assert_eq!(emitted.defunc_report.admitted_sites, 1);
    let has_skip = |sym_sub: &str, bind: &str, reason: DefuncSkipReason| {
        emitted.defunc_report.sites.iter().any(|s| {
            s.enclosing.as_str().contains(sym_sub)
                && s.binding == bind
                && s.skip_reason == Some(reason)
        })
    };
    assert!(has_skip("make_esc", "f", DefuncSkipReason::EscapingValue));
    assert!(has_skip("apply_opq", "f", DefuncSkipReason::OpaqueCallee));
    assert!(has_skip(
        "eff_branch",
        "f",
        DefuncSkipReason::EffectfulOrSuspending
    ));
    assert!(
        emitted.defunc_report.sites.iter().any(|s| {
            s.enclosing.as_str().contains("call_part") && s.binding == "f" && s.admitted
        })
    );

    let driver = r#"#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include "flick_native.h"
extern int32_t call_esc(bool, int32_t, int32_t);
extern int32_t call_opq(bool, int32_t);
extern int32_t call_part(bool, int32_t);
extern int32_t eff_branch(bool, int32_t);
int main(void) {
  flick_alloc_stats_reset();
  flick_cont_stats_reset();
  if (call_esc(true, 7, 5) != 12) { fprintf(stderr, "esc true\n"); return 1; }
  if (call_esc(false, 7, 5) != 15) { fprintf(stderr, "esc false\n"); return 2; }
  if (call_opq(true, 4) != 7) { fprintf(stderr, "opq true\n"); return 3; }
  if (call_opq(false, 4) != 24) { fprintf(stderr, "opq false\n"); return 4; }
  if (call_part(true, 6) != 17) { fprintf(stderr, "part true\n"); return 5; }
  if (call_part(false, 6) != 18) { fprintf(stderr, "part false\n"); return 6; }
  if (eff_branch(true, 9) != 111) { fprintf(stderr, "eff true\n"); return 7; }
  if (eff_branch(false, 9) != 16) { fprintf(stderr, "eff false\n"); return 8; }
  flick_alloc_stats_t rc = flick_alloc_stats();
  flick_cont_stats_t cs = flick_cont_stats();
  if (rc.live_allocations != 0 || cs.live_frames != 0) {
    fprintf(stderr, "leaked rc=%llu frames=%llu\n", (unsigned long long)rc.live_allocations, (unsigned long long)cs.live_frames);
    return 9;
  }
  return 0;
}
"#;
    compile_and_run_native(&emitted, "fallback", driver);
}

#[test]
#[ignore = "opt-in measurement harness for docs/backends/defunctionalization.md"]
fn measure_native_defunc_before_after() {
    use std::time::Instant;
    let prog_b = build_mixed_capture_branch_program();
    let roots_b = vec![("Defunc".into(), "run_branch".into())];
    for (name, opts) in [
        ("baseline", EmitOptions::new(false, true).with_defunc(false)),
        ("dispatch_hoist", EmitOptions::new(false, true)),
        (
            "tag_switch",
            EmitOptions::new(false, true).with_defunc_strategy(DispatchStrategy::TagSwitch),
        ),
    ] {
        let t0 = Instant::now();
        let em = emit_with_options(
            &prog_b,
            None,
            &roots_b,
            TargetProfile::linux_x86_64(),
            &SourceIndex::default(),
            opts,
        )
        .expect("emit");
        let emit_us = t0.elapsed().as_micros();
        let cl_allocs = em
            .llvm_ir
            .lines()
            .filter(|l| {
                l.contains("@flick_rc_alloc(") && (l.contains("i16 3,") || l.contains("i16 3)"))
            })
            .count();
        let ind_calls = em
            .llvm_ir
            .lines()
            .filter(|l| {
                l.trim()
                    .split("call ")
                    .nth(1)
                    .and_then(|s| s.split('(').next())
                    .is_some_and(|c| c.contains(" %") && !c.contains('@'))
            })
            .count();
        eprintln!(
            "NATIVE run_branch [{name}]: ir_bytes={} ir_lines={} closure_alloc_sites={} indirect_call_sites={} growth_nodes={} emit_us={emit_us}",
            em.llvm_ir.len(),
            em.llvm_ir.lines().count(),
            cl_allocs,
            ind_calls,
            em.defunc_report.code_growth_nodes
        );
    }

    let prog_f = build_factory_worker_program();
    let roots_f = vec![("FoldMod".into(), "run_fold".into())];
    for (name, enabled) in [("baseline", false), ("defunc", true)] {
        let t0 = Instant::now();
        let em = emit_with_options(
            &prog_f,
            None,
            &roots_f,
            TargetProfile::linux_x86_64(),
            &SourceIndex::default(),
            EmitOptions::new(false, true).with_defunc(enabled),
        )
        .expect("emit");
        let emit_us = t0.elapsed().as_micros();
        eprintln!(
            "NATIVE run_fold [{name}]: ir_bytes={} ir_lines={} runtime_empty={} closure_alloc={} indirect_call={} growth_nodes={} emit_us={emit_us}",
            em.llvm_ir.len(),
            em.llvm_ir.lines().count(),
            em.runtime_usage.is_empty(),
            has_closure_alloc(&em.llvm_ir),
            has_indirect_call(&em.llvm_ir),
            em.defunc_report.code_growth_nodes
        );
    }
}
