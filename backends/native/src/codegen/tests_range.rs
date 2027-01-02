//! Acceptance tests for `#2535`: bounded `Int` loop invariant proofs, single-guard
//! `urem` + justified `nsw`/`nuw` specialization, exhaustive 65,521-seed verification
//! on both `linux-x86_64` and `wasm32`, and mutation-refusal checks.

use std::process::Command;
use std::{env, fs, process, slice};

use flick_ir::{
    Arith, BinOp, ExprKind, Handled, Handler, HostExport, Lit, Num, OpArm, OpClass, Stage, Stmt,
};

use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_fixtures::{
    app, bin, bool_ty, build_scalar_suite_program, expr, fun_ty, int_lit, int_ty, local,
    make_module, make_program, param, s, value_item,
};
use super::{EmitOptions, emit_with_options};

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "verifies IR guard/fallback and exhausts all 65,521 seeds + edges on both native and wasm32"
)]
fn bounded_int_loop_exhausts_all_65521_seeds_edges_and_long_runs_native_and_wasm32() {
    let program = build_scalar_suite_program();
    let roots = vec![("Suite".into(), "score".into())];

    let opt_mod = emit_with_options(
        &program,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit range-opt=true");
    let plain_mod = emit_with_options(
        &program,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, false),
    )
    .expect("emit range-opt=false");

    // 1. IR structure verification: single entry guard, fast urem + justified no-wrap, reachable signed fallback.
    assert_eq!(
        opt_mod.llvm_ir.matches("icmp ult i32").count(),
        1,
        "expected exactly one entry guard `icmp ult i32 ..., 65521`:\n{}",
        opt_mod.llvm_ir
    );
    assert!(
        opt_mod.llvm_ir.contains("icmp ult i32") && opt_mod.llvm_ir.contains(", 65521"),
        "expected entry guard against 65521"
    );
    assert!(
        opt_mod.llvm_ir.contains("while.fast.cond") && opt_mod.llvm_ir.contains("while.slow.cond"),
        "expected both fast loop and reachable signed fallback loop"
    );
    assert!(
        opt_mod.llvm_ir.contains("urem i32"),
        "expected proven urem in fast loop"
    );
    assert!(
        opt_mod.llvm_ir.contains("mul nuw nsw i32")
            && opt_mod.llvm_ir.contains("add nuw nsw i32")
            && opt_mod.llvm_ir.contains("sub nuw nsw i32"),
        "expected individually justified nuw nsw flags in fast loop"
    );
    assert!(
        opt_mod.llvm_ir.contains("srem i32"),
        "expected reachable signed fallback loop with srem"
    );

    assert!(
        !plain_mod.llvm_ir.contains("urem i32") && !plain_mod.llvm_ir.contains("while.fast.cond"),
        "range_opt=false must emit pure signed baseline without urem or fast loop"
    );

    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }

    let tmp = env::temp_dir().join(format!("flick-native-range-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");

    // Rename exported symbol in plain_mod to `score_plain` so one driver tests both side-by-side.
    let plain_ir = plain_mod.llvm_ir.replace("@score(", "@score_plain(");
    let ll_opt = tmp.join("opt.ll");
    let ll_plain = tmp.join("plain.ll");
    let bc_opt = tmp.join("opt.bc");
    let bc_plain = tmp.join("plain.bc");
    let obj_opt = tmp.join("opt.o");
    let obj_plain = tmp.join("plain.o");
    let driver = tmp.join("driver.c");
    let exe = tmp.join("range.bin");
    fs::write(&ll_opt, &opt_mod.llvm_ir).expect("write opt.ll");
    fs::write(&ll_plain, &plain_ir).expect("write plain.ll");

    fs::write(
        &driver,
        r#"#include <stdint.h>
#include <stdio.h>
#include <limits.h>

extern int32_t score(int32_t n, int32_t seed);
extern int32_t score_plain(int32_t n, int32_t seed);

static int32_t ref_score(int32_t n, int32_t seed) {
  uint32_t x = (uint32_t)seed;
  for (int32_t i = 0; i < n; ++i) {
    int32_t sx = (int32_t)((x * 173u) + 13849u);
    int32_t rem = sx % 65521;
    uint32_t next = rem < 16384 ? ((uint32_t)rem + 23u) : ((uint32_t)rem - 7u);
    x = next;
  }
  return (int32_t)x;
}

static int check_case(int32_t n, int32_t seed) {
  int32_t want = ref_score(n, seed);
  int32_t got_opt = score(n, seed);
  int32_t got_plain = score_plain(n, seed);
  if (got_opt != want || got_plain != want) {
    fprintf(stderr, "MISMATCH n=%d seed=%d: want=%d opt=%d plain=%d\n",
      n, seed, want, got_opt, got_plain);
    return 1;
  }
  return 0;
}

int main(void) {
  /* 1. Exhaust ALL 65,521 in-range seeds for 1 step and 3 steps. */
  for (int32_t seed = 0; seed < 65521; ++seed) {
    if (check_case(1, seed) != 0) return 1;
    if (check_case(3, seed) != 0) return 2;
  }
  /* 2. Zero iterations, negative, boundary 65521, signed limits, overflowing intermediates. */
  const int32_t edges[] = {
    INT32_MIN, INT32_MIN + 1, -200000000, -100000, -65522, -65521, -65520,
    -16384, -23, -7, -1, 0, 1, 16383, 16384, 65520, 65521, 65522,
    12413290, 100000000, 200000000, INT32_MAX - 1, INT32_MAX
  };
  const size_t n_edges = sizeof(edges) / sizeof(edges[0]);
  for (size_t i = 0; i < n_edges; ++i) {
    if (check_case(0, edges[i]) != 0) return 3;
    if (check_case(1, edges[i]) != 0) return 4;
    if (check_case(16, edges[i]) != 0) return 5;
  }
  /* 3. Long multi-step runs (including canonical 1,048,576 -> 15158). */
  if (score(1048576, 12345) != 15158) return 6;
  if (check_case(1048576, 12345) != 0) return 7;
  if (check_case(10000, -12345) != 0) return 8;
  if (check_case(10000, 65521) != 0) return 9;
  if (check_case(10000, INT32_MIN) != 0) return 10;
  if (check_case(10000, INT32_MAX) != 0) return 11;
  return 0;
}
"#,
    )
    .expect("write driver");

    for (ll, bc, obj) in [
        (&ll_opt, &bc_opt, &obj_opt),
        (&ll_plain, &bc_plain, &obj_plain),
    ] {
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
    }

    assert!(
        Command::new("clang")
            .env("NIX_HARDENING_ENABLE", "")
            .args([
                "-std=c99",
                "-O2",
                obj_opt.to_str().expect("p"),
                obj_plain.to_str().expect("p"),
                driver.to_str().expect("p"),
                "-o",
                exe.to_str().expect("p"),
            ])
            .status()
            .expect("clang")
            .success()
    );
    assert!(Command::new(&exe).status().expect("run native").success());

    // 4. Freestanding core wasm32 cross-check of all 65,521 seeds + edges + long runs via Node V8.
    let w_mod = emit_with_options(
        &program,
        None,
        &roots,
        TargetProfile::wasm32(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit wasm32 range-opt");
    assert!(w_mod.llvm_ir.contains("urem i32"));
    let w_ll = tmp.join("w.ll");
    let w_bc = tmp.join("w.bc");
    let w_obj = tmp.join("w.o");
    let w_wasm = tmp.join("w.wasm");
    fs::write(&w_ll, &w_mod.llvm_ir).expect("write w.ll");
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
    assert!(
        Command::new("wasm-ld")
            .args([
                "--no-entry",
                "--export=score",
                "--gc-sections",
                w_obj.to_str().expect("p"),
                "-o",
                w_wasm.to_str().expect("p"),
            ])
            .status()
            .expect("wasm-ld")
            .success()
    );

    if Command::new("node").arg("--version").output().is_ok() {
        let js_check = r#"
const fs = require("node:fs");
const mod = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
if (WebAssembly.Module.imports(mod).length !== 0) process.exit(10);
const { score } = new WebAssembly.Instance(mod).exports;
function refScore(n, seed) {
  let x = seed | 0;
  for (let i = 0; i < n; i++) {
    const sx = (Math.imul(x, 173) + 13849) | 0;
    const rem = (sx % 65521) | 0;
    x = rem < 16384 ? ((rem + 23) | 0) : ((rem - 7) | 0);
  }
  return x | 0;
}
for (let s = 0; s < 65521; s++) {
  if (score(1, s) !== refScore(1, s)) process.exit(1);
}
for (const s of [-2147483648, -200000000, -65521, -1, 0, 65520, 65521, 12413290, 2147483647]) {
  for (const n of [0, 1, 16]) {
    if (score(n, s) !== refScore(n, s)) process.exit(2);
  }
}
if (score(1048576, 12345) !== 15158) process.exit(3);
if (score(10000, -12345) !== refScore(10000, -12345)) process.exit(4);
"#;
        let out = Command::new("node")
            .args(["-e", js_check, w_wasm.to_str().expect("w")])
            .output()
            .expect("node wasm32 check");
        assert!(
            out.status.success(),
            "wasm32 exhaustive range check failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn mutated_recurrences_refuse_range_specialization_and_keep_signed_srem() {
    for (label, mul_k, dynamic_div, break_branch) in [
        ("broken-induction", 173, false, true),
        ("overflowing-mul", 40000, false, false),
        ("unknown-sign-divisor", 173, true, false),
    ] {
        let prog = build_mutated_probe(mul_k, dynamic_div, break_branch);
        let emitted = emit_with_options(
            &prog,
            None,
            &[("Mut".into(), "score".into())],
            TargetProfile::linux_x86_64(),
            &SourceIndex::default(),
            EmitOptions::new(false, true),
        )
        .expect("emit mutated probe");
        assert!(
            !emitted.llvm_ir.contains("urem i32"),
            "{label}: mutated recurrence MUST refuse urem specialization:\n{}",
            emitted.llvm_ir
        );
        assert!(
            !emitted.llvm_ir.contains("while.fast.cond"),
            "{label}: mutated recurrence MUST NOT duplicate loop"
        );
        assert!(
            emitted.llvm_ir.contains("srem i32"),
            "{label}: mutated recurrence must retain safe signed srem"
        );
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "constructs parameterized mutated recurrence IR fixtures for refusal tests"
)]
fn build_mutated_probe(mul_k: i32, dynamic_div: bool, break_branch: bool) -> flick_ir::Program {
    let i = int_ty();
    let b = bool_ty();
    let fn_ty = fun_ty(&[i.clone(), i.clone(), i.clone()], i.clone());
    let divisor = if dynamic_div {
        local("d", i.clone())
    } else {
        int_lit(65521)
    };
    let step_arg = bin(
        BinOp::Arith(Arith::Rem, Num::Int),
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            bin(
                BinOp::Arith(Arith::Mul, Num::Int),
                expr(ExprKind::Var("x".into()), i.clone()),
                int_lit(mul_k),
                i.clone(),
            ),
            int_lit(13849),
            i.clone(),
        ),
        divisor,
        i.clone(),
    );
    let perf = app(
        expr(
            ExprKind::Perform {
                effect: "Mut.Policy".into(),
                op: "adjust".into(),
                stages: vec![Stage::Runtime],
            },
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        step_arg,
        i.clone(),
    );
    let loop_body = expr(
        ExprKind::Block(
            vec![
                flick_ir::Stmt::Assign("x".into(), perf),
                flick_ir::Stmt::Assign(
                    "i".into(),
                    bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        expr(ExprKind::Var("i".into()), i.clone()),
                        int_lit(1),
                        i.clone(),
                    ),
                ),
            ],
            Box::new(expr(ExprKind::Lit(Lit::Unit), i.clone())),
        ),
        i.clone(),
    );
    let try_body = expr(
        ExprKind::Block(
            vec![
                Stmt::var("i".into(), Some(i.clone()), int_lit(0)),
                Stmt::var("x".into(), Some(i.clone()), local("seed", i.clone())),
                Stmt::Expr(expr(
                    ExprKind::Loop {
                        condition: Box::new(bin(
                            BinOp::Lt,
                            expr(ExprKind::Var("i".into()), i.clone()),
                            local("n", i.clone()),
                            b.clone(),
                        )),
                        body: Box::new(loop_body),
                    },
                    i.clone(),
                )),
            ],
            Box::new(expr(ExprKind::Var("x".into()), i.clone())),
        ),
        i.clone(),
    );
    let then_op = if break_branch {
        bin(
            BinOp::Arith(Arith::Sub, Num::Int),
            local("v", i.clone()),
            int_lit(23),
            i.clone(),
        )
    } else {
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            local("v", i.clone()),
            int_lit(23),
            i.clone(),
        )
    };
    let else_op = bin(
        BinOp::Arith(Arith::Sub, Num::Int),
        local("v", i.clone()),
        int_lit(7),
        i.clone(),
    );
    let resume_arg = expr(
        ExprKind::If(
            Box::new(bin(BinOp::Lt, local("v", i.clone()), int_lit(16384), b)),
            Box::new(then_op),
            Box::new(else_op),
        ),
        i.clone(),
    );
    let k_ty = fun_ty(slice::from_ref(&i), i.clone());
    let arm_fn = expr(
        ExprKind::Lambda {
            params: vec![param("v", i.clone()), param("resume", k_ty.clone())],
            body: Box::new(app(local("resume", k_ty.clone()), resume_arg, i.clone())),
        },
        fun_ty(&[i.clone(), k_ty], i.clone()),
    );
    let item = value_item(
        "score",
        fn_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![
                    param("n", i.clone()),
                    param("seed", i.clone()),
                    param("d", i.clone()),
                ],
                body: Box::new(expr(
                    ExprKind::Handle(Box::new(Handler {
                        effects: vec![Handled {
                            record: false,
                            effect: "Mut.Policy".into(),
                            operations: vec![OpArm {
                                name: "adjust".into(),
                                class: OpClass::Control,
                                dicts: 0,
                                arity: 1,
                                covers: true,
                                function: arm_fn,
                            }],
                        }],
                        body: try_body,
                        ret: None,
                        errors: Vec::new(),
                    })),
                    i,
                )),
            },
            fn_ty,
        ),
    );
    make_program(vec![make_module(
        "Mut",
        vec![item],
        Vec::new(),
        vec![HostExport {
            name: "score".into(),
            export_name: "score".into(),
            span: s(),
        }],
    )])
}
