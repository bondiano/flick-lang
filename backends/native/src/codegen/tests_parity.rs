//! Regression tests for `flick/native` language parity:
//! - UTF-16 `String` ordering (`<`, `<=`, `>`, `>=`) and owned concatenation (`++`).
//! - Local recursive `let rec` + `Match` tail-loop elimination (`LoopLocal`, 200k iters).
//! - Embedded `BigInt` (`bigint.c` + `bigint_ops.c`) and flat-arena JSON / FLN C99 runtimes.

use std::path::Path;
use std::process::Command;
use std::{env, fs, process, slice};

use flick_ir::{Arith, Arm, BinOp, ExprKind, HostExport, Lit, Num, Pat, Stmt};

use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, int_lit, int_ty, local, make_module, make_program, param, s,
    str_ty, value_item,
};
use super::{EmitOptions, EmittedModule, emit_with_options};
use crate::runtime_assets::RuntimeUsage;

fn run_native_test(emitted: &EmittedModule, tag: &str, driver_c: &str) {
    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }
    let tmp = env::temp_dir().join(format!("flick-parity-{tag}-{}", process::id()));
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
    for (rel, _) in emitted.runtime_usage.selected_files() {
        if Path::new(rel).extension().is_some_and(|e| e == "c") {
            cc.arg(tmp.join(rel));
        }
    }
    cc.args(["-o", exe.to_str().expect("exe")]);
    assert!(cc.status().expect("clang").success());
    let out = Command::new(&exe).output().expect("run");
    assert!(
        out.status.success(),
        "{tag} failed: {:?}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn string_ordering_and_concat_execute_natively() {
    let i = int_ty();
    let b = bool_ty();
    let st = str_ty();
    let str_lit = |v: &str| expr(ExprKind::Lit(Lit::String(v.into())), st.clone());
    let b2i = |cond| {
        expr(
            ExprKind::If(Box::new(cond), Box::new(int_lit(1)), Box::new(int_lit(0))),
            i.clone(),
        )
    };
    let cat = bin(BinOp::Concat, str_lit("al"), str_lit("pha"), st.clone());
    let less_ok = b2i(bin(BinOp::Lt, str_lit("0"), str_lit("9"), b.clone()));
    let leq_ok = b2i(bin(BinOp::Le, str_lit("alpha"), cat, b.clone()));
    let greater_ok = b2i(bin(BinOp::Gt, str_lit("z"), str_lit("a"), b.clone()));
    let geq_ok = b2i(bin(BinOp::Ge, str_lit("a"), str_lit("b"), b.clone()));
    let sum1 = bin(
        BinOp::Arith(Arith::Add, Num::Int),
        less_ok,
        leq_ok,
        i.clone(),
    );
    let sum2 = bin(
        BinOp::Arith(Arith::Add, Num::Int),
        greater_ok,
        geq_ok,
        i.clone(),
    );
    let body = bin(BinOp::Arith(Arith::Add, Num::Int), sum1, sum2, i.clone());
    let f_ty = fun_ty(slice::from_ref(&i), i.clone());
    let f = expr(
        ExprKind::Lambda {
            params: vec![param("_u", i)],
            body: Box::new(body),
        },
        f_ty.clone(),
    );
    let module = make_module(
        "StrCmp",
        vec![value_item("check_cmp", f_ty, f)],
        Vec::new(),
        vec![HostExport {
            name: "check_cmp".into(),
            export_name: "check_cmp".into(),
            span: s(),
        }],
    );
    let prog = make_program(vec![module]);
    let roots = vec![("StrCmp".into(), "check_cmp".into())];
    let emitted = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit StrCmp");
    assert!(
        emitted.llvm_ir.contains("@flick_utf16_cmp"),
        "expected UTF-16 lexicographic compare call"
    );
    run_native_test(
        &emitted,
        "str-cmp",
        "#include <stdint.h>\n#include \"flick_native.h\"\nextern int32_t check_cmp(int32_t);\nint main(void) {\n  int32_t r = check_cmp(0);\n  return (r == 3 && flick_alloc_stats().live_allocations == 0) ? 0 : 1;\n}\n",
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "builds and executes LoopLocal Match TCO IR fixture"
)]
fn local_rec_match_tail_loop_runs_200k_iterations_constant_stack() {
    let i = int_ty();
    let go_ty = fun_ty(&[i.clone(), i.clone()], i.clone());
    let rec_call = app(
        app(
            local("go", go_ty.clone()),
            bin(
                BinOp::Arith(Arith::Sub, Num::Int),
                local("k", i.clone()),
                int_lit(1),
                i.clone(),
            ),
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            local("acc", i.clone()),
            int_lit(1),
            i.clone(),
        ),
        i.clone(),
    );
    let go_body = expr(
        ExprKind::Match(
            Box::new(local("k", i.clone())),
            vec![
                Arm {
                    pat: Pat::Lit(Lit::Int(0)),
                    guard: None,
                    body: local("acc", i.clone()),
                    binder_types: Vec::new(),
                },
                Arm {
                    pat: Pat::Wild,
                    guard: None,
                    body: rec_call,
                    binder_types: Vec::new(),
                },
            ],
        ),
        i.clone(),
    );
    let go_lam = expr(
        ExprKind::Lambda {
            params: vec![param("k", i.clone()), param("acc", i.clone())],
            body: Box::new(go_body),
        },
        go_ty.clone(),
    );
    let call_go = app(
        app(
            local("go", go_ty.clone()),
            local("n", i.clone()),
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        int_lit(0),
        i.clone(),
    );
    let outer_body = expr(
        ExprKind::Block(
            vec![Stmt::Fun {
                name: "go".into(),
                rec: true,
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: Some(go_ty),
                value: go_lam,
            }],
            Box::new(call_go),
        ),
        i.clone(),
    );
    let outer_ty = fun_ty(slice::from_ref(&i), i.clone());
    let outer = expr(
        ExprKind::Lambda {
            params: vec![param("n", i)],
            body: Box::new(outer_body),
        },
        outer_ty.clone(),
    );
    let module = make_module(
        "LoopLocal",
        vec![value_item("count_down", outer_ty, outer)],
        Vec::new(),
        vec![HostExport {
            name: "count_down".into(),
            export_name: "count_down".into(),
            span: s(),
        }],
    );
    let prog = make_program(vec![module]);
    let roots = vec![("LoopLocal".into(), "count_down".into())];
    let emitted = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit LoopLocal");
    assert!(
        emitted.llvm_ir.contains("sroa.loop."),
        "expected LoopLocal TCO header block in IR:\n{}",
        emitted.llvm_ir
    );
    run_native_test(
        &emitted,
        "loop-local",
        "#include <stdint.h>\nextern int32_t count_down(int32_t);\nint main(void) {\n  return count_down(200000) == 200000 ? 0 : 1;\n}\n",
    );
}

#[test]
fn bigint_and_json_fln_c99_runtimes_verify_knuth_div_and_parse_zero_leaks() {
    if Command::new("clang").arg("--version").output().is_err() {
        return;
    }
    let mut usage = RuntimeUsage::empty();
    usage.mark_bigint();
    usage.mark_json();
    let tmp = env::temp_dir().join(format!("flick-parity-c99-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    for (rel, body) in usage.selected_files() {
        let p = tmp.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("mkdir rt");
        }
        fs::write(p, body).expect("write rt");
    }
    let drv = tmp.join("driver.c");
    let exe = tmp.join("c99_check");
    let driver = r#"
#include <stdint.h>
#include <string.h>
#include "flick_native.h"
#include "flick_native_bigint.h"
#include "flick_native_json.h"

int main(void) {
    /* BigInt: (2^100 + 7) / (2^50 + 3) and remainder via Knuth D */
    flick_bigint_t *two = flick_bigint_from_i64(2);
    flick_bigint_t *e100 = flick_bigint_from_i64(100);
    flick_bigint_t *e50 = flick_bigint_from_i64(50);
    flick_bigint_t *seven = flick_bigint_from_i64(7);
    flick_bigint_t *three = flick_bigint_from_i64(3);
    flick_bigint_t *p100 = flick_bigint_pow(two, e100);
    flick_bigint_t *p50 = flick_bigint_pow(two, e50);
    flick_bigint_t *num = flick_bigint_add(p100, seven);
    flick_bigint_t *den = flick_bigint_add(p50, three);
    flick_bigint_t *q = flick_bigint_div(num, den);
    flick_bigint_t *r = flick_bigint_rem(num, den);
    flick_bigint_t *prod = flick_bigint_mul(q, den);
    flick_bigint_t *rebuilt = flick_bigint_add(prod, r);
    int bi_ok = flick_bigint_eq(num, rebuilt) && flick_bigint_cmp(r, den) < 0;
    flick_rc_release(&two->header);
    flick_rc_release(&e100->header);
    flick_rc_release(&e50->header);
    flick_rc_release(&seven->header);
    flick_rc_release(&three->header);
    flick_rc_release(&p100->header);
    flick_rc_release(&p50->header);
    flick_rc_release(&num->header);
    flick_rc_release(&den->header);
    flick_rc_release(&q->header);
    flick_rc_release(&r->header);
    flick_rc_release(&prod->header);
    flick_rc_release(&rebuilt->header);
    if (!bi_ok) return 2;

    /* JSON parse + object lookup */
    flick_utf16_t *js = flick_utf16_from_ascii("{\"id\":42,\"ok\":true}", 19u);
    flick_json_doc_t *doc = flick_json_parse(js, NULL);
    flick_rc_release(&js->header);
    if (doc == NULL) return 3;
    int32_t root = flick_json_root(doc);
    int32_t v0 = 0;
    int j_ok = flick_json_node_len(doc, root) == 2
        && flick_json_key_eq_ascii(doc, flick_json_obj_key(doc, root, 0), "id", 2)
        && flick_json_node_i32(doc, flick_json_obj_val(doc, root, 0), &v0)
        && v0 == 42;
    flick_rc_release(&doc->header);
    if (!j_ok) return 4;

    /* FLN parse + record lookup (canonical FLN uses `=` and `;`) */
    flick_utf16_t *fs = flick_utf16_from_ascii("{ id = 99; tag = Some \"hi\" }", 28u);
    flick_fln_doc_t *fdoc = flick_fln_parse(fs);
    flick_rc_release(&fs->header);
    if (fdoc == NULL) return 5;
    int32_t froot = flick_fln_root(fdoc);
    int f_ok = flick_fln_node_len(fdoc, froot) == 2
        && flick_fln_key_eq_ascii(fdoc, flick_fln_rec_key(fdoc, froot, 0), "id", 2)
        && flick_fln_node_i64(fdoc, flick_fln_rec_val(fdoc, froot, 0)) == 99;
    flick_rc_release(&fdoc->header);
    if (!f_ok) return 6;

    return flick_alloc_stats().live_allocations == 0 ? 0 : 7;
}
"#;
    fs::write(&drv, driver).expect("write driver");
    let mut cc = Command::new("clang");
    cc.args([
        "-O2",
        "-std=c99",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-I",
        tmp.join("runtime/include").to_str().expect("inc"),
        drv.to_str().expect("drv"),
    ]);
    for (rel, _) in usage.selected_files() {
        if Path::new(rel).extension().is_some_and(|e| e == "c") {
            cc.arg(tmp.join(rel));
        }
    }
    cc.args(["-o", exe.to_str().expect("exe")]);
    assert!(cc.status().expect("clang").success());
    let out = Command::new(&exe).output().expect("run");
    assert!(out.status.success(), "c99 check failed: {:?}", out.status);
    let _ = fs::remove_dir_all(&tmp);
}
