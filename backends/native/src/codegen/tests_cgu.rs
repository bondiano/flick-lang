//! Multi-CGU partitioning, SCC coalescing, incremental IR stability, debug
//! location preservation, and native + wasm32 clean-build parity tests (`#2556`).

use std::process::Command;
use std::{env, fs, process, slice};

use flick_ir::{Arith, BinOp, ExprKind, Num};

use super::cgu::CguMode;
use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, int_lit, int_ty, local, make_module, make_program, param,
    value_item,
};
use super::{EmitOptions, EmittedModule, emit_with_options};

fn global_call(module: &str, name: &str, arg: flick_ir::Expr) -> flick_ir::Expr {
    let i = int_ty();
    let f = expr(
        ExprKind::Global {
            module: module.into(),
            name: name.into(),
            type_args: Vec::new(),
        },
        fun_ty(slice::from_ref(&i), i.clone()),
    );
    app(f, arg, i)
}

fn build_wide_program(left_delta: i32, right_delta: i32) -> flick_ir::Program {
    let i = int_ty();
    let f_ty = fun_ty(slice::from_ref(&i), i.clone());
    let mk_branch = |mod_name: &str, fn_name: &str, delta: i32| {
        make_module(
            mod_name,
            vec![value_item(
                fn_name,
                f_ty.clone(),
                expr(
                    ExprKind::Lambda {
                        params: vec![param("x", i.clone())],
                        body: Box::new(bin(
                            BinOp::Arith(Arith::Add, Num::Int),
                            local("x", i.clone()),
                            int_lit(delta),
                            i.clone(),
                        )),
                    },
                    f_ty.clone(),
                ),
            )],
            vec![],
            vec![],
        )
    };
    let main_body = bin(
        BinOp::Arith(Arith::Add, Num::Int),
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            global_call("BranchA", "calc_a", local("n", i.clone())),
            global_call("BranchB", "calc_b", local("n", i.clone())),
            i.clone(),
        ),
        global_call("BranchC", "calc_c", local("n", i.clone())),
        i.clone(),
    );
    let main_mod = make_module(
        "Entry",
        vec![value_item(
            "run_wide",
            f_ty.clone(),
            expr(
                ExprKind::Lambda {
                    params: vec![param("n", i.clone())],
                    body: Box::new(main_body),
                },
                f_ty.clone(),
            ),
        )],
        vec![],
        vec![],
    );
    make_program(vec![
        mk_branch("BranchA", "calc_a", left_delta),
        mk_branch("BranchB", "calc_b", 20),
        mk_branch("BranchC", "calc_c", right_delta),
        main_mod,
    ])
}

#[expect(
    clippy::too_many_lines,
    reason = "constructs 4-module mutual-tail-SCC fixture program"
)]
fn build_cross_module_scc_program(leaf_delta: i32) -> flick_ir::Program {
    let i = int_ty();
    let f_ty = fun_ty(slice::from_ref(&i), i.clone());
    let eq_zero = |name: &str| bin(BinOp::Eq, local(name, i.clone()), int_lit(0), bool_ty());
    let dec = |name: &str| {
        bin(
            BinOp::Arith(Arith::Sub, Num::Int),
            local(name, i.clone()),
            int_lit(1),
            i.clone(),
        )
    };
    let even_mod = make_module(
        "Even",
        vec![value_item(
            "is_even",
            f_ty.clone(),
            expr(
                ExprKind::Lambda {
                    params: vec![param("n", i.clone())],
                    body: Box::new(expr(
                        ExprKind::If(
                            Box::new(eq_zero("n")),
                            Box::new(int_lit(1)),
                            Box::new(global_call("Odd", "is_odd", dec("n"))),
                        ),
                        i.clone(),
                    )),
                },
                f_ty.clone(),
            ),
        )],
        vec![],
        vec![],
    );
    let odd_mod = make_module(
        "Odd",
        vec![value_item(
            "is_odd",
            f_ty.clone(),
            expr(
                ExprKind::Lambda {
                    params: vec![param("n", i.clone())],
                    body: Box::new(expr(
                        ExprKind::If(
                            Box::new(eq_zero("n")),
                            Box::new(int_lit(0)),
                            Box::new(global_call("Even", "is_even", dec("n"))),
                        ),
                        i.clone(),
                    )),
                },
                f_ty.clone(),
            ),
        )],
        vec![],
        vec![],
    );
    let leaf_mod = make_module(
        "Leaf",
        vec![value_item(
            "bump",
            f_ty.clone(),
            expr(
                ExprKind::Lambda {
                    params: vec![param("x", i.clone())],
                    body: Box::new(bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        local("x", i.clone()),
                        int_lit(leaf_delta),
                        i.clone(),
                    )),
                },
                f_ty.clone(),
            ),
        )],
        vec![],
        vec![],
    );
    let parity_scaled = bin(
        BinOp::Arith(Arith::Mul, Num::Int),
        global_call("Even", "is_even", local("n", i.clone())),
        int_lit(100_000),
        i.clone(),
    );
    let entry_mod = make_module(
        "Entry",
        vec![value_item(
            "check_scc",
            f_ty.clone(),
            expr(
                ExprKind::Lambda {
                    params: vec![param("n", i.clone())],
                    body: Box::new(bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        parity_scaled,
                        global_call("Leaf", "bump", local("n", i.clone())),
                        i.clone(),
                    )),
                },
                f_ty,
            ),
        )],
        vec![],
        vec![],
    );
    make_program(vec![even_mod, odd_mod, leaf_mod, entry_mod])
}

fn compile_and_run_cgu_native(emitted: &EmittedModule, tag: &str, c_harness: &str) -> String {
    let dir = env::temp_dir().join(format!("flick-cgu-native-{tag}-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("temp dir");

    let mut objs = Vec::new();
    for unit in &emitted.cgus {
        let ll = dir.join(&unit.filename);
        let bc = dir.join(format!("{}.bc", unit.id));
        let obj = dir.join(format!("{}.o", unit.id));
        fs::write(&ll, &unit.llvm_ir).expect("write cgu ll");
        let opt = Command::new("opt")
            .args(["-passes=verify,default<O1>"])
            .arg(&ll)
            .arg("-o")
            .arg(&bc)
            .output()
            .expect("opt");
        assert!(
            opt.status.success(),
            "opt failed for {}: {}",
            unit.filename,
            String::from_utf8_lossy(&opt.stderr)
        );
        let llc = Command::new("llc")
            .args([
                "-mtriple=x86_64-unknown-linux-gnu",
                "-filetype=obj",
                "-O1",
                "-relocation-model=pic",
            ])
            .arg(&bc)
            .arg("-o")
            .arg(&obj)
            .output()
            .expect("llc");
        assert!(
            llc.status.success(),
            "llc failed for {}: {}",
            unit.filename,
            String::from_utf8_lossy(&llc.stderr)
        );
        objs.push(obj);
    }

    let harness = dir.join("harness.c");
    let exe = dir.join("runner");
    fs::write(&harness, c_harness).expect("write harness");
    let mut cc = Command::new("clang");
    cc.env("NIX_HARDENING_ENABLE", "")
        .args(["-O1", "-std=c99", "-Wno-unused-command-line-argument"])
        .arg(&harness);
    for obj in &objs {
        cc.arg(obj);
    }
    cc.arg("-o").arg(&exe);
    let link = cc.output().expect("clang link");
    assert!(
        link.status.success(),
        "clang link failed: {}",
        String::from_utf8_lossy(&link.stderr)
    );
    let run = Command::new(&exe).output().expect("run exe");
    assert!(run.status.success(), "exe failed");
    let stdout = String::from_utf8(run.stdout).expect("utf8");
    let _ = fs::remove_dir_all(&dir);
    stdout.trim().to_owned()
}

fn compile_cgu_wasm32(emitted: &EmittedModule, tag: &str) -> Vec<u8> {
    let dir = env::temp_dir().join(format!("flick-cgu-wasm-{tag}-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("temp dir");

    let mut objs = Vec::new();
    for unit in &emitted.cgus {
        let ll = dir.join(&unit.filename);
        let bc = dir.join(format!("{}.bc", unit.id));
        let obj = dir.join(format!("{}.o", unit.id));
        fs::write(&ll, &unit.llvm_ir).expect("write cgu ll");
        let opt = Command::new("opt")
            .args(["-passes=verify,default<O1>"])
            .arg(&ll)
            .arg("-o")
            .arg(&bc)
            .output()
            .expect("opt");
        assert!(
            opt.status.success(),
            "wasm opt failed for {}: {}",
            unit.filename,
            String::from_utf8_lossy(&opt.stderr)
        );
        let llc = Command::new("llc")
            .args(["-mtriple=wasm32-unknown-unknown", "-filetype=obj", "-O1"])
            .arg(&bc)
            .arg("-o")
            .arg(&obj)
            .output()
            .expect("llc");
        assert!(
            llc.status.success(),
            "wasm llc failed for {}: {}",
            unit.filename,
            String::from_utf8_lossy(&llc.stderr)
        );
        objs.push(obj);
    }

    let wasm = dir.join("module.wasm");
    let mut ld = Command::new("wasm-ld");
    ld.args(["--no-entry", "--export-dynamic", "--threads=2"]);
    for exp in &emitted.exports {
        ld.arg(format!("--export={}", exp.export_name));
    }
    for obj in &objs {
        ld.arg(obj);
    }
    ld.arg("-o").arg(&wasm);
    let out = ld.output().expect("wasm-ld");
    assert!(
        out.status.success(),
        "wasm-ld failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let bytes = fs::read(&wasm).expect("read wasm");
    let _ = fs::remove_dir_all(&dir);
    bytes
}

#[test]
fn wide_branch_edit_isolates_cgu_ir_and_preserves_debug_locations() {
    let sources = SourceIndex::new(&[("wide.fl".into(), "line1\nline2\n".into())]);
    let roots = vec![("Entry".to_owned(), "run_wide".to_owned())];
    let p1 = build_wide_program(10, 30);
    let p2 = build_wide_program(11, 30);

    let e1 = emit_with_options(
        &p1,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &sources,
        EmitOptions::new(true, true).with_cgu_mode(CguMode::Module),
    )
    .expect("emit v1");
    let e2 = emit_with_options(
        &p2,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &sources,
        EmitOptions::new(true, true).with_cgu_mode(CguMode::Module),
    )
    .expect("emit v2");

    assert_eq!(e1.cgus.len(), 4, "expected 4 module CGUs");
    assert_eq!(e2.cgus.len(), 4);

    let mut changed = Vec::new();
    let mut unchanged = Vec::new();
    for (u1, u2) in e1.cgus.iter().zip(&e2.cgus) {
        assert_eq!(u1.id, u2.id);
        assert!(
            u1.llvm_ir.contains("!llvm.dbg.cu") && u1.llvm_ir.contains("!DISubprogram"),
            "debug metadata missing from {}",
            u1.id
        );
        if u1.llvm_ir == u2.llvm_ir {
            unchanged.push(u1.modules.clone());
        } else {
            changed.push(u1.modules.clone());
        }
    }
    assert_eq!(changed, vec![vec!["BranchA".to_owned()]]);
    assert_eq!(
        unchanged.len(),
        3,
        "BranchB, BranchC, and Entry must stay byte-identical"
    );
    assert_eq!(e1.source_map.len(), 4);

    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }
    let harness = r#"
#include <stdint.h>
#include <stdio.h>
extern int64_t run_wide(int64_t n);
int main(void) { printf("%lld\n", (long long)run_wide(5)); return 0; }
"#;
    let whole = emit_with_options(
        &p2,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &sources,
        EmitOptions::new(true, true).with_cgu_mode(CguMode::WholeProgram),
    )
    .expect("emit whole");
    assert_eq!(whole.cgus.len(), 1);
    assert_eq!(whole.cgus[0].id, "module");
    assert_eq!(
        compile_and_run_cgu_native(&e2, "wide-mod", harness),
        compile_and_run_cgu_native(&whole, "wide-whole", harness)
    );
    assert_eq!(compile_and_run_cgu_native(&e2, "wide-check", harness), "76");
}

#[test]
fn cross_module_mutual_tail_scc_coalesces_into_one_cgu_on_native_and_wasm32() {
    let sources = SourceIndex::new(&[("scc.fl".into(), "scc\n".into())]);
    let roots = vec![("Entry".to_owned(), "check_scc".to_owned())];
    let p1 = build_cross_module_scc_program(100);
    let p2 = build_cross_module_scc_program(200);

    for profile in [TargetProfile::linux_x86_64(), TargetProfile::wasm32()] {
        let e1 = emit_with_options(
            &p1,
            None,
            &roots,
            profile,
            &sources,
            EmitOptions::new(false, true).with_cgu_mode(CguMode::Module),
        )
        .expect("emit scc v1");
        let e2 = emit_with_options(
            &p2,
            None,
            &roots,
            profile,
            &sources,
            EmitOptions::new(false, true).with_cgu_mode(CguMode::Module),
        )
        .expect("emit scc v2");

        // Even + Odd must coalesce into 1 SCC CGU; Entry and Leaf stay separate -> 3 CGUs total.
        assert_eq!(e1.cgus.len(), 3, "profile {}", profile.triple);
        assert!(
            e1.cgus
                .iter()
                .any(|u| u.modules == vec!["Even".to_owned(), "Odd".to_owned()]),
            "mutual tail SCC across Even/Odd must coalesce into one CGU"
        );
        // Editing Leaf leaves Even+Odd SCC CGU byte-identical.
        let scc_u1 = e1
            .cgus
            .iter()
            .find(|u| u.modules == vec!["Even".to_owned(), "Odd".to_owned()])
            .expect("scc unit");
        let scc_u2 = e2
            .cgus
            .iter()
            .find(|u| u.modules == vec!["Even".to_owned(), "Odd".to_owned()])
            .expect("scc unit");
        assert_eq!(scc_u1.llvm_ir, scc_u2.llvm_ir);

        if Command::new("opt").arg("--version").output().is_err() {
            continue;
        }
        if profile == TargetProfile::linux_x86_64() {
            let harness = r#"
#include <stdint.h>
#include <stdio.h>
extern int64_t check_scc(int64_t n);
int main(void) { printf("%lld,%lld\n", (long long)check_scc(10000), (long long)check_scc(10001)); return 0; }
"#;
            let whole = emit_with_options(
                &p2,
                None,
                &roots,
                profile,
                &sources,
                EmitOptions::new(false, true).with_cgu_mode(CguMode::WholeProgram),
            )
            .expect("whole scc");
            assert_eq!(
                compile_and_run_cgu_native(&e2, "scc-mod", harness),
                "110200,10201"
            );
            assert_eq!(
                compile_and_run_cgu_native(&whole, "scc-whole", harness),
                "110200,10201"
            );
        } else if Command::new("wasm-ld").arg("--version").output().is_ok() {
            let wasm_bytes = compile_cgu_wasm32(&e2, "scc-mod");
            assert!(
                wasm_bytes.starts_with(b"\0asm"),
                "valid linked wasm32 multi-CGU module"
            );
        }
    }
}
