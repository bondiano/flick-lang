//! Scalar, tail-recursion, numeric-policy, and target-profile tests for `flick/native`.

use std::path::Path;
use std::process::Command;
use std::{env, fs, process};

use wasmtime::{Engine, Instance, Module as WasmModule, Store};

use super::emit;
use super::ir_writer::SourceIndex;
use super::target::{self, TargetProfile};
use super::tests_fixtures::build_scalar_suite_program;

#[test]
fn target_profile_rejects_unsupported_triples_and_mismatches() {
    assert!(TargetProfile::resolve("linux-x86_64", None).is_ok());
    assert!(TargetProfile::resolve("linux-aarch64", None).is_ok());
    assert!(TargetProfile::resolve("wasm32", None).is_ok());
    assert!(TargetProfile::resolve("linux-x86_64", Some(target::LINUX_X86_64_TRIPLE)).is_ok());
    assert!(TargetProfile::resolve("linux-aarch64", Some(target::LINUX_AARCH64_TRIPLE)).is_ok());
    assert!(TargetProfile::resolve("wasm32", Some(target::WASM32_TRIPLE)).is_ok());

    let bad = TargetProfile::resolve("linux-x86_64", Some("riscv64-unknown-none"))
        .expect_err("unknown triple must fail");
    assert_eq!(bad.code, "P012");
    assert!(bad.message.contains("unsupported LLVM target triple"));

    let mismatch = TargetProfile::resolve("wasm32", Some(target::LINUX_X86_64_TRIPLE))
        .expect_err("platform/triple mismatch must fail");
    assert!(mismatch.message.contains("does not match platform"));

    let arch_mismatch = TargetProfile::resolve("linux-aarch64", Some(target::LINUX_X86_64_TRIPLE))
        .expect_err("aarch64/x86_64 mismatch must fail");
    assert!(arch_mismatch.message.contains("does not match platform"));
}

#[test]
fn aarch64_profile_emits_verified_ir_and_elf64_object() {
    let program = build_scalar_suite_program();
    let roots = vec![
        ("Suite".into(), "numeric_edges".into()),
        ("Suite".into(), "sum_down".into()),
        ("Suite".into(), "score".into()),
    ];
    let sources = SourceIndex::new(&[("suite.fl".into(), String::new())]);
    let emitted = emit(
        &program,
        &roots,
        TargetProfile::linux_aarch64(),
        &sources,
        false,
    )
    .expect("aarch64 emit");
    assert!(emitted.runtime_usage.is_empty());
    assert!(emitted.llvm_ir.contains(target::LINUX_AARCH64_TRIPLE));
    assert!(emitted.llvm_ir.contains(target::LINUX_AARCH64_DATALAYOUT));
    assert!(emitted.llvm_ir.contains("musttail call tailcc"));

    if Command::new("opt").arg("--version").output().is_err()
        || Command::new("llc").arg("--version").output().is_err()
    {
        return;
    }
    let tmp = env::temp_dir().join(format!("flick-native-aarch64-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("create temp dir");
    let ll = tmp.join("suite.ll");
    let bc = tmp.join("suite.bc");
    let obj = tmp.join("suite.o");
    fs::write(&ll, &emitted.llvm_ir).expect("write aarch64 ll");
    assert!(
        Command::new("opt")
            .args([
                "-passes=verify,default<O2>",
                ll.to_str().expect("utf8"),
                "-o",
                bc.to_str().expect("utf8"),
            ])
            .status()
            .expect("opt")
            .success()
    );
    assert!(
        Command::new("llc")
            .args([
                &format!("-mtriple={}", target::LINUX_AARCH64_TRIPLE),
                "-relocation-model=pic",
                "-O2",
                "-filetype=obj",
                bc.to_str().expect("utf8"),
                "-o",
                obj.to_str().expect("utf8"),
            ])
            .status()
            .expect("llc")
            .success()
    );
    let bytes = fs::read(&obj).expect("read aarch64 obj");
    // ELF64 little-endian header: magic 0x7f ELF, EI_CLASS=2 (64-bit), e_machine=183 (EM_AARCH64).
    assert!(bytes.len() >= 20, "ELF64 object too short");
    assert_eq!(&bytes[0..4], b"\x7fELF");
    assert_eq!(bytes[4], 2, "expected ELF64");
    assert_eq!(
        u16::from_le_bytes([bytes[18], bytes[19]]),
        183,
        "expected EM_AARCH64"
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn scalar_suite_compiles_and_executes_identically_on_native_and_wasm32() {
    let program = build_scalar_suite_program();
    let roots = vec![
        ("Suite".into(), "numeric_edges".into()),
        ("Suite".into(), "sum_down".into()),
        ("Suite".into(), "is_even".into()),
        ("Suite".into(), "is_odd".into()),
        ("Suite".into(), "score".into()),
    ];
    let sources = SourceIndex::new(&[("suite.fl".into(), String::new())]);

    let native_ir = emit(
        &program,
        &roots,
        TargetProfile::linux_x86_64(),
        &sources,
        true,
    )
    .expect("native emit");
    let wasm_ir =
        emit(&program, &roots, TargetProfile::wasm32(), &sources, false).expect("wasm32 emit");

    assert!(
        native_ir.runtime_usage.is_empty(),
        "scalar native must link zero runtime"
    );
    assert!(
        wasm_ir.runtime_usage.is_empty(),
        "scalar wasm32 must link zero runtime"
    );
    assert!(native_ir.llvm_ir.contains("musttail call tailcc"));
    assert!(wasm_ir.llvm_ir.contains("@__flick_scc_"));

    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }
    let tmp = env::temp_dir().join(format!("flick-native-e2e-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("create temp dir");

    verify_wasm32_execution(&tmp, &wasm_ir.llvm_ir);
    verify_native_execution(&tmp, &native_ir.llvm_ir);
    let _ = fs::remove_dir_all(&tmp);
}

fn verify_wasm32_execution(tmp: &Path, llvm_ir: &str) {
    for opt_level in ["debug", "release"] {
        let ll = tmp.join(format!("suite_{opt_level}.wasm.ll"));
        let bc = tmp.join(format!("suite_{opt_level}.wasm.bc"));
        let obj = tmp.join(format!("suite_{opt_level}.wasm.o"));
        let wasm = tmp.join(format!("suite_{opt_level}.wasm"));
        fs::write(&ll, llvm_ir).expect("write wasm ll");

        let passes = if opt_level == "release" {
            "-passes=verify,default<O2>"
        } else {
            "-passes=verify"
        };
        let ll_s = ll.to_str().expect("utf8 path");
        let bc_s = bc.to_str().expect("utf8 path");
        let obj_s = obj.to_str().expect("utf8 path");
        let wasm_s = wasm.to_str().expect("utf8 path");
        assert!(
            Command::new("opt")
                .args([passes, ll_s, "-o", bc_s])
                .status()
                .expect("opt")
                .success()
        );
        assert!(
            Command::new("llc")
                .args([
                    "-mtriple=wasm32-unknown-unknown",
                    "-filetype=obj",
                    if opt_level == "release" { "-O2" } else { "-O0" },
                    bc_s,
                    "-o",
                    obj_s,
                ])
                .status()
                .expect("llc")
                .success()
        );
        assert!(
            Command::new("wasm-ld")
                .args([
                    "--no-entry",
                    "--export-dynamic",
                    "--export=numeric_edges",
                    "--export=sum_down",
                    "--export=is_even",
                    "--export=is_odd",
                    "--export=score",
                    obj_s,
                    "-o",
                    wasm_s,
                ])
                .status()
                .expect("wasm-ld")
                .success()
        );

        let engine = Engine::default();
        let module = WasmModule::from_file(&engine, &wasm).expect("load core wasm");
        assert_eq!(
            module.imports().len(),
            0,
            "freestanding scalar wasm32 must have 0 imports"
        );
        let mut store = Store::new(&engine, ());
        let inst = Instance::new(&mut store, &module, &[]).expect("instantiate");
        let edges = inst
            .get_typed_func::<i32, i32>(&mut store, "numeric_edges")
            .expect("edges");
        assert_eq!(edges.call(&mut store, 0).expect("call"), i32::MIN);
        assert_eq!(edges.call(&mut store, 1).expect("call"), 0);
        assert_eq!(edges.call(&mut store, 2).expect("call"), i32::MIN);
        assert_eq!(edges.call(&mut store, 3).expect("call"), 0);
        assert_eq!(edges.call(&mut store, 4).expect("call"), -3);
        assert_eq!(edges.call(&mut store, 5).expect("call"), -1);

        let sum_down = inst
            .get_typed_func::<(i32, i32), i32>(&mut store, "sum_down")
            .expect("sum");
        assert_eq!(
            sum_down.call(&mut store, (1_000_000, 0)).expect("call"),
            1_000_000
        );

        let is_even = inst
            .get_typed_func::<i32, i32>(&mut store, "is_even")
            .expect("even");
        assert_eq!(is_even.call(&mut store, 1_000_000).expect("call"), 1);
        assert_eq!(is_even.call(&mut store, 999_999).expect("call"), 0);

        let score_fn = inst
            .get_typed_func::<(i32, i32), i32>(&mut store, "score")
            .expect("score");
        assert_eq!(score_fn.call(&mut store, (0, 77)).expect("call"), 77);
        assert_eq!(score_fn.call(&mut store, (1, 0)).expect("call"), 13872);
        assert_eq!(
            score_fn.call(&mut store, (1_048_576, 12345)).expect("call"),
            15158
        );
    }
}

fn verify_native_execution(tmp: &Path, llvm_ir: &str) {
    let c_driver = tmp.join("driver.c");
    fs::write(
        &c_driver,
        "#include <stdint.h>\n\
         extern int32_t numeric_edges(int32_t);\n\
         extern int32_t sum_down(int32_t, int32_t);\n\
         extern uint8_t is_even(int32_t);\n\
         extern int32_t score(int32_t, int32_t);\n\
         int main(void) {\n\
           if (numeric_edges(0) != INT32_MIN) return 1;\n\
           if (numeric_edges(1) != 0) return 2;\n\
           if (numeric_edges(2) != INT32_MIN) return 3;\n\
           if (numeric_edges(3) != 0) return 4;\n\
           if (numeric_edges(4) != -3) return 5;\n\
           if (numeric_edges(5) != -1) return 6;\n\
           if (sum_down(1000000, 0) != 1000000) return 7;\n\
           if (!is_even(1000000) || is_even(999999)) return 8;\n\
           if (score(0, 77) != 77 || score(1, 0) != 13872 || score(1048576, 12345) != 15158) return 9;\n\
           return 0;\n\
         }\n",
    )
    .expect("write C driver");

    for opt_level in ["debug", "release"] {
        let ll = tmp.join(format!("suite_{opt_level}.x64.ll"));
        let bc = tmp.join(format!("suite_{opt_level}.x64.bc"));
        let obj = tmp.join(format!("suite_{opt_level}.x64.o"));
        let exe = tmp.join(format!("suite_{opt_level}.x64.bin"));
        fs::write(&ll, llvm_ir).expect("write x64 ll");

        let passes = if opt_level == "release" {
            "-passes=verify,default<O2>"
        } else {
            "-passes=verify"
        };
        let ll_s = ll.to_str().expect("utf8 path");
        let bc_s = bc.to_str().expect("utf8 path");
        let obj_s = obj.to_str().expect("utf8 path");
        let exe_s = exe.to_str().expect("utf8 path");
        let drv_s = c_driver.to_str().expect("utf8 path");
        assert!(
            Command::new("opt")
                .args([passes, ll_s, "-o", bc_s])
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
                    if opt_level == "release" { "-O2" } else { "-O0" },
                    bc_s,
                    "-o",
                    obj_s,
                ])
                .status()
                .expect("llc")
                .success()
        );
        assert!(
            Command::new("clang")
                .env("NIX_HARDENING_ENABLE", "")
                .args([
                    if opt_level == "release" { "-O2" } else { "-O0" },
                    obj_s,
                    drv_s,
                    "-o",
                    exe_s,
                ])
                .status()
                .expect("clang")
                .success()
        );
        assert!(Command::new(&exe).status().expect("run native").success());
    }
}
