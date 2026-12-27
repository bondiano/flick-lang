//! LLVM remarks, native `x86_64` SSE2/AVX2 and `wasm32` disassembly inspection,
//! target-feature opt-in, and negative mutation refusal tests for `#2562`.

use std::path::Path;
use std::process::Command;
use std::{env, fs, process};

use super::ir_writer::SourceIndex;
use super::target::{SimdFeature, TargetProfile};
use super::tests_simd_fixtures::build_dense_simd_suite;
use super::tests_simd_mut_fixtures::build_mutated_dense_probes;
use super::{DenseSimdMode, EmitOptions, emit_with_options};

pub(super) fn simd_suite_roots() -> Vec<(String, String)> {
    [
        "byte_find",
        "utf8_first_non_ascii",
        "json_next_delim",
        "transform_i32",
        "transform_i32_slices",
        "transform_f64",
        "sum_list_each",
        "invert_bool_array",
    ]
    .into_iter()
    .map(|n| ("Simd".into(), n.into()))
    .collect()
}

pub(super) fn compile_and_disassemble(
    llvm_ir: &str,
    triple: &str,
    mattr: Option<&str>,
    dir: &Path,
    stem: &str,
) -> (String, String) {
    let ll = dir.join(format!("{stem}.ll"));
    let bc = dir.join(format!("{stem}.bc"));
    let obj = dir.join(format!("{stem}.o"));
    fs::write(&ll, llvm_ir).expect("write ll");

    let mut opt = Command::new("opt");
    opt.args([
        "-passes=verify,default<O2>",
        "-pass-remarks=loop-vectorize",
        "-pass-remarks-analysis=loop-vectorize",
    ]);
    if let Some(m) = mattr {
        opt.arg(format!("-mattr={m}"));
    }
    let opt_out = opt
        .args([ll.to_str().expect("p"), "-o", bc.to_str().expect("p")])
        .output()
        .expect("run opt");
    assert!(
        opt_out.status.success(),
        "{stem}: opt failed:\n{}\nIR:\n{llvm_ir}",
        String::from_utf8_lossy(&opt_out.stderr)
    );
    let remarks = String::from_utf8_lossy(&opt_out.stderr).into_owned();

    let mut llc = Command::new("llc");
    llc.args([
        format!("-mtriple={triple}"),
        "-filetype=obj".into(),
        "-O2".into(),
    ]);
    if triple.starts_with("x86_64") {
        llc.arg("-relocation-model=pic");
    }
    if let Some(m) = mattr {
        llc.arg(format!("-mattr={m}"));
    }
    assert!(
        llc.args([bc.to_str().expect("p"), "-o", obj.to_str().expect("p")])
            .status()
            .expect("run llc")
            .success(),
        "{stem}: llc failed"
    );

    let dis_out = Command::new("llvm-objdump")
        .args(["-d", obj.to_str().expect("p")])
        .output()
        .expect("run llvm-objdump");
    assert!(dis_out.status.success(), "{stem}: llvm-objdump failed");
    (
        remarks,
        String::from_utf8_lossy(&dis_out.stdout).into_owned(),
    )
}

#[test]
fn target_feature_opt_in_validates_target_compatibility() {
    let x86 = TargetProfile::linux_x86_64();
    assert!(x86.simd_vector_enabled());
    assert_eq!(x86.llvm_mattr(), None);
    let avx2 = x86.with_target_features("+avx2").expect("x86 +avx2");
    assert_eq!(avx2.llvm_mattr(), Some("+avx2"));
    assert_eq!(avx2.vector_width_bytes(), 32);
    let scalar = x86.with_target_features("scalar").expect("x86 scalar");
    assert!(!scalar.simd_vector_enabled());
    assert!(x86.with_target_features("+simd128").is_err());

    let w = TargetProfile::wasm32();
    assert!(
        !w.simd_vector_enabled(),
        "default wasm32 must stay portable MVP"
    );
    let w128 = w.with_target_features("+simd128").expect("wasm +simd128");
    assert!(w128.simd_vector_enabled());
    assert_eq!(w128.llvm_mattr(), Some("+simd128"));
    assert!(w.with_target_features("+avx2").is_err());
    assert!(w.with_target_features("+unknown").is_err());
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "verifies opt remarks and disassembled instructions across x86_64 SSE2, AVX2, wasm32+simd128, portable wasm32, and scalar-only"
)]
fn simd_remarks_and_native_x86_and_wasm32_opcodes_verified() {
    if Command::new("opt").arg("--version").output().is_err()
        || Command::new("llvm-objdump")
            .arg("--version")
            .output()
            .is_err()
    {
        return;
    }
    let prog = build_dense_simd_suite();
    let roots = simd_suite_roots();
    let tmp = env::temp_dir().join(format!("flick-simd-inspect-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");

    let sse2 = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit x86_64 sse2");
    assert!(
        sse2.llvm_ir
            .contains("!\"llvm.loop.vectorize.enable\", i1 true")
    );
    assert!(sse2.llvm_ir.contains("!alias.scope"));
    assert!(sse2.llvm_ir.contains("!noalias"));
    assert!(sse2.llvm_ir.contains("<16 x i8>"));
    let (sse_remarks, sse_dis) = compile_and_disassemble(
        &sse2.llvm_ir,
        "x86_64-unknown-linux-gnu",
        None,
        &tmp,
        "sse2",
    );
    assert!(
        sse_remarks.matches("vectorized loop").count() >= 5,
        "expected >= 5 vectorized loops on x86_64 SSE2:\n{sse_remarks}"
    );
    for insn in ["paddd", "pcmpeqb", "pmovmskb", "addpd"] {
        assert!(
            sse_dis.contains(insn),
            "expected SSE2 vector instruction `{insn}` in disassembly"
        );
    }

    let avx2 = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64().with_simd(SimdFeature::Avx2),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit x86_64 avx2");
    let (avx_remarks, avx_dis) = compile_and_disassemble(
        &avx2.llvm_ir,
        "x86_64-unknown-linux-gnu",
        Some("+avx2"),
        &tmp,
        "avx2",
    );
    assert!(
        avx_remarks.matches("vectorized loop").count() >= 5,
        "expected >= 5 vectorized loops on AVX2:\n{avx_remarks}"
    );
    for insn in ["vpaddd", "vpcmpeqb", "vpmovmskb", "vaddpd"] {
        assert!(
            avx_dis.contains(insn),
            "expected AVX2 instruction `{insn}` in disassembly"
        );
    }

    let w128 = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::wasm32().with_simd(SimdFeature::WasmSimd128),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit wasm32+simd128");
    let (w_remarks, w_dis) = compile_and_disassemble(
        &w128.llvm_ir,
        "wasm32-unknown-unknown",
        Some("+simd128"),
        &tmp,
        "wasm128",
    );
    assert!(
        w_remarks.matches("vectorized loop").count() >= 5,
        "expected >= 5 vectorized loops on wasm32+simd128:\n{w_remarks}"
    );
    for op in [
        "v128.load",
        "i32x4.add",
        "i8x16.eq",
        "i8x16.bitmask",
        "f64x2.add",
    ] {
        assert!(
            w_dis.contains(op),
            "expected wasm32 SIMD128 opcode `{op}` in disassembly"
        );
    }

    let wbase = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::wasm32(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit wasm32 baseline");
    assert!(!wbase.llvm_ir.contains("<16 x i8>"));
    let (_, wbase_dis) = compile_and_disassemble(
        &wbase.llvm_ir,
        "wasm32-unknown-unknown",
        None,
        &tmp,
        "wasm_base",
    );
    for forbidden in ["v128.load", "i32x4.", "i8x16.", "f64x2."] {
        assert!(
            !wbase_dis.contains(forbidden),
            "portable baseline wasm32 must NOT emit SIMD128 opcode `{forbidden}`"
        );
    }

    let scalar = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64().with_simd(SimdFeature::ScalarOnly),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit x86_64 scalar");
    assert!(!scalar.llvm_ir.contains("<16 x i8>"));
    assert!(
        scalar
            .llvm_ir
            .contains("!\"llvm.loop.vectorize.enable\", i1 false")
    );
    let (sc_remarks, _) = compile_and_disassemble(
        &scalar.llvm_ir,
        "x86_64-unknown-linux-gnu",
        None,
        &tmp,
        "scalar",
    );
    assert_eq!(sc_remarks.matches("vectorized loop").count(), 0);
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "verifies IR refusal and executes all mutated dense loop probes natively"
)]
fn mutated_dense_loops_reject_vector_path_and_preserve_exact_semantics() {
    let prog = build_mutated_dense_probes();
    let roots: Vec<(String, String)> = [
        "mut_step2_i32",
        "mut_fp_reduce",
        "mut_div_i32",
        "mut_effect_loop",
    ]
    .into_iter()
    .map(|n| ("MutDense".into(), n.into()))
    .collect();

    let emitted = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit mutated dense probes");

    assert!(!emitted.llvm_ir.contains("dense.fast.cond"));
    assert!(!emitted.llvm_ir.contains("llvm.loop.vectorize.enable"));

    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }
    let tmp = env::temp_dir().join(format!("flick-simd-mut-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    for (rel, body) in emitted.runtime_usage.selected_files() {
        let p = tmp.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("mkdir rt");
        }
        fs::write(p, body).expect("write rt");
    }
    let (_, _) = compile_and_disassemble(
        &emitted.llvm_ir,
        "x86_64-unknown-linux-gnu",
        None,
        &tmp,
        "mut",
    );
    let driver = tmp.join("driver.c");
    let exe = tmp.join("mut.bin");
    fs::write(
        &driver,
        r#"#include <stdint.h>
#include <stdio.h>
#include <limits.h>
#include "flick_native.h"

extern int32_t mut_step2_i32(flick_array_t *a, int32_t n);
extern double mut_fp_reduce(flick_array_t *a, int32_t n);
extern int32_t mut_div_i32(flick_array_t *src, flick_array_t *dst, int32_t n, int32_t d);
extern int32_t mut_effect_loop(flick_array_t *a, int32_t n);

int main(void) {
  flick_alloc_stats_reset();
  flick_array_t *ai = flick_array_new(5, 5, 4, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
  int32_t *ip = (int32_t *)flick_array_data(ai);
  ip[0] = 10; ip[1] = 20; ip[2] = 30; ip[3] = 40; ip[4] = 50;
  flick_rc_retain(&ai->header);
  if (mut_step2_i32(ai, 5) != 90) return 1;
  flick_rc_retain(&ai->header);
  if (mut_effect_loop(ai, 5) != 155) return 2;

  flick_array_t *af = flick_array_new(3, 3, 8, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
  double *fp = (double *)flick_array_data(af);
  fp[0] = 1e16; fp[1] = 1.0; fp[2] = -1e16;
  flick_rc_retain(&af->header);
  double sum = mut_fp_reduce(af, 3);
  if (sum != 0.0) { fprintf(stderr, "FP order broken: %.17g\n", sum); return 3; }

  flick_array_t *ds = flick_array_new(3, 3, 4, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
  flick_array_t *dd = flick_array_new(3, 3, 4, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
  int32_t *sp = (int32_t *)flick_array_data(ds);
  int32_t *dp = (int32_t *)flick_array_data(dd);
  sp[0] = INT32_MIN; sp[1] = -7; sp[2] = 42;
  flick_rc_retain(&ds->header); flick_rc_retain(&dd->header);
  mut_div_i32(ds, dd, 3, 0);
  if (dp[0] != 0 || dp[1] != 0 || dp[2] != 0) return 4;
  flick_rc_retain(&ds->header); flick_rc_retain(&dd->header);
  mut_div_i32(ds, dd, 3, -1);
  if (dp[0] != INT32_MIN || dp[1] != 7 || dp[2] != -42) return 5;

  flick_rc_release(&ai->header);
  flick_rc_release(&af->header);
  flick_rc_release(&ds->header);
  flick_rc_release(&dd->header);
  return flick_alloc_stats().live_allocations == 0 ? 0 : 6;
}
"#,
    )
    .expect("write mut driver");

    let mut clang = Command::new("clang");
    clang.env("NIX_HARDENING_ENABLE", "").args([
        "-std=c99",
        "-O2",
        &format!("-I{}", tmp.join("runtime/include").display()),
        tmp.join("mut.o").to_str().expect("o"),
    ]);
    for (rel, _) in emitted.runtime_usage.selected_files() {
        if Path::new(rel)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("c"))
        {
            clang.arg(tmp.join(rel));
        }
    }
    clang.args([driver.to_str().expect("c"), "-o", exe.to_str().expect("e")]);
    assert!(clang.status().expect("clang").success());
    assert!(Command::new(&exe).status().expect("run mut").success());

    let disabled = emit_with_options(
        &build_dense_simd_suite(),
        None,
        &simd_suite_roots(),
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_dense_simd(DenseSimdMode::Disabled),
    )
    .expect("emit disabled");
    assert!(!disabled.llvm_ir.contains("dense.fast.cond"));
    assert!(!disabled.llvm_ir.contains("<16 x i8>"));
    let _ = fs::remove_dir_all(&tmp);
}
