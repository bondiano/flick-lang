//! Freestanding `wasm32 +simd128` vs portable `wasm32` `wasmparser` opcode
//! verification and Node V8 parity oracle for `#2562`.

use std::path::Path;
use std::process::Command;
use std::{env, fs, process};

use wasmparser::{Operator, Parser, Payload};

use super::ir_writer::SourceIndex;
use super::target::{SimdFeature, TargetProfile};
use super::tests_simd::simd_suite_roots;
use super::tests_simd_fixtures::build_dense_simd_suite;
use super::{EmitOptions, emit_with_options};

#[expect(
    clippy::too_many_lines,
    reason = "runs opt, llc, freestanding wasm32 C99 runtime compilation, and wasm-ld"
)]
fn build_wasm_binary(profile: TargetProfile, tmp: &Path, stem: &str) -> (Vec<u8>, String) {
    let prog = build_dense_simd_suite();
    let emitted = emit_with_options(
        &prog,
        None,
        &simd_suite_roots(),
        profile,
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit wasm32 dense simd");

    for (rel, body) in emitted.runtime_usage.selected_files() {
        let p = tmp.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("mkdir rt");
        }
        fs::write(p, body).expect("write rt");
    }

    let ll = tmp.join(format!("{stem}.ll"));
    let bc = tmp.join(format!("{stem}.bc"));
    let obj = tmp.join(format!("{stem}.o"));
    let wasm = tmp.join(format!("{stem}.wasm"));
    fs::write(&ll, &emitted.llvm_ir).expect("write ll");

    let mut opt = Command::new("opt");
    opt.args(["-passes=verify,default<O2>", "-pass-remarks=loop-vectorize"]);
    if let Some(mattr) = profile.llvm_mattr() {
        opt.arg(format!("-mattr={mattr}"));
    }
    let opt_out = opt
        .args([ll.to_str().expect("p"), "-o", bc.to_str().expect("p")])
        .output()
        .expect("opt");
    assert!(
        opt_out.status.success(),
        "{stem} opt failed:\n{}",
        String::from_utf8_lossy(&opt_out.stderr)
    );
    let remarks = String::from_utf8_lossy(&opt_out.stderr).into_owned();

    let mut llc = Command::new("llc");
    llc.args(["-mtriple=wasm32-unknown-unknown", "-filetype=obj", "-O2"]);
    if let Some(mattr) = profile.llvm_mattr() {
        llc.arg(format!("-mattr={mattr}"));
    }
    assert!(
        llc.args([bc.to_str().expect("p"), "-o", obj.to_str().expect("p")])
            .status()
            .expect("llc")
            .success()
    );

    let mut rt_objs = Vec::new();
    for (idx, (rel, _)) in emitted
        .runtime_usage
        .selected_files()
        .into_iter()
        .enumerate()
    {
        if !Path::new(rel)
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("c"))
        {
            continue;
        }
        if rel.ends_with("effects.c") || rel.ends_with("arena.c") || rel.ends_with("host_posix.c") {
            continue;
        }
        let ro = tmp.join(format!("{stem}_rt_{idx}.o"));
        let mut cc = Command::new("clang");
        cc.env("NIX_HARDENING_ENABLE", "").args([
            "--target=wasm32-unknown-unknown",
            "-std=c99",
            "-ffreestanding",
            "-fno-builtin",
            "-Wno-unused-command-line-argument",
            "-O2",
            &format!("-I{}", tmp.join("runtime/include").display()),
        ]);
        if profile.llvm_mattr() == Some("+simd128") {
            cc.arg("-msimd128");
        }
        assert!(
            cc.args([
                "-c",
                tmp.join(rel).to_str().expect("c"),
                "-o",
                ro.to_str().expect("o"),
            ])
            .status()
            .expect("clang wasm rt")
            .success()
        );
        rt_objs.push(ro);
    }

    let mut ld = Command::new("wasm-ld");
    ld.args([
        "--no-entry",
        "--export-dynamic",
        "--export=flick_bytes_new",
        "--export=flick_bytes_data",
        "--export=flick_array_new",
        "--export=flick_array_data",
        "--export=flick_owned_new",
        "--export=flick_rc_retain",
        "--export=flick_rc_release",
        "--export=flick_wasm_page_alloc",
    ]);
    for exp in &emitted.exports {
        ld.arg(format!("--export={}", exp.export_name));
    }
    ld.arg(&obj);
    for ro in &rt_objs {
        ld.arg(ro);
    }
    ld.args(["-o", wasm.to_str().expect("w")]);
    assert!(ld.status().expect("wasm-ld").success());

    (fs::read(&wasm).expect("read wasm"), remarks)
}

#[derive(Default)]
struct WasmSimdCounts {
    v128_load: usize,
    i32x4_add: usize,
    i8x16_eq: usize,
    i8x16_bitmask: usize,
    f64x2_add: usize,
    total_simd_ops: usize,
}

fn count_wasm_simd_opcodes(bytes: &[u8]) -> WasmSimdCounts {
    let mut counts = WasmSimdCounts::default();
    for payload in Parser::new(0).parse_all(bytes) {
        if let Ok(Payload::CodeSectionEntry(body)) = payload {
            let mut reader = body.get_operators_reader().expect("op reader");
            while !reader.eof() {
                match reader.read().expect("decode op") {
                    Operator::V128Load { .. } => {
                        counts.v128_load += 1;
                        counts.total_simd_ops += 1;
                    }
                    Operator::I32x4Add => {
                        counts.i32x4_add += 1;
                        counts.total_simd_ops += 1;
                    }
                    Operator::I8x16Eq => {
                        counts.i8x16_eq += 1;
                        counts.total_simd_ops += 1;
                    }
                    Operator::I8x16Bitmask => {
                        counts.i8x16_bitmask += 1;
                        counts.total_simd_ops += 1;
                    }
                    Operator::F64x2Add => {
                        counts.f64x2_add += 1;
                        counts.total_simd_ops += 1;
                    }
                    Operator::V128Store { .. }
                    | Operator::V128Const { .. }
                    | Operator::I8x16Splat
                    | Operator::I32x4Splat
                    | Operator::I32x4Mul
                    | Operator::F64x2Mul => counts.total_simd_ops += 1,
                    _ => {}
                }
            }
        }
    }
    counts
}

#[test]
fn wasm32_simd128_and_portable_baseline_decode_and_execute_identically_in_v8() {
    if Command::new("opt").arg("--version").output().is_err()
        || Command::new("wasm-ld").arg("--version").output().is_err()
        || Command::new("node").arg("--version").output().is_err()
    {
        return;
    }
    let tmp = env::temp_dir().join(format!("flick-simd-wasm-v8-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");

    let (simd_bytes, simd_remarks) = build_wasm_binary(
        TargetProfile::wasm32().with_simd(SimdFeature::WasmSimd128),
        &tmp,
        "wsimd",
    );
    let (base_bytes, _) = build_wasm_binary(TargetProfile::wasm32(), &tmp, "wbase");

    assert!(
        simd_remarks.matches("vectorized loop").count() >= 5,
        "expected >= 5 vectorized loops in wasm32+simd128 remarks:\n{simd_remarks}"
    );
    let simd_ops = count_wasm_simd_opcodes(&simd_bytes);
    assert!(simd_ops.v128_load > 0);
    assert!(simd_ops.i32x4_add > 0);
    assert!(simd_ops.i8x16_eq > 0);
    assert!(simd_ops.i8x16_bitmask > 0);
    assert!(simd_ops.f64x2_add > 0);

    let base_ops = count_wasm_simd_opcodes(&base_bytes);
    assert_eq!(base_ops.total_simd_ops, 0);

    let js = r#"
const fs = require("node:fs");
for (const path of [process.argv[1], process.argv[2]]) {
  const mod = new WebAssembly.Module(fs.readFileSync(path));
  if (WebAssembly.Module.imports(mod).length !== 0) process.exit(10);
  const e = new WebAssembly.Instance(mod).exports;
  const mem = () => new Uint8Array(e.memory.buffer);
  const dv = () => new DataView(e.memory.buffer);

  for (const n of [0, 1, 7, 15, 16, 17, 31, 32, 33, 64, 65]) {
    const raw = e.flick_wasm_page_alloc(Math.max(n, 16));
    for (let k = 0; k < n; k++) mem()[raw + k] = 97;
    if (n > 0) mem()[raw + n - 1] = 88;
    const bs = e.flick_bytes_new(raw, n);
    e.flick_rc_retain(bs);
    if (e.byte_find(bs, 88) !== (n > 0 ? n - 1 : -1)) process.exit(11);
    e.flick_rc_retain(bs);
    if (e.byte_find(bs, 256 + 97) !== -1) process.exit(12);
    e.flick_rc_retain(bs);
    if (e.utf8_first_non_ascii(bs) !== -1) process.exit(13);
    e.flick_rc_release(bs);

    if (n > 0) {
      mem()[raw + n - 1] = 0xC3;
      const bn = e.flick_bytes_new(raw, n);
      if (e.utf8_first_non_ascii(bn) !== n - 1) process.exit(14);
    }

    const src = e.flick_array_new(n, n, 4, 0, 10);
    const dst = e.flick_array_new(n, n, 4, 0, 10);
    const sp = e.flick_array_data(src);
    const dp = e.flick_array_data(dst);
    const edges = [-2147483648, -1, 0, 1, 715827883, 2147483647];
    for (let k = 0; k < n; k++) dv().setInt32(sp + k * 4, edges[k % edges.length], true);
    e.flick_rc_retain(src); e.flick_rc_retain(dst);
    e.transform_i32(src, dst, n);
    for (let k = 0; k < n; k++) {
      const want = (Math.imul(edges[k % edges.length], 3) + 7) | 0;
      if (dv().getInt32(dp + k * 4, true) !== want) process.exit(15);
    }
    e.flick_rc_release(src); e.flick_rc_release(dst);

    const bak = e.flick_array_new(n + 2, n + 2, 4, 0, 10);
    const bp = e.flick_array_data(bak);
    const seq = new Int32Array(n + 2);
    for (let k = 0; k < n + 2; k++) { dv().setInt32(bp + k * 4, k + 1, true); seq[k] = k + 1; }
    for (let k = 0; k < n; k++) seq[k + 1] = (Math.imul(seq[k], 3) + 7) | 0;
    e.flick_rc_retain(bak);
    const s0 = e.flick_owned_new(bak, 0, n);
    const s1 = e.flick_owned_new(bak, 1, n + 1);
    e.flick_rc_retain(s0); e.flick_rc_retain(s1);
    e.transform_i32_slices(s0, s1, n);
    for (let k = 0; k < n + 1; k++) {
      if (dv().getInt32(bp + k * 4, true) !== seq[k]) process.exit(16);
    }
    e.flick_rc_release(s0); e.flick_rc_release(s1);
  }
}
"#;
    let out = Command::new("node")
        .args([
            "-e",
            js,
            tmp.join("wsimd.wasm").to_str().expect("s"),
            tmp.join("wbase.wasm").to_str().expect("b"),
        ])
        .output()
        .expect("node v8 check");
    assert!(
        out.status.success(),
        "wasm32 V8 parity failed ({:?}): {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&tmp);
}
