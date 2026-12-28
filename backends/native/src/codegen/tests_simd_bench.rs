//! Opt-in reproducible measurement harness for `docs/backends/dense-simd.md` (`#2562`).

use std::path::Path;
use std::process::Command;
use std::time::Instant;
use std::{env, fs, process};

use super::ir_writer::SourceIndex;
use super::target::{SimdFeature, TargetProfile};
use super::tests_simd::simd_suite_roots;
use super::tests_simd_fixtures::build_dense_simd_suite;
use super::{DenseSimdMode, EmitOptions, emit_with_options};

#[test]
#[ignore = "opt-in measurement harness for docs/backends/dense-simd.md"]
#[expect(
    clippy::too_many_lines,
    reason = "measures compile times, remarks, SIMD vs scalar vs boxed throughput, and byte vs packed-bit bool tradeoffs"
)]
fn measure_dense_simd_benchmarks() {
    let prog = build_dense_simd_suite();
    let roots = simd_suite_roots();
    let tmp = env::temp_dir().join(format!("flick-simd-bench-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");

    let configs = [
        (
            "baseline_off",
            TargetProfile::linux_x86_64(),
            EmitOptions::new(false, true).with_dense_simd(DenseSimdMode::Disabled),
            None,
        ),
        (
            "hoisted_scalar",
            TargetProfile::linux_x86_64().with_simd(SimdFeature::ScalarOnly),
            EmitOptions::new(false, true),
            None,
        ),
        (
            "dense_sse2",
            TargetProfile::linux_x86_64(),
            EmitOptions::new(false, true),
            None,
        ),
        (
            "dense_avx2",
            TargetProfile::linux_x86_64().with_simd(SimdFeature::Avx2),
            EmitOptions::new(false, true),
            Some("+avx2"),
        ),
    ];

    let mut rt_written = false;
    let mut rt_c_files = Vec::new();
    for (tag, profile, opts, mattr) in configs {
        let t0 = Instant::now();
        let emitted =
            emit_with_options(&prog, None, &roots, profile, &SourceIndex::default(), opts)
                .expect("emit");
        let emit_us = t0.elapsed().as_micros();

        if !rt_written {
            for (rel, body) in emitted.runtime_usage.selected_files() {
                let p = tmp.join(rel);
                if let Some(parent) = p.parent() {
                    fs::create_dir_all(parent).expect("mkdir rt");
                }
                fs::write(&p, body).expect("write rt");
                if Path::new(rel)
                    .extension()
                    .is_some_and(|e| e.eq_ignore_ascii_case("c"))
                {
                    rt_c_files.push(p);
                }
            }
            rt_written = true;
        }

        let mut ir = emitted.llvm_ir.clone();
        for (_, name) in &roots {
            ir = ir.replace(&format!("@{name}("), &format!("@{tag}_{name}("));
        }
        let ll = tmp.join(format!("{tag}.ll"));
        let bc = tmp.join(format!("{tag}.bc"));
        let obj = tmp.join(format!("{tag}.o"));
        fs::write(&ll, &ir).expect("write ll");

        let t1 = Instant::now();
        let mut opt = Command::new("opt");
        opt.args(["-passes=verify,default<O2>", "-pass-remarks=loop-vectorize"]);
        if let Some(m) = mattr {
            opt.arg(format!("-mattr={m}"));
        }
        let opt_out = opt
            .args([ll.to_str().expect("p"), "-o", bc.to_str().expect("p")])
            .output()
            .expect("opt");
        assert!(opt_out.status.success());
        let opt_us = t1.elapsed().as_micros();
        let vec_loops = String::from_utf8_lossy(&opt_out.stderr)
            .matches("vectorized loop")
            .count();

        let t2 = Instant::now();
        let mut llc = Command::new("llc");
        llc.args([
            "-mtriple=x86_64-unknown-linux-gnu",
            "-relocation-model=pic",
            "-filetype=obj",
            "-O2",
        ]);
        if let Some(m) = mattr {
            llc.arg(format!("-mattr={m}"));
        }
        assert!(
            llc.args([bc.to_str().expect("p"), "-o", obj.to_str().expect("p")])
                .status()
                .expect("llc")
                .success()
        );
        let llc_us = t2.elapsed().as_micros();
        println!(
            "COMPILE {tag}: ir={}B emit={emit_us}us opt={opt_us}us llc={llc_us}us vec_loops={vec_loops}",
            emitted.llvm_ir.len()
        );
    }

    let driver = tmp.join("bench.c");
    let exe = tmp.join("bench.bin");
    fs::write(&driver, BENCH_DRIVER_C).expect("write bench.c");
    let mut cc = Command::new("clang");
    cc.env("NIX_HARDENING_ENABLE", "").args([
        "-std=c99",
        "-O2",
        "-mavx2",
        &format!("-I{}", tmp.join("runtime/include").display()),
    ]);
    for (tag, _, _, _) in configs {
        cc.arg(tmp.join(format!("{tag}.o")));
    }
    for f in &rt_c_files {
        cc.arg(f);
    }
    cc.args([driver.to_str().expect("c"), "-o", exe.to_str().expect("e")]);
    assert!(cc.status().expect("clang bench").success());
    let run = Command::new(&exe).output().expect("run bench");
    assert!(
        run.status.success(),
        "bench failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    println!("{}", String::from_utf8_lossy(&run.stdout));
    let _ = fs::remove_dir_all(&tmp);
}

const BENCH_DRIVER_C: &str = r#"#define _POSIX_C_SOURCE 199309L
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "flick_native.h"

#define DECL_SET(P) \
  extern int32_t P##_byte_find(flick_bytes_t*, int32_t); \
  extern int32_t P##_json_next_delim(flick_bytes_t*, int32_t); \
  extern int32_t P##_utf8_first_non_ascii(flick_bytes_t*); \
  extern int32_t P##_transform_i32(flick_array_t*, flick_array_t*, int32_t); \
  extern int32_t P##_transform_f64(flick_array_t*, flick_array_t*, int32_t); \
  extern int32_t P##_invert_bool_array(flick_array_t*, flick_array_t*, int32_t);

DECL_SET(baseline_off)
DECL_SET(hoisted_scalar)
DECL_SET(dense_sse2)
DECL_SET(dense_avx2)

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

typedef struct { flick_header_t hdr; int32_t tag; int32_t val; } box_i32_t;

static void boxed_transform_i32(flick_array_t *src, flick_array_t *dst, int32_t n) {
  for (int32_t i = 0; i < n; ++i) {
    box_i32_t *b = (box_i32_t *)flick_array_load_ptr_retained(src, (uint32_t)i);
    int32_t v = (int32_t)(((uint32_t)b->val * 3u) + 7u);
    flick_rc_release(&b->hdr);
    box_i32_t *nb = (box_i32_t *)flick_rc_alloc((uint32_t)sizeof(box_i32_t), FLICK_TAG_BOX, NULL);
    nb->tag = 0; nb->val = v;
    flick_array_store_ptr(dst, (uint32_t)i, &nb->hdr);
  }
}

static void packed_bit_invert(const uint64_t *src, uint64_t *dst, int32_t n_bits) {
  int32_t words = (n_bits + 63) / 64;
  for (int32_t w = 0; w < words; ++w) dst[w] = ~src[w];
}

static int32_t packed_bit_random_sum(const uint64_t *bits, int32_t n_bits, int32_t reps) {
  int32_t acc = 0;
  uint32_t idx = 1u;
  for (int32_t r = 0; r < reps; ++r) {
    idx = (idx * 1664525u + 1013904223u) % (uint32_t)n_bits;
    acc += (int32_t)((bits[idx >> 6] >> (idx & 63u)) & 1u);
  }
  return acc;
}

static int32_t byte_bool_random_sum(const uint8_t *bytes, int32_t n_bools, int32_t reps) {
  int32_t acc = 0;
  uint32_t idx = 1u;
  for (int32_t r = 0; r < reps; ++r) {
    idx = (idx * 1664525u + 1013904223u) % (uint32_t)n_bools;
    acc += (int32_t)bytes[idx];
  }
  return acc;
}

int main(void) {
  const int b_sizes[] = { 16, 32, 64, 256, 4096, 65536 };
  for (size_t si = 0; si < 6; ++si) {
    int n = b_sizes[si];
    int iters = (n <= 256) ? 200000 : ((n <= 4096) ? 50000 : 5000);
    flick_bytes_t *b = flick_bytes_alloc_uninit((uint32_t)n);
    memset(b->data, 'a', (size_t)n);
    b->data[n - 1] = 'X';
    volatile int32_t sink = 0;
    double t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&b->header); sink ^= baseline_off_byte_find(b, 'X'); } double dt_base = (now_ns() - t0) / iters;
    t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&b->header); sink ^= hoisted_scalar_byte_find(b, 'X'); } double dt_sc = (now_ns() - t0) / iters;
    t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&b->header); sink ^= dense_sse2_byte_find(b, 'X'); } double dt_sse = (now_ns() - t0) / iters;
    t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&b->header); sink ^= dense_avx2_byte_find(b, 'X'); } double dt_avx = (now_ns() - t0) / iters;
    printf("BYTE_FIND n=%d base=%.1fns scalar=%.1fns sse2=%.1fns avx2=%.1fns (sse2=%.2fx avx2=%.2fx) sink=%d\n",
      n, dt_base, dt_sc, dt_sse, dt_avx, dt_base / dt_sse, dt_base / dt_avx, (int)sink);
    flick_rc_release(&b->header);
  }

  {
    int n = 65536, iters = 5000;
    flick_bytes_t *b = flick_bytes_alloc_uninit((uint32_t)n);
    memset(b->data, 'a', (size_t)n);
    b->data[n - 1] = '"';
    volatile int32_t sink = 0;
    double t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&b->header); sink ^= baseline_off_json_next_delim(b, 0); } double d_base = (now_ns() - t0) / iters;
    t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&b->header); sink ^= dense_sse2_json_next_delim(b, 0); } double d_sse = (now_ns() - t0) / iters;
    t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&b->header); sink ^= dense_avx2_json_next_delim(b, 0); } double d_avx = (now_ns() - t0) / iters;
    printf("JSON_DELIM n=%d base=%.1fns sse2=%.1fns avx2=%.1fns (sse2=%.2fx avx2=%.2fx) sink=%d\n", n, d_base, d_sse, d_avx, d_base / d_sse, d_base / d_avx, (int)sink);
    b->data[n - 1] = 0xC3;
    t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&b->header); sink ^= baseline_off_utf8_first_non_ascii(b); } d_base = (now_ns() - t0) / iters;
    t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&b->header); sink ^= dense_sse2_utf8_first_non_ascii(b); } d_sse = (now_ns() - t0) / iters;
    t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&b->header); sink ^= dense_avx2_utf8_first_non_ascii(b); } d_avx = (now_ns() - t0) / iters;
    printf("UTF8_ASCII n=%d base=%.1fns sse2=%.1fns avx2=%.1fns (sse2=%.2fx avx2=%.2fx) sink=%d\n", n, d_base, d_sse, d_avx, d_base / d_sse, d_base / d_avx, (int)sink);
    flick_rc_release(&b->header);
  }

  const int i_sizes[] = { 8, 16, 32, 64, 256, 4096, 65536 };
  for (size_t si = 0; si < 7; ++si) {
    int n = i_sizes[si];
    int iters = (n <= 256) ? 100000 : ((n <= 4096) ? 20000 : 2000);
    flick_array_t *s = flick_array_new((uint32_t)n, (uint32_t)n, 4, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    flick_array_t *d = flick_array_new((uint32_t)n, (uint32_t)n, 4, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    int32_t *sp = (int32_t *)flick_array_data(s);
    for (int k = 0; k < n; ++k) sp[k] = k;
    double t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&s->header); flick_rc_retain(&d->header); baseline_off_transform_i32(s, d, n); } double dt_base = (now_ns() - t0) / iters;
    t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&s->header); flick_rc_retain(&d->header); hoisted_scalar_transform_i32(s, d, n); } double dt_sc = (now_ns() - t0) / iters;
    t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&s->header); flick_rc_retain(&d->header); dense_sse2_transform_i32(s, d, n); } double dt_sse = (now_ns() - t0) / iters;
    t0 = now_ns(); for (int r = 0; r < iters; ++r) { flick_rc_retain(&s->header); flick_rc_retain(&d->header); dense_avx2_transform_i32(s, d, n); } double dt_avx = (now_ns() - t0) / iters;
    printf("XFORM_I32 n=%d base=%.1fns scalar=%.1fns sse2=%.1fns avx2=%.1fns (sse2=%.2fx avx2=%.2fx)\n",
      n, dt_base, dt_sc, dt_sse, dt_avx, dt_base / dt_sse, dt_base / dt_avx);
    flick_rc_release(&s->header); flick_rc_release(&d->header);
  }

  {
    int n = 4096;
    flick_alloc_stats_reset();
    flick_array_t *fs = flick_array_new((uint32_t)n, (uint32_t)n, 4, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    flick_array_t *fd = flick_array_new((uint32_t)n, (uint32_t)n, 4, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    uint64_t flat_bytes = flick_alloc_stats().live_bytes;
    double t0 = now_ns(); for (int r = 0; r < 20000; ++r) { flick_rc_retain(&fs->header); flick_rc_retain(&fd->header); dense_avx2_transform_i32(fs, fd, n); } double flat_ns = (now_ns() - t0) / 20000.0;
    flick_rc_release(&fs->header); flick_rc_release(&fd->header);

    flick_alloc_stats_reset();
    flick_array_t *bs = flick_array_new((uint32_t)n, (uint32_t)n, 8, FLICK_ELEM_PTR, FLICK_TAG_ARRAY);
    flick_array_t *bd = flick_array_new((uint32_t)n, (uint32_t)n, 8, FLICK_ELEM_PTR, FLICK_TAG_ARRAY);
    for (int k = 0; k < n; ++k) {
      box_i32_t *b = (box_i32_t *)flick_rc_alloc((uint32_t)sizeof(box_i32_t), FLICK_TAG_BOX, NULL);
      b->tag = 0; b->val = k;
      flick_array_store_ptr(bs, (uint32_t)k, &b->hdr);
    }
    boxed_transform_i32(bs, bd, n);
    uint64_t boxed_bytes = flick_alloc_stats().live_bytes;
    t0 = now_ns(); for (int r = 0; r < 500; ++r) boxed_transform_i32(bs, bd, n); double boxed_ns = (now_ns() - t0) / 500.0;
    flick_rc_release(&bs->header); flick_rc_release(&bd->header);
    printf("FLAT_VS_BOXED_I32 n=%d flat=%.1fns (%lluB) boxed=%.1fns (%lluB) speedup=%.1fx mem=%.1fx\n",
      n, flat_ns, (unsigned long long)flat_bytes, boxed_ns, (unsigned long long)boxed_bytes,
      boxed_ns / flat_ns, (double)boxed_bytes / (double)flat_bytes);

    flick_array_t *f64s = flick_array_new((uint32_t)n, (uint32_t)n, 8, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    flick_array_t *f64d = flick_array_new((uint32_t)n, (uint32_t)n, 8, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    t0 = now_ns(); for (int r = 0; r < 20000; ++r) { flick_rc_retain(&f64s->header); flick_rc_retain(&f64d->header); baseline_off_transform_f64(f64s, f64d, n); } double fbase = (now_ns() - t0) / 20000.0;
    t0 = now_ns(); for (int r = 0; r < 20000; ++r) { flick_rc_retain(&f64s->header); flick_rc_retain(&f64d->header); dense_sse2_transform_f64(f64s, f64d, n); } double fsse = (now_ns() - t0) / 20000.0;
    t0 = now_ns(); for (int r = 0; r < 20000; ++r) { flick_rc_retain(&f64s->header); flick_rc_retain(&f64d->header); dense_avx2_transform_f64(f64s, f64d, n); } double favx = (now_ns() - t0) / 20000.0;
    printf("XFORM_F64 n=%d base=%.1fns sse2=%.1fns avx2=%.1fns (sse2=%.2fx avx2=%.2fx)\n",
      n, fbase, fsse, favx, fbase / fsse, fbase / favx);
    flick_rc_release(&f64s->header); flick_rc_release(&f64d->header);
  }

  {
    int n = 65536;
    flick_array_t *bs = flick_array_new((uint32_t)n, (uint32_t)n, 1, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    flick_array_t *bd = flick_array_new((uint32_t)n, (uint32_t)n, 1, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    flick_array_t *ps = flick_array_new((uint32_t)(n / 64), (uint32_t)(n / 64), 8, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    flick_array_t *pd = flick_array_new((uint32_t)(n / 64), (uint32_t)(n / 64), 8, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    uint8_t *bsp = flick_array_data(bs);
    uint64_t *psp = (uint64_t *)flick_array_data(ps);
    uint64_t *pdp = (uint64_t *)flick_array_data(pd);
    for (int k = 0; k < n; ++k) bsp[k] = (uint8_t)(k & 1);
    for (int w = 0; w < n / 64; ++w) psp[w] = UINT64_C(0xAAAAAAAAAAAAAAAA);
    double t0 = now_ns(); for (int r = 0; r < 10000; ++r) { flick_rc_retain(&bs->header); flick_rc_retain(&bd->header); dense_sse2_invert_bool_array(bs, bd, n); } double byte_sse = (now_ns() - t0) / 10000.0;
    t0 = now_ns(); for (int r = 0; r < 10000; ++r) { flick_rc_retain(&bs->header); flick_rc_retain(&bd->header); dense_avx2_invert_bool_array(bs, bd, n); } double byte_avx = (now_ns() - t0) / 10000.0;
    t0 = now_ns(); for (int r = 0; r < 10000; ++r) packed_bit_invert(psp, pdp, n); double bit_inv = (now_ns() - t0) / 10000.0;
    volatile int32_t r1, r2;
    t0 = now_ns(); r1 = byte_bool_random_sum(bsp, n, 1000000); double byte_rnd = now_ns() - t0;
    t0 = now_ns(); r2 = packed_bit_random_sum(psp, n, 1000000); double bit_rnd = now_ns() - t0;
    printf("BOOL_LAYOUT n=%d byte_sse2=%.1fns byte_avx2=%.1fns packed_bit=%.1fns (8x_mem=%dB_vs_%dB) rand1M_byte=%.1fms rand1M_bit=%.1fms chk=%d/%d\n",
      n, byte_sse, byte_avx, bit_inv, n, n / 8, byte_rnd / 1e6, bit_rnd / 1e6, (int)r1, (int)r2);
    flick_rc_release(&bs->header); flick_rc_release(&bd->header);
    flick_rc_release(&ps->header); flick_rc_release(&pd->header);
  }
  return 0;
}
"#;
