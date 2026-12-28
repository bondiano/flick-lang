//! End-to-end native execution tests for `#2562` covering every boundary length
//! (`0..=35, 63, 64, 65, 127, 128, 129, 255, 256, 257`), unaligned sub-slices,
//! overlapping slice scalar fallback, malformed UTF-8 first-error positions,
//! signed `Int32` wrapping limits, IEEE 754 `Float64`, and byte-per-bool SIMD.

use std::path::Path;
use std::process::Command;
use std::{env, fs, process};

use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_simd::{compile_and_disassemble, simd_suite_roots};
use super::tests_simd_fixtures::build_dense_simd_suite;
use super::{EmitOptions, emit_with_options};

#[test]
fn dense_simd_executes_all_boundaries_unaligned_overlapping_utf8_and_i32_limits() {
    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }
    let prog = build_dense_simd_suite();
    let emitted = emit_with_options(
        &prog,
        None,
        &simd_suite_roots(),
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit native dense simd");

    let tmp = env::temp_dir().join(format!("flick-simd-exec-{}", process::id()));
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
        "suite",
    );
    let driver = tmp.join("driver.c");
    let exe = tmp.join("simd.bin");
    fs::write(&driver, NATIVE_EXEC_DRIVER_C).expect("write driver");

    let mut clang = Command::new("clang");
    clang.env("NIX_HARDENING_ENABLE", "").args([
        "-std=c99",
        "-O2",
        &format!("-I{}", tmp.join("runtime/include").display()),
        tmp.join("suite.o").to_str().expect("o"),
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

    let run = Command::new(&exe).output().expect("run native simd driver");
    assert!(
        run.status.success(),
        "dense SIMD native test failed ({:?}):\nstdout: {}\nstderr: {}",
        run.status.code(),
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let _ = fs::remove_dir_all(&tmp);
}

const NATIVE_EXEC_DRIVER_C: &str = r#"#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <limits.h>
#include <math.h>
#include "flick_native.h"

extern int32_t byte_find(flick_bytes_t *bs, int32_t needle);
extern int32_t utf8_first_non_ascii(flick_bytes_t *bs);
extern int32_t json_next_delim(flick_bytes_t *bs, int32_t start);
extern int32_t transform_i32(flick_array_t *src, flick_array_t *dst, int32_t n);
extern int32_t transform_i32_slices(flick_owned_array_t *src, flick_owned_array_t *dst, int32_t n);
extern int32_t transform_f64(flick_array_t *src, flick_array_t *dst, int32_t n);
extern int32_t sum_list_each(flick_array_t *xs);
extern int32_t invert_bool_array(flick_array_t *src, flick_array_t *dst, int32_t n);

static int check_lengths(void) {
  int lengths[64];
  int nl = 0;
  for (int k = 0; k <= 35; ++k) lengths[nl++] = k;
  const int extras[] = { 63, 64, 65, 127, 128, 129, 255, 256, 257 };
  for (size_t e = 0; e < sizeof(extras) / sizeof(extras[0]); ++e) lengths[nl++] = extras[e];

  uint8_t buf[300];
  for (int li = 0; li < nl; ++li) {
    int n = lengths[li];
    memset(buf, 'a', (size_t)n);

    flick_bytes_t *bs = flick_bytes_new(buf, (uint32_t)n);
    flick_rc_retain(&bs->header); if (byte_find(bs, 'z') != -1) return 10;
    flick_rc_retain(&bs->header); if (byte_find(bs, -1) != -1) return 11;
    flick_rc_retain(&bs->header); if (byte_find(bs, 256 + 'a') != -1) return 12;
    flick_rc_retain(&bs->header); if (utf8_first_non_ascii(bs) != -1) return 13;
    flick_rc_release(&bs->header);

    for (int pos = 0; pos < n; ++pos) {
      buf[pos] = 'X';
      if (pos + 1 < n) buf[pos + 1] = 'X';
      flick_bytes_t *bm = flick_bytes_new(buf, (uint32_t)n);
      int32_t got = byte_find(bm, 'X');
      if (got != pos) { fprintf(stderr, "byte_find n=%d pos=%d got=%d\n", n, pos, got); return 14; }
      buf[pos] = 'a';
      if (pos + 1 < n) buf[pos + 1] = 'a';
    }

    if (n > 0) {
      int hit = n - 1;
      buf[hit] = (n % 3 == 0) ? '"' : ((n % 3 == 1) ? '\\' : '\n');
      flick_bytes_t *bj = flick_bytes_new(buf, (uint32_t)n);
      for (int st = 0; st <= n && st < 20; ++st) {
        int32_t want = (st <= hit) ? hit : -1;
        flick_rc_retain(&bj->header);
        int32_t got = json_next_delim(bj, st);
        if (got != want) { fprintf(stderr, "json n=%d st=%d want=%d got=%d\n", n, st, want, got); return 15; }
      }
      flick_rc_release(&bj->header);
      buf[hit] = 'a';
    }

    flick_array_t *src = flick_array_new((uint32_t)n, (uint32_t)n, 4, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    flick_array_t *dst = flick_array_new((uint32_t)n, (uint32_t)n, 4, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    int32_t *sp = (int32_t *)flick_array_data(src);
    int32_t *dp = (int32_t *)flick_array_data(dst);
    const int32_t edges[] = { INT32_MIN, INT32_MIN + 1, -1, 0, 1, 715827882, 715827883, INT32_MAX - 1, INT32_MAX };
    int32_t ref_sum = 0;
    for (int k = 0; k < n; ++k) {
      sp[k] = edges[k % 9];
      ref_sum = (int32_t)((uint32_t)ref_sum + (uint32_t)sp[k]);
    }
    flick_rc_retain(&src->header); flick_rc_retain(&dst->header);
    transform_i32(src, dst, n);
    for (int k = 0; k < n; ++k) {
      int32_t want = (int32_t)(((uint32_t)sp[k] * 3u) + 7u);
      if (dp[k] != want) return 16;
    }
    flick_rc_retain(&src->header);
    if (sum_list_each(src) != ref_sum) return 17;
    flick_rc_release(&src->header);
    flick_rc_release(&dst->header);

    /* Overlapping OwnedArray slices trigger scalar fallback and match sequential recurrence. */
    flick_array_t *bak = flick_array_new((uint32_t)(n + 4), (uint32_t)(n + 4), 4, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    int32_t *bp = (int32_t *)flick_array_data(bak);
    int32_t seq[304];
    for (int k = 0; k < n + 4; ++k) { bp[k] = k + 1; seq[k] = k + 1; }
    for (int k = 0; k < n; ++k) seq[k + 1] = (int32_t)(((uint32_t)seq[k] * 3u) + 7u);
    flick_rc_retain(&bak->header);
    flick_owned_array_t *s_src = flick_owned_new(bak, 0, (uint32_t)n);
    flick_owned_array_t *s_dst = flick_owned_new(bak, 1, (uint32_t)(n + 1));
    flick_rc_retain(&s_src->header); flick_rc_retain(&s_dst->header);
    transform_i32_slices(s_src, s_dst, n);
    for (int k = 0; k < n + 1; ++k) { if (bp[k] != seq[k]) return 18; }
    flick_rc_release(&s_src->header);
    flick_rc_release(&s_dst->header);

    /* Disjoint unaligned-offset OwnedArray slices take fast SIMD path. */
    flick_array_t *bak2 = flick_array_new((uint32_t)(2 * n + 6), (uint32_t)(2 * n + 6), 4, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    int32_t *b2 = (int32_t *)flick_array_data(bak2);
    for (int k = 0; k < 2 * n + 6; ++k) b2[k] = k - 50;
    flick_rc_retain(&bak2->header);
    flick_owned_array_t *d_src = flick_owned_new(bak2, 1, (uint32_t)(n + 1));
    flick_owned_array_t *d_dst = flick_owned_new(bak2, (uint32_t)(n + 3), (uint32_t)(2 * n + 3));
    flick_rc_retain(&d_src->header); flick_rc_retain(&d_dst->header);
    transform_i32_slices(d_src, d_dst, n);
    for (int k = 0; k < n; ++k) {
      int32_t want = (int32_t)(((uint32_t)b2[1 + k] * 3u) + 7u);
      if (b2[n + 3 + k] != want) return 19;
    }
    flick_rc_release(&d_src->header);
    flick_rc_release(&d_dst->header);

    flick_array_t *fs = flick_array_new((uint32_t)n, (uint32_t)n, 8, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    flick_array_t *fd = flick_array_new((uint32_t)n, (uint32_t)n, 8, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    double *fsp = (double *)flick_array_data(fs);
    double *fdp = (double *)flick_array_data(fd);
    const double fedges[] = { 0.0, -0.0, 5e-324, 1.0, -1.5, INFINITY, -INFINITY, NAN };
    for (int k = 0; k < n; ++k) fsp[k] = fedges[k % 8];
    flick_rc_retain(&fs->header); flick_rc_retain(&fd->header);
    transform_f64(fs, fd, n);
    for (int k = 0; k < n; ++k) {
      double want = fsp[k] * 1.5 + 2.25;
      if (isnan(want)) { if (!isnan(fdp[k])) return 20; }
      else if (memcmp(&want, &fdp[k], sizeof(double)) != 0) return 21;
    }
    flick_rc_release(&fs->header);
    flick_rc_release(&fd->header);

    flick_array_t *bs1 = flick_array_new((uint32_t)n, (uint32_t)n, 1, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    flick_array_t *bd1 = flick_array_new((uint32_t)n, (uint32_t)n, 1, FLICK_ELEM_SCALAR, FLICK_TAG_ARRAY);
    uint8_t *bsp = flick_array_data(bs1);
    uint8_t *bdp = flick_array_data(bd1);
    for (int k = 0; k < n; ++k) bsp[k] = (uint8_t)(k & 1);
    flick_rc_retain(&bs1->header); flick_rc_retain(&bd1->header);
    invert_bool_array(bs1, bd1, n);
    for (int k = 0; k < n; ++k) { if (bdp[k] != (uint8_t)((k & 1) ^ 1)) return 22; }
    flick_rc_release(&bs1->header);
    flick_rc_release(&bd1->header);
  }
  return 0;
}

static int check_utf8_first_error_and_decode(void) {
  const int offsets[] = { 0, 1, 7, 8, 15, 16, 17, 31, 32, 33 };
  uint8_t buf[64];
  for (size_t oi = 0; oi < sizeof(offsets) / sizeof(offsets[0]); ++oi) {
    int off = offsets[oi];
    memset(buf, 'x', 50);
    buf[off] = 0xC3; buf[off + 1] = 0xA9;
    flick_bytes_t *okb = flick_bytes_new(buf, 50);
    flick_rc_retain(&okb->header);
    if (utf8_first_non_ascii(okb) != off) return 30;
    flick_utf16_t *dec = flick_bytes_decode_utf8(okb);
    if (dec == NULL || flick_utf16_len(dec) != 49 || flick_utf16_unit_at(dec, (uint32_t)off) != 0x00E9) return 31;
    flick_rc_release(&dec->header);
    flick_rc_release(&okb->header);

    const uint8_t bads[3][3] = { { 0x80, 'a', 'a' }, { 0xC0, 0xAF, 'a' }, { 0xED, 0xA0, 0x80 } };
    for (int bi = 0; bi < 3; ++bi) {
      memset(buf, 'a', 50);
      buf[off] = bads[bi][0]; buf[off + 1] = bads[bi][1]; buf[off + 2] = bads[bi][2];
      flick_bytes_t *bad = flick_bytes_new(buf, 50);
      flick_rc_retain(&bad->header);
      if (utf8_first_non_ascii(bad) != off) return 32;
      if (flick_bytes_decode_utf8(bad) != NULL) return 33;
      flick_rc_release(&bad->header);
    }
  }
  memset(buf, 'Z', 64);
  flick_bytes_t *ascii = flick_bytes_new(buf, 64);
  flick_utf16_t *u = flick_bytes_decode_utf8(ascii);
  if (u == NULL || flick_utf16_len(u) != 64 || flick_utf16_unit_at(u, 63) != 'Z') return 34;
  flick_rc_release(&u->header);
  flick_rc_release(&ascii->header);
  return 0;
}

int main(void) {
  flick_alloc_stats_reset();
  int rc = check_lengths();
  if (rc != 0) return rc;
  rc = check_utf8_first_error_and_decode();
  if (rc != 0) return rc;
  return flick_alloc_stats().live_allocations == 0 ? 0 : 99;
}
"#;
