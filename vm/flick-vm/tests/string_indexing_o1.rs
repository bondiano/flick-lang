//! End-to-end linear-time, fuel-scaling, and native-region parity regression
//! tests for issue #1851 ("Index strings in constant time on the VM").

use std::collections::BTreeSet;
use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::types::NativeOverrideEnv;
use flick_core::{build, project, project::TargetOverride};
use flick_vm::engine::{self, PrepareOpts, execute_prepared_outcome_measured};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome, Value};

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/Main.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

fn vm_native_env() -> NativeOverrideEnv {
    let mut env = NativeOverrideEnv::official_js();
    let mut tags = BTreeSet::new();
    tags.insert("vm".to_owned());
    tags.insert("native".to_owned());
    env.active_tags = Some(tags);
    env.active_backend_id = Some("flick/vm".to_owned());
    env
}

fn lower_for_vm(src: &str, entry: &Name) -> Program {
    let mut sources = SourceMap::default();
    let target = TargetOverride {
        target: Some("vm".to_owned()),
        ..TargetOverride::default()
    };
    let (diags, comp, _) = project::compile_for(
        &MemHost(src),
        &mut sources,
        None,
        &[PathBuf::from("/Main.fl")],
        None,
        Some(&target),
        None,
    );
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let vm_env = vm_native_env();
    let bundle = build::builtin_bundle_of(false);
    let modules: Vec<_> = comp
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .chain((0..bundle.modules.len()).map(|i| bundle.module_for(i, Some(&vm_env))))
        .collect();
    let decls: Vec<_> = comp
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .chain(bundle.declarations.iter().map(AsRef::as_ref))
        .collect();
    perceus::lower_roots_with_declarations(modules.iter(), decls, &[entry]).expect("perceus lower")
}

fn run_engine_int(program: &Program, entry: &Name, args: Vec<Value>, fuel: u64) -> (i32, u64) {
    let prepared = engine::prepare_with_opts(program, entry, None, PrepareOpts::all())
        .expect("engine prepare");
    let mut heap = Heap::new();
    let (report, metrics) = execute_prepared_outcome_measured(
        &mut heap,
        &prepared,
        args,
        fuel,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Returned(value) = report.outcome else {
        panic!(
            "expected Returned within fuel={fuel}, got {:?}",
            report.outcome
        );
    };
    let Value::Int(out) = value else {
        panic!("expected Int return, got {value:?}");
    };
    heap.finish().expect("zero heap leaks");
    (out, metrics.dispatches)
}

#[test]
fn sum_codes_scales_linearly_on_100k_vs_200k_ascii_and_unicode() {
    let src = r#"
module App.Main exposing (run_ascii, run_unicode)

import String

make_str : Int -> String -> String
let make_str count chunk =
  go : Int -> String -> String -> String
  let rec go rem cur acc =
    if rem <= 0 then
      acc
    else
      let next_acc = if rem % 2 == 1 then acc ++ cur else acc
      go (rem / 2) (cur ++ cur) next_acc
  go count chunk ""

sum_codes : String -> Int
let sum_codes s =
  let n = String.length s
  let mut i = 0
  let mut total = 0
  while i < n do
    match String.char_code_at i s with
    | Some c -> total = total + c
    | None -> ()
    i = i + 1
  total

run_ascii : Int -> Int
let run_ascii n =
  sum_codes (make_str (n / 10) "abcdefghij")

run_unicode : Int -> Int
let run_unicode n =
  sum_codes (make_str (n / 4) "a\u{1F30D}b")
"#;
    let entry_ascii = Name::new("App.Main", "run_ascii");
    let prog_ascii = lower_for_vm(src, &entry_ascii);
    // With O(1) char_code_at, 100k fits in ~6M fuel and 200k in ~12M fuel
    // (quadratic O(n^2) would exceed 5 billion fuel!).
    let (sum_100k, disp_100k) = run_engine_int(
        &prog_ascii,
        &entry_ascii,
        vec![Value::Int(100_000)],
        15_000_000,
    );
    let (sum_200k, disp_200k) = run_engine_int(
        &prog_ascii,
        &entry_ascii,
        vec![Value::Int(200_000)],
        30_000_000,
    );
    assert_eq!(sum_100k, 10_150_000);
    assert_eq!(sum_200k, 20_300_000);
    assert!(
        disp_200k * 10 <= disp_100k * 21,
        "ASCII sum_codes dispatches must scale linearly: 100k={disp_100k}, 200k={disp_200k}"
    );

    let entry_uni = Name::new("App.Main", "run_unicode");
    let prog_uni = lower_for_vm(src, &entry_uni);
    // "a🌍b" = 97 + 55356 + 57101 + 98 = 112_652 per 4 UTF-16 units
    let (uni_100k, udisp_100k) =
        run_engine_int(&prog_uni, &entry_uni, vec![Value::Int(100_000)], 15_000_000);
    let (uni_200k, udisp_200k) =
        run_engine_int(&prog_uni, &entry_uni, vec![Value::Int(200_000)], 30_000_000);
    assert_eq!(uni_100k, (25_000_i32).wrapping_mul(112_652));
    assert_eq!(uni_200k, (50_000_i32).wrapping_mul(112_652));
    assert!(
        udisp_200k * 10 <= udisp_100k * 21,
        "Unicode sum_codes dispatches must scale linearly: 100k={udisp_100k}, 200k={udisp_200k}"
    );
}

#[test]
fn one_megabyte_lines_and_split_use_vm_intrinsics_with_linear_fuel() {
    let src = r#"
module App.Main exposing (count_lines, count_split)

import List
import String

make_str : Int -> String -> String
let make_str count chunk =
  go : Int -> String -> String -> String
  let rec go rem cur acc =
    if rem <= 0 then
      acc
    else
      let next_acc = if rem % 2 == 1 then acc ++ cur else acc
      go (rem / 2) (cur ++ cur) next_acc
  go count chunk ""

big_input : Int -> String
let big_input n =
  let line = "012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678\n"
  make_str n line

count_lines : Int -> Int
let count_lines n = List.length (String.lines (big_input n))

count_split : Int -> Int
let count_split n = List.length (String.split "\n" (big_input n))
"#;
    let lines_entry = Name::new("App.Main", "count_lines");
    let lines_prog = lower_for_vm(src, &lines_entry);
    // Single-pass 1 MB scan fits comfortably in 3M fuel; dispatches come only from
    // `make_str` (14 iterations) + `List.length` (O(10_500)), not 1M-char Flick scanning.
    let (n_lines, lines_disp) = run_engine_int(
        &lines_prog,
        &lines_entry,
        vec![Value::Int(10_500)],
        3_000_000,
    );
    assert_eq!(n_lines, 10_500);
    assert!(
        lines_disp < 300_000,
        "1 MB String.lines must dispatch directly to VM intrinsic, got {lines_disp} dispatches"
    );

    let split_entry = Name::new("App.Main", "count_split");
    let split_prog = lower_for_vm(src, &split_entry);
    let (n_split, split_disp) = run_engine_int(
        &split_prog,
        &split_entry,
        vec![Value::Int(10_500)],
        3_000_000,
    );
    assert_eq!(n_split, 10_501);
    assert!(
        split_disp < 300_000,
        "1 MB String.split must dispatch directly to VM intrinsic, got {split_disp} dispatches"
    );
}

#[test]
fn native_region_string_length_and_predicates_match_utf16_and_charge_o1_fuel() {
    let src = r#"
module App.Main exposing (main)

import String

loop_len : Int -> String -> Int
let loop_len iters s =
  let mut i = 0
  let mut acc = 0
  while i < iters do
    acc = acc + String.length s
    if String.starts_with "a" s && String.contains "🌍" s then
      acc = acc + 1
    else
      ()
    i = i + 1
  acc

main : Unit -> Int
let main () =
  let ascii_big = String.repeat 5000 "abcdefghij"
  let uni = "a\u{1F30D}b"
  loop_len 2000 ascii_big + loop_len 100 uni
"#;
    let entry = Name::new("App.Main", "main");
    let prog = lower_for_vm(src, &entry);
    // With O(1) StringLength fuel, 2000 * String.length(50_000) fits easily inside 500_000 fuel
    // (previously it needed > 100_000_000 fuel!).
    let (got, _dispatches) = run_engine_int(&prog, &entry, vec![Value::Unit], 500_000);
    assert_eq!(got, 2000 * 50_000 + 100 * 5);
}
