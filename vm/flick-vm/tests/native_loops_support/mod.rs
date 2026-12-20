//! Shared fixture sources and execution helpers for `native_loops` tests.

mod bailout_synthetic;
mod synthetic;

use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine;
use flick_vm::engine::native::{self, BailoutHook, ExecutionCounters};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};

pub use bailout_synthetic::{
    build_synthetic_invalid_cell_program, build_synthetic_non_int_param_program,
    build_synthetic_ref_non_int_cell_program,
};
pub use synthetic::{
    build_ignored_heap_loop_program, build_synthetic_ref_same_program,
    build_synthetic_var_loop_program,
};

pub const LOOPS_SRC: &str = r"
module Loops.Test exposing (
  overflow_add,
  overflow_sub,
  overflow_mul_neg,
  div_rem_loop,
  nested_div_loop,
  mod2,
  mod3,
  mod4,
  mod5,
  mod6,
  mod7,
  mod8,
  mod9,
  mod_zero_loop,
  mod_neg_five_loop,
  step_two_loop,
  double_write_counter,
  periodic_ordered,
  ref_identity_loop,
  ref_aliased_loop,
  ref_rw_aliased_loop,
  numeric_workload,
  timeout_loop,
  spawn_loop,
  shift_right_sum,
  bit_ops_loop,
)

import Int
import Ref
import Std.Base exposing (timeout_option)

overflow_add : Int -> Int -> Int
let overflow_add count seed =
  let mut i = count
  let mut acc = seed
  while i > 0 do
    acc = acc + 1
    i = i - 1
  acc

overflow_sub : Int -> Int -> Int
let overflow_sub count seed =
  let mut i = count
  let mut acc = seed
  while i > 0 do
    acc = acc - 1
    i = i - 1
  acc

overflow_mul_neg : Int -> Int -> Int
let overflow_mul_neg count seed =
  let mut i = count
  let mut acc = seed
  while i > 0 do
    acc = (-acc) * 65536 + i
    i = i - 1
  acc

div_rem_loop : Int -> Int -> Int -> Int
let div_rem_loop count dividend divisor =
  let mut i = count
  let mut acc = 0
  while i > 0 do
    acc = acc + (dividend / divisor) + (dividend % divisor)
    i = i - 1
  acc

nested_div_loop : Int -> Int -> Int -> Int -> Int
let nested_div_loop dividend divisor scale modulus =
  let mut i = 1
  let mut result = 0
  while i > 0 do
    result = (dividend / divisor) / (scale % modulus) + dividend % divisor
    i = i - 1
  result

mod2 : Int -> Int -> Int
let mod2 n seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    acc = acc + i % 2
    i = i - 1
  acc

mod3 : Int -> Int -> Int
let mod3 n seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    acc = acc + i % 3
    i = i - 1
  acc

mod4 : Int -> Int -> Int
let mod4 n seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    acc = acc + i % 4
    i = i - 1
  acc

mod5 : Int -> Int -> Int
let mod5 n seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    acc = acc + i % 5
    i = i - 1
  acc

mod6 : Int -> Int -> Int
let mod6 n seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    acc = acc + i % 6
    i = i - 1
  acc

mod7 : Int -> Int -> Int
let mod7 n seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    acc = acc + i % 7
    i = i - 1
  acc

mod8 : Int -> Int -> Int
let mod8 n seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    acc = acc + i % 8
    i = i - 1
  acc

mod9 : Int -> Int -> Int
let mod9 n seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    acc = acc + i % 9
    i = i - 1
  acc

mod_zero_loop : Int -> Int -> Int
let mod_zero_loop n seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    acc = acc + i % 0 + i
    i = i - 1
  acc

mod_neg_five_loop : Int -> Int -> Int
let mod_neg_five_loop n seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    acc = acc + i % (-5)
    i = i - 1
  acc

step_two_loop : Int -> Int -> Int
let step_two_loop n seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    acc = acc + i % 5 + i
    i = i - 2
  acc

double_write_counter : Int -> Int -> Int
let double_write_counter n seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    i = i - 1
    acc = acc + i % 5
    i = i - 1
  acc

periodic_ordered : Int -> Int -> Int
let periodic_ordered count seed =
  let mut i = count
  let mut acc = seed
  while i > 0 do
    acc = acc * 3 + i % 5
    acc = acc + i % 3 - i
    i = i - 1
  acc

ref_identity_loop : Int -> Int ->{State} Int
let ref_identity_loop n seed =
  let counter = Ref.make n
  let acc = Ref.make seed
  let alias_acc = acc
  while Ref.get counter > 0 do
    Ref.set acc (Ref.get acc + Ref.get counter % 7)
    Ref.set counter (Ref.get counter - 1)
  if Ref.same acc alias_acc then Ref.get alias_acc else -999999

ref_aliased_loop : Int ->{State} Int
let ref_aliased_loop n =
  let c = Ref.make n
  let alias = c
  while Ref.get c > 0 do
    Ref.set c (Ref.get c - 1)
    Ref.set alias (Ref.get alias - 1)
  if Ref.same c alias then Ref.get alias else -999999

ref_rw_aliased_loop : Int -> Int ->{State} Int
let ref_rw_aliased_loop n seed =
  let c = Ref.make n
  let ro_alias = c
  let acc = Ref.make seed
  while Ref.get c > 0 do
    Ref.set c (Ref.get c - 1)
    Ref.set acc (Ref.get acc + Ref.get ro_alias)
  if Ref.same c ro_alias then Ref.get acc else -999999

numeric_workload : Int -> Int -> Int
let numeric_workload n seed =
  let mut acc = seed
  let mut i = n
  while i > 0 do
    acc = acc + i % 7
    i = i - 1
  acc

timeout_loop : Int -> Int ->{Async} Int
let timeout_loop n short_timeout =
  let dur = if short_timeout > 0 then 1.0 else 5000.0
  let res = timeout_option dur (task {
    let mut i = n
    let mut acc = 0
    while i > 0 do
      acc = acc + i % 7
      i = i - 1
    acc
  })
  match res with
  | Some x -> x
  | None -> -1

spawn_loop : Int ->{Async} Int
let spawn_loop n =
  scope owner {
    let _child = Fiber.spawn owner (fun _ -> ()) (task { 1 + 1 })
    let mut i = n
    let mut acc = 0
    while i > 0 do
      acc = acc + i % 7
      i = i - 1
    acc
  }

shift_right_sum : Int -> Int
let shift_right_sum n =
  let mut k = 0
  let mut s = 0
  while k < n do
    s = s + Int.shift_right k 3
    k = k + 1
  s

bit_ops_loop : Int -> Int -> Int
let bit_ops_loop n mask =
  let mut k = 0
  let mut s = 0
  while k < n do
    let a = Int.bit_and (Int.bit_or k 3) mask
    let b = Int.bit_xor a (Int.bit_not k)
    let c = Int.shift_left b 1
    let d = Int.shift_right_unsigned c 2
    s = s + Int.shift_right d 1
    k = k + 1
  s
";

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

pub fn lower_source(src: &str, entries: &[Name]) -> Program {
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(
        &MemHost(src),
        &mut sources,
        None,
        &[PathBuf::from("/Main.fl")],
    );
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let modules: Vec<_> = comp
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .chain(build::builtin_modules().iter().cloned())
        .collect();
    let decls: Vec<_> = comp
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .chain(build::builtin_declarations().iter().map(AsRef::as_ref))
        .collect();
    let entry_refs: Vec<&Name> = entries.iter().collect();
    perceus::lower_roots_with_declarations(modules.iter(), decls, &entry_refs)
        .expect("perceus lower")
}

pub fn extract_int(heap: &mut Heap, outcome: ProgramOutcome) -> i32 {
    match outcome {
        ProgramOutcome::Returned(Value::Int(n)) => n,
        other => {
            let desc = format!("{other:?}");
            let _ = other.release(heap);
            panic!("expected Returned(Int), got {desc}");
        }
    }
}

pub fn run_reference_int(program: &Program, entry: &Name, args: &[i32], fuel: u64) -> i32 {
    let mut heap = Heap::new();
    let vals: Vec<Value> = args.iter().copied().map(Value::Int).collect();
    let report = reference::execute_program_outcome(&mut heap, program, entry, vals, fuel);
    assert!(
        report.stdout.is_empty(),
        "unexpected stdout: {}",
        report.stdout
    );
    let out = extract_int(&mut heap, report.outcome);
    heap.finish().expect("reference leaked");
    out
}

pub fn run_engine_int(program: &Program, entry: &Name, args: &[i32], fuel: u64) -> i32 {
    let mut heap = Heap::new();
    let vals: Vec<Value> = args.iter().copied().map(Value::Int).collect();
    let report = engine::execute_program_outcome(&mut heap, program, entry, vals, fuel)
        .expect("engine prepare");
    assert!(
        report.stdout.is_empty(),
        "unexpected stdout: {}",
        report.stdout
    );
    let out = extract_int(&mut heap, report.outcome);
    heap.finish().expect("engine zero leaks");
    out
}

pub fn run_native_prepared(
    prepared: &native::Prepared,
    args: &[i32],
    fuel: u64,
    hook: BailoutHook,
) -> (i32, ExecutionCounters) {
    let mut heap = Heap::new();
    let vals: Vec<Value> = args.iter().copied().map(Value::Int).collect();
    let res = native::execute_prepared_with_hook(
        &mut heap,
        prepared,
        vals,
        fuel,
        HostMode::Deterministic,
        hook,
    );
    assert!(
        res.report.stdout.is_empty(),
        "unexpected stdout: {}",
        res.report.stdout
    );
    let out = extract_int(&mut heap, res.report.outcome);
    heap.finish().expect("native zero leaks");
    (out, res.counters)
}

pub fn assert_differential(program: &Program, entry: &Name, cases: &[&[i32]], expect_native: bool) {
    let prepared = native::prepare(program, entry).expect("native prepare");
    if expect_native && native::is_native_regions_enabled() {
        assert!(
            prepared.compiled_loops() >= 1,
            "expected at least one compiled native loop for {}.{}",
            entry.module,
            entry.name
        );
    }
    for &args in cases {
        let t0 = run_reference_int(program, entry, args, 10_000_000);
        let t1 = run_engine_int(program, entry, args, 10_000_000);
        let (t2, counters) = run_native_prepared(&prepared, args, 10_000_000, BailoutHook::None);
        assert_eq!(
            t1, t0,
            "engine vs reference mismatch on {}.{}{args:?}",
            entry.module, entry.name
        );
        assert_eq!(
            t2, t0,
            "native vs reference mismatch on {}.{}{args:?}",
            entry.module, entry.name
        );
        if expect_native && native::is_native_regions_enabled() {
            assert_eq!(
                counters.native_calls, 1,
                "expected 1 native call on {}.{}{args:?}, got {counters:?}",
                entry.module, entry.name
            );
            assert_eq!(
                counters.loop_bailouts, 0,
                "unexpected bailout on {}.{}{args:?}: {counters:?}",
                entry.module, entry.name
            );
        } else if !native::is_native_regions_enabled() {
            assert_eq!(counters.native_calls, 0);
        }
    }
}
