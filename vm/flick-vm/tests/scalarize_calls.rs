//! Integration and differential tests for `#1819` Valhalla-style scalarized
//! aggregate arguments and multi-register returns (`ReturnMulti`).

use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::{
    self, EngineMetrics, Prepared, execute_prepared_outcome_measured,
    execute_prepared_outcome_with_guard_fail,
};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Stats, Value};
use flick_vm::session::render_value;

struct VirtualHost {
    src: String,
}

impl project::Host for VirtualHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/virtual/Scalarize.fl") {
            return Ok(self.src.as_bytes().to_vec());
        }
        fs::read(p)
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(&["std"])
    }
}

fn lower(src: &str, roots: &[&Name]) -> Program {
    let path = PathBuf::from("/virtual/Scalarize.fl");
    let host = VirtualHost {
        src: src.to_owned(),
    };
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(&host, &mut sources, None, &[path]);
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
    perceus::lower_roots_with_declarations(modules.iter(), decls, roots).expect("perceus lower")
}

fn run_ref(program: &Program, entry: &Name, args: Vec<Value>) -> String {
    let mut heap = Heap::new();
    let report = reference::execute_program_outcome(&mut heap, program, entry, args, 20_000_000);
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!("reference did not return: {:?}", report.outcome);
    };
    let rendered = render_value(&heap, &val).expect("render ref");
    heap.drop_value(val).expect("drop ref");
    heap.finish().expect("ref zero leaks");
    rendered
}

fn run_engine(prepared: &Prepared, args: Vec<Value>) -> (String, Stats, EngineMetrics) {
    let mut heap = Heap::new();
    let (report, metrics) = execute_prepared_outcome_measured(
        &mut heap,
        prepared,
        args,
        20_000_000,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!("engine did not return: {:?}", report.outcome);
    };
    let rendered = render_value(&heap, &val).expect("render engine");
    heap.drop_value(val).expect("drop engine");
    let stats = heap.finish().expect("engine zero leaks");
    (rendered, stats, metrics)
}

fn run_guard_fail(prepared: &Prepared, args: Vec<Value>) -> (String, EngineMetrics) {
    let mut heap = Heap::new();
    let (report, metrics) = execute_prepared_outcome_with_guard_fail(
        &mut heap,
        prepared,
        args,
        20_000_000,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!("guard-fail did not return: {:?}", report.outcome);
    };
    let rendered = render_value(&heap, &val).expect("render guard-fail");
    heap.drop_value(val).expect("drop guard-fail");
    heap.finish().expect("guard-fail zero leaks");
    (rendered, metrics)
}

const SCALARIZE_SRC: &str = r#"
module Scalarize exposing (
  run_tuple_loop,
  run_record_loop,
  run_ctor_loop,
  run_unused_heap_field,
  run_aliasing_and_escape,
  run_error_unwind
)

import Int

step_tuple : (Int, Int) -> Int -> (Int, Int)
let rec step_tuple p n =
  let (x, y) = p
  if n == 0 then
    (x, y)
  else
    step_tuple (x + 1, y + (n % 5)) (n - 1)

run_tuple_loop : Int -> Int
let run_tuple_loop n =
  let (a, b) = step_tuple (0, 0) n
  a + b

score_rec : { x : Int; y : Int } -> Int -> { sum : Int; diff : Int }
let score_rec r k =
  let a = r.x + k
  let b = r.y * 2
  if a > b then
    ({ sum = a + b; diff = a - b })
  else
    ({ diff = b - a; sum = a + b })

run_record_loop : Int -> Int
let run_record_loop n =
  go : Int -> Int -> Int
  let rec go i acc =
    if i == n then
      acc
    else
      let out = score_rec { y = i % 7; x = i } 3
      go (i + 1) (acc + out.sum + out.diff)
  go 0 0

type Box2 = Box2 Int Int

step_ctor : Box2 -> Int -> Box2
let rec step_ctor b n =
  match b with
  | Box2 u v ->
    if n == 0 then
      Box2 u v
    else
      step_ctor (Box2 (u + 2) (v + 1)) (n - 1)

run_ctor_loop : Int -> Int
let run_ctor_loop n =
  match step_ctor (Box2 1 2) n with
  | Box2 u v -> u + v

make_with_heap : Int -> (Int, String)
let make_with_heap n =
  let label = show n ++ "-heap-field"
  if n < 0 then (0 - n, label) else (n * 2, label)

run_unused_heap_field : Int -> Int
let run_unused_heap_field n =
  let (val, _) = make_with_heap n
  val + 1

dup_and_escape : (Int, Int) -> Int -> ((Int, Int), Int)
let dup_and_escape p k =
  let (a, b) = p
  if k == 0 then ((a, b), a + b) else ((a + k, b + k), a * b)

run_aliasing_and_escape : Int -> Int
let run_aliasing_and_escape n =
  let shared = (n, n + 1)
  let (p1, s1) = dup_and_escape shared 2
  let (p2, s2) = dup_and_escape shared 0
  let (x1, y1) = p1
  let (x2, y2) = p2
  x1 + y1 + x2 + y2 + s1 + s2

fail_on_zero : (Int, String) -> Int -> (Int, String)
let fail_on_zero p d =
  let (v, s) = p
  let q = Int.unsafe_div v d
  (q + 1, s)

run_error_unwind : Int -> Int
let run_error_unwind d =
  let tag = show d ++ "-unwind"
  let (q, _) = fail_on_zero (100, tag) d
  q
"#;

#[test]
fn scalarized_tuple_arg_and_return_loop_zero_allocations() {
    let entry = Name::new("Scalarize", "run_tuple_loop");
    let prog = lower(SCALARIZE_SRC, &[&entry]);
    let prep = engine::prepare(&prog, &entry).expect("prepare");
    assert!(
        prep.stats().return_multi > 0,
        "expected ReturnMulti for step_tuple: {:?}",
        prep.stats()
    );

    let ref_s = run_ref(&prog, &entry, vec![Value::Int(50)]);
    let ref_b = run_ref(&prog, &entry, vec![Value::Int(4_000)]);
    let (out_s, stats_s, m_s) = run_engine(&prep, vec![Value::Int(50)]);
    let (out_b, stats_b, m_b) = run_engine(&prep, vec![Value::Int(4_000)]);
    let (ff_b, m_ff) = run_guard_fail(&prep, vec![Value::Int(4_000)]);

    assert_eq!(out_s, ref_s);
    assert_eq!(out_b, ref_b);
    assert_eq!(ff_b, ref_b);
    assert_eq!(m_b.guard_fallbacks, 0);
    assert!(m_ff.guard_fallbacks >= 1);
    assert_eq!(
        stats_b.allocations, stats_s.allocations,
        "scalarized tuple loop must allocate 0 tuples per iteration: small={stats_s:?} big={stats_b:?}"
    );
    assert_eq!(m_b.frames, m_s.frames);
}

#[test]
fn scalarized_record_arg_and_return_zero_allocations() {
    let entry = Name::new("Scalarize", "run_record_loop");
    let prog = lower(SCALARIZE_SRC, &[&entry]);
    let prep = engine::prepare(&prog, &entry).expect("prepare");
    assert!(
        prep.stats().return_multi > 0,
        "expected ReturnMulti for score_rec: {:?}",
        prep.stats()
    );

    let ref_s = run_ref(&prog, &entry, vec![Value::Int(50)]);
    let ref_b = run_ref(&prog, &entry, vec![Value::Int(2_000)]);
    let (out_s, stats_s, m_s) = run_engine(&prep, vec![Value::Int(50)]);
    let (out_b, stats_b, m_b) = run_engine(&prep, vec![Value::Int(2_000)]);
    let (ff_b, m_ff) = run_guard_fail(&prep, vec![Value::Int(2_000)]);

    assert_eq!(out_s, ref_s);
    assert_eq!(out_b, ref_b);
    assert_eq!(ff_b, ref_b);
    assert_eq!(m_b.guard_fallbacks, 0);
    assert!(m_ff.guard_fallbacks >= 2_000);
    assert_eq!(
        stats_b.allocations, stats_s.allocations,
        "scalarized record arg+return must allocate 0 records per iteration: small={stats_s:?} big={stats_b:?}"
    );
    let _ = m_s;
}

#[test]
fn scalarized_tagged_ctor_arg_and_return_zero_allocations() {
    let entry = Name::new("Scalarize", "run_ctor_loop");
    let prog = lower(SCALARIZE_SRC, &[&entry]);
    let prep = engine::prepare(&prog, &entry).expect("prepare");
    assert!(
        prep.stats().return_multi > 0,
        "expected ReturnMulti for step_ctor: {:?}",
        prep.stats()
    );

    let ref_s = run_ref(&prog, &entry, vec![Value::Int(50)]);
    let ref_b = run_ref(&prog, &entry, vec![Value::Int(3_000)]);
    let (out_s, stats_s, m_s) = run_engine(&prep, vec![Value::Int(50)]);
    let (out_b, stats_b, m_b) = run_engine(&prep, vec![Value::Int(3_000)]);
    let (ff_b, _) = run_guard_fail(&prep, vec![Value::Int(3_000)]);

    assert_eq!(out_s, ref_s);
    assert_eq!(out_b, ref_b);
    assert_eq!(ff_b, ref_b);
    assert_eq!(m_b.guard_fallbacks, 0);
    assert_eq!(
        stats_b.allocations, stats_s.allocations,
        "scalarized tagged ctor loop must allocate 0 objects per iteration: small={stats_s:?} big={stats_b:?}"
    );
    assert_eq!(m_b.frames, m_s.frames);
}

#[test]
fn scalarized_unused_heap_field_aliasing_escape_and_unwind_leak_free() {
    // 1. Unused heap String returned via ReturnMulti drops cleanly on both hit and ForceFail.
    let e_unused = Name::new("Scalarize", "run_unused_heap_field");
    let p_unused = lower(SCALARIZE_SRC, &[&e_unused]);
    let prep_unused = engine::prepare(&p_unused, &e_unused).expect("prepare unused");
    assert!(prep_unused.stats().return_multi > 0);
    let r_unused = run_ref(&p_unused, &e_unused, vec![Value::Int(42)]);
    let (o_unused, _, m_unused) = run_engine(&prep_unused, vec![Value::Int(42)]);
    let (ff_unused, m_ff) = run_guard_fail(&prep_unused, vec![Value::Int(42)]);
    assert_eq!(o_unused, r_unused);
    assert_eq!(ff_unused, r_unused);
    assert_eq!(m_unused.guard_fallbacks, 0);
    assert!(m_ff.guard_fallbacks >= 1);

    // 2. Shared/aliased tuple passed to multiple calls + returned inside nested tuple.
    let e_alias = Name::new("Scalarize", "run_aliasing_and_escape");
    let p_alias = lower(SCALARIZE_SRC, &[&e_alias]);
    let prep_alias = engine::prepare(&p_alias, &e_alias).expect("prepare alias");
    let r_alias = run_ref(&p_alias, &e_alias, vec![Value::Int(7)]);
    let (o_alias, _, _) = run_engine(&prep_alias, vec![Value::Int(7)]);
    let (ff_alias, _) = run_guard_fail(&prep_alias, vec![Value::Int(7)]);
    assert_eq!(o_alias, r_alias);
    assert_eq!(ff_alias, r_alias);

    // 3. Defect inside scalarized arg+return callee unwinds heap String with zero leaks.
    let e_err = Name::new("Scalarize", "run_error_unwind");
    let p_err = lower(SCALARIZE_SRC, &[&e_err]);
    let prep_err = engine::prepare(&p_err, &e_err).expect("prepare err");
    let r_ok = run_ref(&p_err, &e_err, vec![Value::Int(4)]);
    let (o_ok, _, _) = run_engine(&prep_err, vec![Value::Int(4)]);
    assert_eq!(o_ok, r_ok);

    let mut h1 = Heap::new();
    let (out_fail, _) = execute_prepared_outcome_measured(
        &mut h1,
        &prep_err,
        vec![Value::Int(0)],
        500_000,
        HostMode::Deterministic,
    );
    assert!(matches!(out_fail.outcome, ProgramOutcome::Failed(_)));
    let _ = out_fail.outcome.release(&mut h1);
    h1.finish().expect("unwind zero leaks");
}
