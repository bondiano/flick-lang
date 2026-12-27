//! Integration and differential tests for `#2560`: bounded closure-family
//! defunctionalization in the Engine register VM (`opt_defunc.rs`).

use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::{
    self, EngineMetrics, PrepareOpts, Prepared, execute_prepared_outcome_measured,
    execute_prepared_outcome_with_guard_fail,
};
use flick_vm::reference::{self, Error, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::verify_bytecode;
use flick_vm::session::render_value;

struct VirtualHost {
    src: String,
}

impl project::Host for VirtualHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/virtual/Defunc.fl") {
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
    let path = PathBuf::from("/virtual/Defunc.fl");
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
    let rendered = render_value(&heap, &val).expect("render reference");
    heap.drop_value(val).expect("drop reference");
    heap.finish().expect("reference zero leaks");
    rendered
}

fn run_engine(prepared: &Prepared, args: Vec<Value>) -> (String, EngineMetrics) {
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
    heap.finish().expect("engine zero leaks");
    (rendered, metrics)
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

const DEFUNC_SRC: &str = r#"
module Defunc exposing (
  run_branch_loop,
  run_factory_worker,
  run_exc_and_suspend,
  run_fallbacks,
  run_five_way
)

import Ref
import String

effect Tick =
  control bump : Int ->{} Int

type error Boom = Boom Int

run_branch_loop : Bool -> Int -> Int ->{State} Int
let run_branch_loop cond bias n =
  let hits = Ref.make 0
  let f =
    if cond then
      Ref.set hits (Ref.get hits + 1)
      let tag = show bias ++ "abc"
      fun x -> x + String.length tag
    else
      Ref.set hits (Ref.get hits + 10)
      fun x -> x * 2 + bias
  let mut acc = 0
  let mut i = 0
  while i < n do
    acc = acc + f i
    i = i + 1
  acc * 100 + Ref.get hits

choose_mapper : Bool -> Int -> (Int -> Int)
let choose_mapper cond bias =
  if cond then
    (+ bias)
  else
    (* 2)

fold_n : (Int -> Int) -> Int -> Int -> Int
let rec fold_n f n acc =
  if n <= 0 then acc else fold_n f (n - 1) (acc + f n)

run_factory_worker : Bool -> Int -> Int -> Int
let run_factory_worker cond bias n =
  let f = choose_mapper cond bias
  fold_n f n 0

run_exc_and_suspend : Bool -> Int ->{} Int
let run_exc_and_suspend use_exc n =
  try
    let f =
      if use_exc then
        fun x ->
          if x % 3 == 0 then Fail.fail (Boom (x + 1)) else x * 2
      else
        fun x ->
          let y = Tick.bump x
          y + 10
    let mut acc = 0
    let mut i = 0
    while i < n do
      let v =
        try f i with
        | Boom b -> b
      acc = acc + v
      i = i + 1
    acc
  with
  | Tick.bump d -> resume (d + 1)

make_escaping : Bool -> Int -> (Int -> Int)
let make_escaping cond k =
  let f =
    if cond then (+ k) else (* 3)
  f

apply_opaque : Bool -> (Int -> Int)^{} -> Int -> Int
let apply_opaque cond cb x =
  let f =
    if cond then (+ 7) else cb
  f x

run_fallbacks : Bool -> Int -> Int
let run_fallbacks cond n =
  let esc = make_escaping cond 5
  let opq = apply_opaque cond (+ 11) n
  step_rec : Int -> Int
  let rec step_rec k =
    if k <= 0 then 0 else k + step_rec (k - 1)
  let rec_f = if cond then step_rec else (* 4)
  esc n + opq + rec_f 5

run_five_way : Int -> Int -> Int
let run_five_way sel n =
  let f =
    if sel == 0 then (+ 1)
    else if sel == 1 then (+ 2)
    else if sel == 2 then (+ 3)
    else if sel == 3 then (+ 4)
    else (+ 5)
  let mut acc = 0
  let mut i = 0
  while i < n do
    acc = acc + f i
    i = i + 1
  acc
"#;

#[test]
fn two_way_runtime_branch_loop_eliminates_indirect_apply_and_evaluates_captures_once() {
    let entry = Name::new("Defunc", "run_branch_loop");
    let prog = lower(DEFUNC_SRC, &[&entry]);
    let opts_off = PrepareOpts {
        defunc_closures: false,
        ..PrepareOpts::all()
    };
    let prep_off = engine::prepare_with_opts(&prog, &entry, None, opts_off).expect("prep off");
    let prep_on = engine::prepare(&prog, &entry).expect("prep on");
    verify_bytecode(&prep_on).expect("verify defunc bytecode");

    for cond in [false, true] {
        let mk_small = || vec![Value::Bool(cond), Value::Int(3), Value::Int(10)];
        let mk_big = || vec![Value::Bool(cond), Value::Int(3), Value::Int(510)];
        let expected = run_ref(&prog, &entry, mk_big());
        let (_, m_off_small) = run_engine(&prep_off, mk_small());
        let (out_off, m_off_big) = run_engine(&prep_off, mk_big());
        let (_, m_on_small) = run_engine(&prep_on, mk_small());
        let (out_on, m_on_big) = run_engine(&prep_on, mk_big());
        let (out_guard, m_guard) = run_guard_fail(&prep_on, mk_big());

        assert_eq!(out_off, expected);
        assert_eq!(out_on, expected);
        assert_eq!(out_guard, expected);
        assert_eq!(
            m_off_big.indirect_applies - m_off_small.indirect_applies,
            500,
            "baseline without defunc should execute 500 indirect applies across 500 iterations"
        );
        assert_eq!(
            m_on_big.indirect_applies - m_on_small.indirect_applies,
            0,
            "defunctionalized loop must execute 0 per-iteration indirect applies (cond={cond})"
        );
        assert_eq!(
            m_on_big.guard_fallbacks, 0,
            "chained GuardInlined dispatch must report 0 fallbacks (cond={cond})"
        );
        if !cond {
            assert!(
                m_on_big.frames < m_off_big.frames,
                "splicing pure scalar arm must eliminate per-iteration frames ({} vs {})",
                m_on_big.frames,
                m_off_big.frames
            );
        }
        assert!(
            m_guard.guard_fallbacks >= 500,
            "forced guard fallback must exercise generic Apply path"
        );
    }

    // Exact-once capture evaluation check: lower 2 digits encode `hits` (1 vs 10).
    let (out_true, _) = run_engine(
        &prep_on,
        vec![Value::Bool(true), Value::Int(3), Value::Int(500)],
    );
    let (out_false, _) = run_engine(
        &prep_on,
        vec![Value::Bool(false), Value::Int(3), Value::Int(500)],
    );
    assert!(out_true.ends_with("01"), "expected hits==1, got {out_true}");
    assert!(
        out_false.ends_with("10"),
        "expected hits==10, got {out_false}"
    );

    // Out-of-fuel mid-loop cleanup must stay leak-free.
    let mut heap = Heap::new();
    let (report, _) = execute_prepared_outcome_measured(
        &mut heap,
        &prep_on,
        vec![Value::Bool(true), Value::Int(3), Value::Int(500)],
        400,
        HostMode::Deterministic,
    );
    assert!(matches!(
        report.outcome,
        ProgramOutcome::Fault(Error::OutOfFuel)
    ));
    heap.finish().expect("zero leaks on OutOfFuel");
}

#[test]
fn factory_helper_and_recursive_worker_defunctionalize_cleanly() {
    let entry = Name::new("Defunc", "run_factory_worker");
    let prog = lower(DEFUNC_SRC, &[&entry]);
    let opts_off = PrepareOpts {
        defunc_closures: false,
        ..PrepareOpts::all()
    };
    let prep_off = engine::prepare_with_opts(&prog, &entry, None, opts_off).expect("prep off");
    let prep_on = engine::prepare(&prog, &entry).expect("prep on");
    verify_bytecode(&prep_on).expect("verify factory worker bytecode");

    for cond in [false, true] {
        let mk_args = || vec![Value::Bool(cond), Value::Int(7), Value::Int(500)];
        let expected = run_ref(&prog, &entry, mk_args());
        let (out_off, m_off) = run_engine(&prep_off, mk_args());
        let (out_on, m_on) = run_engine(&prep_on, mk_args());
        let (out_guard, m_guard) = run_guard_fail(&prep_on, mk_args());

        assert_eq!(out_off, expected);
        assert_eq!(out_on, expected);
        assert_eq!(out_guard, expected);
        assert!(
            m_off.indirect_applies >= 500,
            "baseline should execute >= 500 indirect applies, got {}",
            m_off.indirect_applies
        );
        assert_eq!(
            m_on.indirect_applies, 0,
            "defunctionalized factory+worker must execute 0 indirect applies (cond={cond})"
        );
        assert!(
            m_on.frames < m_off.frames,
            "splicing both pure factory arms must eliminate per-iteration frames ({} vs {})",
            m_on.frames,
            m_off.frames
        );
        assert_eq!(m_on.guard_fallbacks, 0);
        assert!(m_guard.guard_fallbacks >= 500);
    }
}

#[test]
fn exceptions_and_effect_suspension_reach_exact_handlers_through_defunc() {
    let entry = Name::new("Defunc", "run_exc_and_suspend");
    let prog = lower(DEFUNC_SRC, &[&entry]);
    let opts_off = PrepareOpts {
        defunc_closures: false,
        ..PrepareOpts::all()
    };
    let prep_off = engine::prepare_with_opts(&prog, &entry, None, opts_off).expect("prep off");
    let prep_on = engine::prepare(&prog, &entry).expect("prep on");
    verify_bytecode(&prep_on).expect("verify exc+suspend bytecode");

    for use_exc in [true, false] {
        let mk_args = || vec![Value::Bool(use_exc), Value::Int(60)];
        let expected = run_ref(&prog, &entry, mk_args());
        let (out_off, m_off) = run_engine(&prep_off, mk_args());
        let (out_on, m_on) = run_engine(&prep_on, mk_args());
        let (out_guard, _) = run_guard_fail(&prep_on, mk_args());

        assert_eq!(out_off, expected);
        assert_eq!(out_on, expected);
        assert_eq!(out_guard, expected);
        assert_eq!(
            m_off.indirect_applies - m_on.indirect_applies,
            60,
            "non-pure family arms must eliminate all 60 loop indirect applies (use_exc={use_exc}, off={}, on={})",
            m_off.indirect_applies,
            m_on.indirect_applies
        );
        assert_eq!(m_on.guard_fallbacks, 0);
    }
}

#[test]
fn escaping_opaque_recursive_and_five_way_families_preserve_exact_semantics() {
    let entry_fb = Name::new("Defunc", "run_fallbacks");
    let prog_fb = lower(DEFUNC_SRC, &[&entry_fb]);
    let prep_fb = engine::prepare(&prog_fb, &entry_fb).expect("prep fb");
    verify_bytecode(&prep_fb).expect("verify fb bytecode");

    for cond in [false, true] {
        let mk_args = || vec![Value::Bool(cond), Value::Int(12)];
        let expected = run_ref(&prog_fb, &entry_fb, mk_args());
        let (out_on, _) = run_engine(&prep_fb, mk_args());
        let (out_ff, _) = run_guard_fail(&prep_fb, mk_args());
        assert_eq!(out_on, expected);
        assert_eq!(out_ff, expected);
    }

    let entry_five = Name::new("Defunc", "run_five_way");
    let prog_five = lower(DEFUNC_SRC, &[&entry_five]);
    let prep_five = engine::prepare(&prog_five, &entry_five).expect("prep five");
    verify_bytecode(&prep_five).expect("verify five bytecode");

    for sel in 0..5 {
        let mk_args = || vec![Value::Int(sel), Value::Int(40)];
        let expected = run_ref(&prog_five, &entry_five, mk_args());
        let (out_on, m_on) = run_engine(&prep_five, mk_args());
        assert_eq!(out_on, expected);
        assert_eq!(
            m_on.indirect_applies, 40,
            "5-way closure family (> MAX_VM_FAMILY_SIZE=4) must decline cleanly"
        );
    }
}

#[test]
#[ignore = "opt-in measurement harness for docs/backends/defunctionalization.md"]
fn measure_vm_defunc_before_after() {
    use std::time::Instant;
    let opts_off = PrepareOpts {
        defunc_closures: false,
        ..PrepareOpts::all()
    };
    for (label, fn_name, cases) in [
        (
            "branch_loop(10k)",
            "run_branch_loop",
            vec![
                ("cond=false", vec![false, false], 10_000),
                ("cond=true", vec![true, false], 10_000),
            ],
        ),
        (
            "factory_worker(10k)",
            "run_factory_worker",
            vec![
                ("cond=false", vec![false, true], 10_000),
                ("cond=true", vec![true, true], 10_000),
            ],
        ),
    ] {
        let entry = Name::new("Defunc", fn_name);
        let prog = lower(DEFUNC_SRC, &[&entry]);
        let t0 = Instant::now();
        let prep_off = engine::prepare_with_opts(&prog, &entry, None, opts_off).expect("off");
        let prep_off_us = t0.elapsed().as_micros();
        let t1 = Instant::now();
        let prep_on = engine::prepare(&prog, &entry).expect("on");
        let prep_on_us = t1.elapsed().as_micros();
        let st_off = prep_off.stats();
        let st_on = prep_on.stats();
        eprintln!(
            "VM {label}: instrs {} -> {} (guard_inlined {} -> {}), prep {}us -> {}us",
            st_off.instructions,
            st_on.instructions,
            st_off.guard_inlined,
            st_on.guard_inlined,
            prep_off_us,
            prep_on_us
        );
        for (cname, flags, n) in cases {
            let mk = || vec![Value::Bool(flags[0]), Value::Int(7), Value::Int(n)];
            let t_off = Instant::now();
            let (_, m_off) = run_engine(&prep_off, mk());
            let d_off = t_off.elapsed().as_micros();
            let t_on = Instant::now();
            let (_, m_on) = run_engine(&prep_on, mk());
            let d_on = t_on.elapsed().as_micros();
            eprintln!(
                "  {cname}: applies {} -> {}, frames {} -> {}, dispatches {} -> {}, fallbacks {}, time {}us -> {}us",
                m_off.indirect_applies,
                m_on.indirect_applies,
                m_off.frames,
                m_on.frames,
                m_off.dispatches,
                m_on.dispatches,
                m_on.guard_fallbacks,
                d_off,
                d_on
            );
        }
    }
}
