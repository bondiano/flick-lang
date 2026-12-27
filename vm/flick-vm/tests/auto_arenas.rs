//! Integration, parity, edge-case, and A/B benchmark tests for `#2564`:
//! inferred bounded scratch arenas in the Engine register VM.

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
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::verify_bytecode;
use flick_vm::session::render_value;

struct VirtualHost {
    src: String,
}

impl project::Host for VirtualHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/virtual/AutoArenas.fl") {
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
    let path = PathBuf::from("/virtual/AutoArenas.fl");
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
    let report = reference::execute_program_outcome(&mut heap, program, entry, args, 80_000_000);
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
        80_000_000,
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
        80_000_000,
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

fn opts_disabled() -> PrepareOpts {
    PrepareOpts {
        auto_arenas: false,
        ..PrepareOpts::all()
    }
}

const WORKLOAD_SRC: &str = r#"
module AutoArenas exposing (
  parse_batch_rec,
  parse_batch_while,
  parse_extract_token,
  parse_mixed_child,
  parse_error_stages,
  run_suspend_and_scoped,
  run_escape_closure_and_ref,
  parse_with_spike
)

import Effect.Concurrency
import Ref
import Scope
import String

type JVal =
  | JLeaf Int String
  | JPair String JVal JVal

type error ParseErr = ParseErr Int

effect Tick =
  control step : Int ->{} Int

score_tree : JVal -> Int
let rec score_tree v =
  match v with
  | JLeaf n t -> n + String.length t
  | JPair k l r -> String.length k + score_tree l + score_tree r

parse_step : Int -> Int -> Int -> Int
let rec parse_step i n acc =
  if i >= n then acc
  else
    let id_s = show i
    let raw = "{\"req\":" ++ id_s ++ ",\"op\":\"parse\"}"
    let tok = String.slice 2 5 raw
    let l1 = JLeaf i raw
    let l2 = JLeaf 7 tok
    let ast = JPair "root" l1 l2
    let sc = score_tree ast
    parse_step (i + 1) n (acc + sc)

parse_batch_rec : Int -> Int
let parse_batch_rec n = parse_step 0 n 0

parse_batch_while : Int -> Int
let parse_batch_while n =
  let mut i = 0
  let mut acc = 0
  while i < n do
    let raw = "{\"req\":" ++ show i ++ ",\"op\":\"parse\"}"
    let l1 = JLeaf i raw
    let l2 = JLeaf 3 "ok"
    let ast = JPair "hdr" l1 l2
    acc = acc + score_tree ast
    i = i + 1
  acc

parse_extract_token : Int -> String
let parse_extract_token seed =
  let seed_str = "TOKEN_0123456789abcdef0123456789abcdef0123456789abcdef"
  let big = seed_str ++ seed_str ++ seed_str ++ seed_str
  let n1 = JLeaf seed big
  let n2 = JLeaf 1 "meta"
  let ast = JPair "req" n1 n2
  let _chk = score_tree ast
  String.slice 0 6 big

parse_mixed_child : String -> Int
let parse_mixed_child caller_tag =
  let tmp = "hdr:" ++ show 42
  let l1 = JLeaf 10 tmp
  let l2 = JLeaf 20 caller_tag
  let root = JPair caller_tag l1 l2
  score_tree root + String.length tmp

parse_stage_inner : Int -> String ->{; ParseErr} Int
let parse_stage_inner stage caller_tag =
  if stage == 0 then Fail.fail (ParseErr 100)
  else
    let l1 = JLeaf 1 "a"
    if stage == 1 then Fail.fail (ParseErr (101 + score_tree l1))
    else
      let l2 = JLeaf 2 caller_tag
      if stage == 2 then Fail.fail (ParseErr (102 + score_tree l2))
      else
        let root = JPair caller_tag l1 l2
        if stage == 3 then Fail.fail (ParseErr (103 + score_tree root))
        else score_tree root

parse_error_stages : Int -> Int
let parse_error_stages k =
  let tag = "err-" ++ show k
  let mut sum = 0
  let mut s = 0
  while s <= 4 do
    let v =
      try parse_stage_inner s tag with
      | ParseErr code -> code
    sum = sum + v
    s = s + 1
  sum

run_suspend_and_scoped : Int ->{State, Async} Int
let run_suspend_and_scoped n =
  let log = Ref.make 0
  let scoped_res =
    Scope.run (fun _ ->
      Scope.add_finalizer (task { Ref.set log (Ref.get log * 10 + 1) })
      Scope.add_finalizer (task { Ref.set log (Ref.get log * 10 + 2) })
      let susp =
        try
          let mut acc = 0
          let mut i = 0
          while i < n do
            let v = Tick.step i
            let node = JLeaf v ("s" ++ show i)
            let pair = JPair "t" node (JLeaf 1 "k")
            acc = acc + score_tree pair
            i = i + 1
          acc
        with
        | Tick.step d ->
          if d == 5 then 777 else resume (d + 1)
      let raced = Effect.Concurrency.race_all [
        task { parse_batch_rec 12 },
        task { parse_batch_rec 20 }
      ]
      susp + raced
    )
  scoped_res * 100 + Ref.get log

make_captured_closure : Int -> (Int -> Int)
let make_captured_closure k =
  let node = JLeaf k ("cap:" ++ show k)
  let root = JPair "env" node (JLeaf 1 "z")
  fun x -> x + score_tree root

run_escape_closure_and_ref : Int ->{State} Int
let run_escape_closure_and_ref k =
  let f = make_captured_closure k
  let box_ref = Ref.make (JLeaf 0 "init")
  let stored = JPair "ref" (JLeaf k "v") (JLeaf 2 "w")
  Ref.set box_ref stored
  f 10 + score_tree (Ref.get box_ref)

build_spike_depth : Int -> JVal -> Int
let rec build_spike_depth rem acc_node =
  if rem <= 0 then score_tree acc_node
  else
    let next = JPair "sp" (JLeaf rem "payload") acc_node
    build_spike_depth (rem - 1) next

parse_spike_loop : Int -> Int -> Int -> Int -> Int
let rec parse_spike_loop i n spike_at acc =
  if i >= n then acc
  else
    let delta =
      if i == spike_at then
        let seed_leaf = JLeaf 1 "big"
        let n0 = JPair "s" seed_leaf (JLeaf 2 "x")
        let n1 = JPair "s" n0 (JLeaf 3 "y")
        let n2 = JPair "s" n1 (JLeaf 4 "z")
        score_tree n2 + build_spike_depth 800 (JLeaf i "base")
      else
        let l1 = JLeaf i ("req:" ++ show i)
        let l2 = JLeaf 5 "ok"
        let ast = JPair "sm" l1 l2
        score_tree ast
    parse_spike_loop (i + 1) n spike_at (acc + delta)

parse_with_spike : Int -> Int -> Int
let parse_with_spike n spike_at = parse_spike_loop 0 n spike_at 0
"#;

#[test]
fn prepending_to_a_list_in_a_cell_keeps_the_elements_alive_across_iterations() {
    let src = r#"
module AutoArenas exposing (prepend)

prepend : Int -> Int
let prepend n =
  let mut xs = []
  let mut i = 0
  while i < n do
    xs = [(i, show i)] ++ xs
    i = i + 1
  if xs == [(2, "2"), (1, "1"), (0, "0")] then 1 else 0
"#;
    let entry = Name::new("AutoArenas", "prepend");
    let program = lower(src, &[&entry]);
    let prepared = engine::prepare(&program, &entry).expect("prepare");
    verify_bytecode(&prepared).expect("verify bytecode");
    assert_eq!(run_ref(&program, &entry, vec![Value::Int(3)]), "1");
    assert_eq!(run_engine(&prepared, vec![Value::Int(3)]).0, "1");
}

#[test]
fn request_parser_rec_and_while_match_reference_and_skip_rc_traffic() {
    for (fn_name, n) in [("parse_batch_rec", 120), ("parse_batch_while", 80)] {
        let entry = Name::new("AutoArenas", fn_name);
        let prog = lower(WORKLOAD_SRC, &[&entry]);
        let prep_off =
            engine::prepare_with_opts(&prog, &entry, None, opts_disabled()).expect("off");
        let prep_on = engine::prepare(&prog, &entry).expect("on");
        verify_bytecode(&prep_on).expect("verify bytecode");

        assert_eq!(prep_off.arena_report.admitted_functions, 0);
        assert!(
            prep_on.arena_report.admitted_functions >= 1,
            "{fn_name} should admit >= 1 scratch arena function: {:?}",
            prep_on.arena_report
        );

        let expected = run_ref(&prog, &entry, vec![Value::Int(n)]);
        let (out_off, m_off) = run_engine(&prep_off, vec![Value::Int(n)]);
        let (out_on, m_on) = run_engine(&prep_on, vec![Value::Int(n)]);
        let (out_guard, _) = run_guard_fail(&prep_on, vec![Value::Int(n)]);

        assert_eq!(out_off, expected);
        assert_eq!(out_on, expected);
        assert_eq!(out_guard, expected);
        assert!(
            m_on.scratch_allocs >= u64::try_from(n).expect("positive n") * 2,
            "{fn_name} expected scratch allocs, got {m_on:?}"
        );
        assert!(
            m_on.scratch_rc_ops_skipped > 0,
            "{fn_name} expected skipped RC ops, got {m_on:?}"
        );
        assert!(
            m_on.heap_allocations < m_off.heap_allocations,
            "{fn_name} expected fewer ordinary heap allocs: on={} vs off={}",
            m_on.heap_allocations,
            m_off.heap_allocations
        );
    }
}

#[test]
fn small_slice_promotion_and_mixed_rc_child_finalization_free_to_zero() {
    let e_tok = Name::new("AutoArenas", "parse_extract_token");
    let prog_tok = lower(WORKLOAD_SRC, &[&e_tok]);
    let prep_tok = engine::prepare(&prog_tok, &e_tok).expect("prep tok");
    verify_bytecode(&prep_tok).expect("verify tok");
    let exp_tok = run_ref(&prog_tok, &e_tok, vec![Value::Int(9)]);
    let (out_tok, m_tok) = run_engine(&prep_tok, vec![Value::Int(9)]);
    let (out_ff, _) = run_guard_fail(&prep_tok, vec![Value::Int(9)]);
    assert_eq!(out_tok, exp_tok);
    assert_eq!(out_ff, exp_tok);
    assert_eq!(out_tok, "\"TOKEN_\"");
    assert!(m_tok.scratch_allocs >= 3);

    let e_mix = Name::new("AutoArenas", "parse_mixed_child");
    let prog_mix = lower(WORKLOAD_SRC, &[&e_mix]);
    let prep_mix = engine::prepare(&prog_mix, &e_mix).expect("prep mix");
    verify_bytecode(&prep_mix).expect("verify mix");

    let mut ref_heap = Heap::new();
    let tag_ref = ref_heap.alloc_utf16("caller-rc-header".encode_utf16().collect());
    let ref_rep = reference::execute_program_outcome(
        &mut ref_heap,
        &prog_mix,
        &e_mix,
        vec![tag_ref],
        5_000_000,
    );
    let ProgramOutcome::Returned(ref_v) = ref_rep.outcome else {
        panic!("ref mixed failed: {:?}", ref_rep.outcome);
    };
    let exp_mix = render_value(&ref_heap, &ref_v).expect("render");
    ref_heap.drop_value(ref_v).expect("drop");
    ref_heap.finish().expect("ref zero leaks");

    let mut eng_heap = Heap::new();
    let tag_eng = eng_heap.alloc_utf16("caller-rc-header".encode_utf16().collect());
    let (eng_rep, m_mix) = execute_prepared_outcome_measured(
        &mut eng_heap,
        &prep_mix,
        vec![tag_eng],
        5_000_000,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Returned(eng_v) = eng_rep.outcome else {
        panic!("engine mixed failed: {:?}", eng_rep.outcome);
    };
    let out_mix = render_value(&eng_heap, &eng_v).expect("render");
    eng_heap.drop_value(eng_v).expect("drop");
    eng_heap.finish().expect("engine mixed zero leaks");
    assert_eq!(out_mix, exp_mix);
    assert!(
        m_mix.scratch_finalizers_run >= 1,
        "mixed RC child must run LIFO scratch finalizer: {m_mix:?}"
    );
}

#[test]
fn errors_at_every_stage_suspension_cancel_race_escape_and_spike_recovery_stay_sound() {
    for (fn_name, ints) in [
        ("parse_error_stages", vec![7]),
        ("run_suspend_and_scoped", vec![10]),
        ("run_escape_closure_and_ref", vec![11]),
        ("parse_with_spike", vec![30, 10]),
    ] {
        let entry = Name::new("AutoArenas", fn_name);
        let prog = lower(WORKLOAD_SRC, &[&entry]);
        let prep_off =
            engine::prepare_with_opts(&prog, &entry, None, opts_disabled()).expect("off");
        let prep_on = engine::prepare(&prog, &entry).expect("on");
        verify_bytecode(&prep_on).expect("verify");

        let mk_args = || ints.iter().copied().map(Value::Int).collect();
        let expected = run_ref(&prog, &entry, mk_args());
        let (out_off, _) = run_engine(&prep_off, mk_args());
        let (out_on, m_on) = run_engine(&prep_on, mk_args());
        let (out_guard, _) = run_guard_fail(&prep_on, mk_args());

        assert_eq!(out_off, expected, "{fn_name} off mismatch");
        assert_eq!(out_on, expected, "{fn_name} on mismatch");
        assert_eq!(out_guard, expected, "{fn_name} guard-fail mismatch");

        if fn_name == "parse_with_spike" {
            assert!(
                m_on.scratch_scope_resets >= 25,
                "spike loop must reuse scratch scope across iterations: {m_on:?}"
            );
        }
    }
}

#[test]
fn flat_heap_scratch_spike_slab_frees_immediately_on_reset() {
    use flick_vm_core::flat::{FlatHeap, FlatVal, intern_tag};

    let mut heap = FlatHeap::new();
    let tag = intern_tag("SpikeNode");
    let sid = heap.push_scratch_scope();

    // Small steady-state request: fits in initial 1 KiB slab (no spike).
    let small = heap.alloc_scratch_tagged(
        sid,
        tag,
        2,
        &[FlatVal::from_int(1), FlatVal::from_int(2)],
        false,
    );
    assert!(small.is_ptr());
    heap.reset_scratch_scope(sid).expect("reset small");
    let st_small = heap.scratch_stats();
    assert_eq!(st_small.spike_slabs_freed, 0);
    assert!(st_small.live_scratch_bytes <= 2048);

    // Large spike (> 32,768 words = 256 KiB retained cap): allocates spike slabs.
    let big_fields = vec![FlatVal::from_int(42); 16];
    for _ in 0..2500 {
        let _ = heap.alloc_scratch_tagged(sid, tag, 16, &big_fields, false);
    }
    assert!(heap.scratch_stats().live_scratch_bytes > 256 * 1024);

    // Reset immediately returns spike slabs back to FlatHeap!
    heap.reset_scratch_scope(sid).expect("reset after spike");
    let st_after = heap.scratch_stats();
    assert!(
        st_after.spike_slabs_freed >= 1,
        "expected oversized spike slabs freed on reset: {st_after:?}"
    );
    assert!(
        st_after.live_scratch_bytes <= 256 * 1024,
        "retained scratch bytes must drop back under 256 KiB cap: {st_after:?}"
    );

    heap.pop_scratch_scope(sid).expect("pop scope");
    assert_eq!(heap.scratch_stats().live_scratch_bytes, 0);
    heap.finish().expect("zero leaks");
}

#[test]
#[ignore = "opt-in A/B measurement harness for docs/backends/auto-arenas.md"]
fn measure_vm_auto_arenas_before_after() {
    use std::time::Instant;

    fn read_vm_hwm_kb() -> u64 {
        fs::read_to_string("/proc/self/status")
            .ok()
            .and_then(|s| {
                s.lines()
                    .find(|l| l.starts_with("VmHWM:"))
                    .and_then(|l| l.split_whitespace().nth(1)?.parse::<u64>().ok())
            })
            .unwrap_or(0)
    }

    for (fn_name, ints) in [
        ("parse_batch_rec", &[10_000_i32][..]),
        ("parse_batch_while", &[10_000_i32][..]),
        ("parse_with_spike", &[200_i32, 50_i32][..]),
    ] {
        let entry = Name::new("AutoArenas", fn_name);
        let prog = lower(WORKLOAD_SRC, &[&entry]);
        for (label, opts) in [
            ("disabled", opts_disabled()),
            ("enabled", PrepareOpts::all()),
        ] {
            let tp = Instant::now();
            let prep = engine::prepare_with_opts(&prog, &entry, None, opts).expect("prep");
            let prep_us = tp.elapsed().as_micros();

            let args: Vec<Value> = ints.iter().copied().map(Value::Int).collect();
            let tr = Instant::now();
            let (out, m) = run_engine(&prep, args);
            let run_us = tr.elapsed().as_micros();
            let hwm_kb = read_vm_hwm_kb();
            let r = prep.arena_report;
            eprintln!(
                "VM_ARENA [{fn_name} / {label}]: prep_us={prep_us} run_us={run_us} out={out} admitted_fns={} admitted_sites={} fin_sites={} skipped_esc={} skipped_eff={} fast_skip={} heap_allocs={} heap_dups={} heap_drops={} peak_heap_bytes={} scratch_allocs={} scratch_resets={} rc_skips={} fin_run={} spike_freed={} peak_scratch={} vm_hwm_kb={hwm_kb}",
                r.admitted_functions,
                r.admitted_sites,
                r.finalizable_sites,
                r.skipped_escaping_sites,
                r.skipped_effectful_or_complex,
                r.fast_skipped_functions,
                m.heap_allocations,
                m.heap_dups,
                m.heap_drops,
                m.heap_peak_live_bytes,
                m.scratch_allocs,
                m.scratch_scope_resets,
                m.scratch_rc_ops_skipped,
                m.scratch_finalizers_run,
                m.scratch_spike_slabs_freed,
                m.scratch_peak_bytes,
            );
        }
    }
}
