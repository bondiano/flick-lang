//! Regression tests for #1856: O(1) amortized native VM `Queue` operations,
//! constant instructions/item scaling across Reference and Engine, bounded
//! blocking/strategies/FIFO/cancellation semantics, sandbox byte limits, and
//! warm-image rejection.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::slice;
use std::time::Instant;

use flick_core::diagnostics::Severity;
use flick_core::ir::Lit;
use flick_core::ir::memory::{
    AsyncIntrinsic, Block, Exit, Function, Global, Instruction, Intrinsic, Name, Operation,
    Program, QueueIntrinsic,
};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::{self, EngineMetrics, PrepareOpts, execute_prepared_outcome_measured};
use flick_vm::reference::{self, Error, Heap, HostMode, LimitKind, ProgramOutcome, Stats, Value};
use flick_vm::sandbox::{ResourceLimits, SandboxConfig};
use flick_vm::session::{EvalOutcome, VmSession};

struct StdOnlyHost {
    path: PathBuf,
    bytes: Vec<u8>,
}

impl project::Host for StdOnlyHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == self.path {
            return Ok(self.bytes.clone());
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

fn lower_module(src: &str, roots: &[&Name]) -> Program {
    let virtual_path = PathBuf::from("/virtual/QueuePerf.fl");
    let host = StdOnlyHost {
        path: virtual_path.clone(),
        bytes: src.as_bytes().to_vec(),
    };
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(&host, &mut sources, None, &[virtual_path]);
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

fn expected_mod7_sum(n: i32) -> i32 {
    let full = n / 7;
    let rem = n % 7;
    full * 21 + (rem * (rem - 1)) / 2
}

const REPRO_SRC: &str = r"
module Test.QueueRepro exposing (run)

import Queue

fill : Int -> Int -> Queue.Queue none Int ->{Async} Unit
let rec fill i n q =
  if i >= n then
    ()
  else
    let _ = Queue.offer i q
    fill (i + 1) n q

drain : Int -> Queue.Queue none Int ->{Async} Int
let rec drain acc q =
  match Queue.take q with
  | Some v -> drain (acc + (v % 7)) q
  | None -> acc

run : Int ->{State, Alloc, Async} Int
let run n =
  let q : Queue.Queue none Int = Queue.bounded n
  fill 0 n q
  let _ = Queue.end q
  drain 0 q
";

const PIPELINE_SRC: &str = r"
module Test.QueuePipeline exposing (run)

import Queue

unexpected : Failure e ->{} Unit
let unexpected _ = ()

produce : Int -> Int -> Queue.Queue none Int ->{State, Async} Unit
let rec produce i n q =
  if i >= n then
    let _ = Queue.end q
    ()
  else
    let _ = Queue.offer i q
    produce (i + 1) n q

consume : Int -> Queue.Queue none Int ->{Async} Int
let rec consume acc q =
  match Queue.take q with
  | Some v -> consume (acc + (v % 7)) q
  | None -> acc

run : Int ->{State, Alloc, Async} Int
let run n =
  let q : Queue.Queue none Int = Queue.bounded 1024
  scope s {
    let prod = Fiber.spawn s unexpected (task { produce 0 n q })
    let total = consume 0 q
    Fiber.join prod
    total
  }
";

const SEMANTICS_SRC: &str = r#"
module Test.QueueSemantics exposing (run)

import Queue
import Effect
import NonEmpty

type error Boom = Boom String

unexpected : Failure e ->{} Unit
let unexpected _ = ()

test_fifo_waiters : Unit ->{Alloc, Async} String
let test_fifo_waiters () =
  let q : Queue.Queue none Int = Queue.bounded 1
  let _ = Queue.offer 0 q
  let got = scope s {
    let p1 = Fiber.spawn s unexpected (task { Queue.offer 10 q })
    Effect.yield_now ()
    let p2 = Fiber.spawn s unexpected (task { Queue.offer 20 q })
    Effect.yield_now ()
    let p3 = Fiber.spawn s unexpected (task { Queue.offer 30 q })
    Effect.yield_now ()
    let a = Queue.take q
    let b = Queue.take q
    let c = Queue.take q
    let d = Queue.take q
    let ok1 = Fiber.join p1
    let ok2 = Fiber.join p2
    let ok3 = Fiber.join p3
    (a, b, c, d, ok1, ok2, ok3)
  }
  "fifo: " ++ show got

test_waiter_cancellation : Unit ->{State, Async} String
let test_waiter_cancellation () =
  let q : Queue.Queue none Int = Queue.bounded 1
  let _ = Queue.offer 1 q
  let res_offer = scope s {
    let f1 = Fiber.spawn s unexpected (task { Queue.offer 999 q })
    Effect.yield_now ()
    let f2 = Fiber.spawn s unexpected (task { Queue.offer 2 q })
    Effect.yield_now ()
    Fiber.interrupt f1
    Effect.yield_now ()
    let a = Queue.take q
    let b = Queue.take q
    let ok2 = Fiber.join f2
    let c = Queue.poll q
    (a, b, c, ok2)
  }
  let q2 : Queue.Queue none Int = Queue.bounded 2
  let res_take = scope s {
    let t1 = Fiber.spawn s unexpected (task { Queue.take q2 })
    Effect.yield_now ()
    Fiber.interrupt t1
    Effect.yield_now ()
    let _ = Queue.offer 7 q2
    Queue.take q2
  }
  "cancel_offer: " ++ show res_offer ++ "\ncancel_take: " ++ show res_take

test_strategies_and_zero_cap : Unit ->{State, Async} String
let test_strategies_and_zero_cap () =
  let d : Queue.Queue none Int = Queue.dropping 2
  let d_ok = (Queue.offer 1 d, Queue.offer 2 d, Queue.offer 3 d, Queue.is_full d, Queue.size d)
  let d_rem = Queue.offer_all [4, 5] d
  let d_all = Queue.clear d
  let s : Queue.Queue none Int = Queue.sliding 2
  let _ = Queue.offer_all [1, 2, 3, 4] s
  let s_ok = Queue.offer 5 s
  let s_all = Queue.clear s
  let d0 : Queue.Queue none Int = Queue.dropping 0
  let s0 : Queue.Queue none Int = Queue.sliding 0
  "dropping: "
    ++ show (d_ok, d_rem, d_all)
    ++ "\nsliding: "
    ++ show (s_ok, s_all)
    ++ "\ncap0: "
    ++ show (Queue.offer 1 d0, Queue.offer 1 s0, Queue.is_full d0, Queue.is_full s0)

test_batches : Unit ->{State, Async; Boom} String
let test_batches () =
  let q : Queue.Queue {Boom} Int = Queue.bounded 4
  let _ = Queue.offer_all [1, 2, 3, 4] q
  let pk = Queue.peek q
  let pl = Queue.poll q
  let tb1 = Queue.take_between 2 3 q
  let tb_empty = Queue.take_between 3 1 q
  let tb_zero = Queue.take_between 0 0 q
  let _ = Queue.offer_all [10, 20] q
  let ta = Option.map NonEmpty.to_list (Queue.take_all q)
  let qm : Queue.Queue none Int = Queue.bounded 2
  let _ = Queue.offer 1 qm
  let multi = scope s {
    let prod =
      Fiber.spawn
        s
        unexpected
        (task {
          Effect.yield_now ()
          let _ = Queue.offer 2 qm
          Effect.yield_now ()
          let _ = Queue.end qm
          ()
        })
    let got = Queue.take_between 3 5 qm
    Fiber.join prod
    let after = Queue.take_between 1 2 qm
    (got, after)
  }
  "batch1: "
    ++ show (pk, pl, tb1, tb_empty, tb_zero, ta)
    ++ "\nmulti_between: "
    ++ show multi

test_lifecycle : Unit ->{State, Async; Boom} String
let test_lifecycle () =
  let qc : Queue.Queue none Int = Queue.unbounded ()
  let _ = Queue.offer_all [1, 2, 3, 4, 5] qc
  let _ = Queue.end qc
  let collected = Queue.collect qc
  Queue.await_ qc
  let qf : Queue.Queue {Boom} Int = Queue.unbounded ()
  let _ = Queue.offer 42 qf
  let _ = Queue.fail (Boom "err") qf
  let first = Queue.take qf
  let second =
    try show (Queue.take qf) with
    | Boom m -> "boom:" ++ m
  let awaited =
    try
      Queue.await_ qf
      "ok"
    with
    | Boom m -> "await:" ++ m
  let qs : Queue.Queue none Int = Queue.bounded 1
  let _ = Queue.offer 1 qs
  let sd = scope s {
    let blocked = Fiber.spawn s unexpected (task { Queue.offer 2 qs })
    Effect.yield_now ()
    let did = Queue.shutdown qs
    let accepted = Fiber.join blocked
    (did, Queue.shutdown qs, Queue.size qs, accepted)
  }
  "collect: "
    ++ show collected
    ++ "\nfail: "
    ++ show (first, second, awaited)
    ++ "\nshutdown: "
    ++ show sd

run : Unit ->{State, Alloc, Async} String
let run () =
  try
    test_fifo_waiters ()
      ++ "\n"
      ++ test_waiter_cancellation ()
      ++ "\n"
      ++ test_strategies_and_zero_cap ()
      ++ "\n"
      ++ test_batches ()
      ++ "\n"
      ++ test_lifecycle ()
  with
  | Boom m -> "unexpected_boom:" ++ m
"#;

const LIMIT_SRC: &str = r"
module Test.QueueLimit exposing (run)

import Queue

fill : Int -> Queue.Queue none Int ->{Async} Int
let rec fill i q =
  if i >= 100000 then
    i
  else
    let _ = Queue.offer i q
    fill (i + 1) q

run : Unit ->{Alloc, Async} Int
let run () =
  let q : Queue.Queue none Int = Queue.unbounded ()
  fill 0 q
";

#[test]
fn queue_snapshot_rejected_as_live_queue() {
    let entry = Name::new("Test.QueueSnap", "live_q");
    let raw = Function {
        params: vec![],
        body: Block {
            instructions: vec![
                Instruction::Let {
                    binding: 0,
                    value: Operation::Literal(Lit::Int(4)),
                },
                Instruction::Let {
                    binding: 1,
                    value: Operation::Literal(Lit::Int(0)),
                },
                Instruction::Let {
                    binding: 2,
                    value: Operation::Literal(Lit::Unit),
                },
                Instruction::Let {
                    binding: 3,
                    value: Operation::Intrinsic {
                        kind: Intrinsic::Async(AsyncIntrinsic::DeferredMake),
                        args: vec![2],
                    },
                },
                Instruction::Let {
                    binding: 4,
                    value: Operation::Intrinsic {
                        kind: Intrinsic::Queue(QueueIntrinsic::New),
                        args: vec![0, 1, 3],
                    },
                },
            ],
            exit: Exit::Return(4),
        },
    };
    let program = Program {
        functions: BTreeMap::from([(0, perceus::insert(&raw).expect("valid ownership"))]),
        globals: vec![Global {
            name: entry.clone(),
            initializer: 0,
        }],
        ..Default::default()
    };
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    let decl = session.eval_declarations(
        &program,
        "Test.QueueSnap",
        slice::from_ref(&entry),
        None,
        None,
    );
    assert!(
        matches!(decl, EvalOutcome::Declaration { .. }),
        "expected declaration outcome, got {decl:?}"
    );
    let err = session
        .save_image(None)
        .expect_err("live queue must not serialize into a warm image");
    let msg = err.to_string();
    assert!(
        msg.contains("live queue"),
        "expected 'live queue' snapshot rejection, got: {msg}"
    );
}

fn run_ref_traced(program: &Program, entry: &Name, n: i32, fuel: u64) -> (i32, usize, Stats) {
    let mut heap = Heap::new();
    let (report, trace) =
        reference::execute_program_traced(&mut heap, program, entry, vec![Value::Int(n)], fuel);
    let ProgramOutcome::Returned(Value::Int(got)) = report.outcome else {
        panic!("expected Returned(Int), got {:?}", report.outcome);
    };
    let stats = heap.stats();
    let finished = heap.finish().expect("reference zero leaks");
    assert_eq!(finished.live_objects, 0);
    (got, trace.events.len(), stats)
}

fn run_engine_int(
    prepared: &engine::Prepared,
    n: i32,
    fuel: u64,
) -> (i32, Stats, EngineMetrics, f64) {
    let mut heap = Heap::new();
    let start = Instant::now();
    let (report, metrics) = execute_prepared_outcome_measured(
        &mut heap,
        prepared,
        vec![Value::Int(n)],
        fuel,
        HostMode::Deterministic,
    );
    let elapsed_s = start.elapsed().as_secs_f64();
    let ProgramOutcome::Returned(Value::Int(got)) = report.outcome else {
        panic!("expected Engine Returned(Int), got {:?}", report.outcome);
    };
    let stats = heap.stats();
    let finished = heap.finish().expect("engine zero leaks");
    assert_eq!(finished.live_objects, 0);
    (got, stats, metrics, elapsed_s)
}

fn assert_linear_scale(label: &str, base: u128, scaled: u128, factor: u128) {
    let expected = base * factor;
    assert!(
        scaled * 100 >= expected * 95 && scaled * 100 <= expected * 105,
        "{label} not constant per item: base={base}, {factor}x={scaled} (expected ~{expected})"
    );
}

#[test]
fn queue_repro_constant_time_scaling_reference_and_engine() {
    let entry = Name::new("Test.QueueRepro", "run");
    let program = lower_module(REPRO_SRC, &[&entry]);

    // Reference: n = 1,000 vs n = 10,000 must scale linearly (constant steps/item).
    let ref_small = run_ref_traced(&program, &entry, 1_000, 10_000_000);
    let ref_medium = run_ref_traced(&program, &entry, 10_000, 100_000_000);
    assert_eq!(ref_small.0, expected_mod7_sum(1_000));
    assert_eq!(ref_medium.0, expected_mod7_sum(10_000));
    assert_linear_scale(
        "Reference steps",
        ref_small.1 as u128,
        ref_medium.1 as u128,
        10,
    );
    assert_linear_scale(
        "Reference allocs",
        ref_small.2.allocations as u128,
        ref_medium.2.allocations as u128,
        10,
    );

    // Engine: n = 1,000 vs 10,000 vs 100,000 must have constant instructions/item and zero leaks.
    let prepared =
        engine::prepare_with_opts(&program, &entry, None, PrepareOpts::default()).expect("prepare");
    let eng_small = run_engine_int(&prepared, 1_000, 50_000_000);
    let eng_medium = run_engine_int(&prepared, 10_000, 50_000_000);
    let eng_large = run_engine_int(&prepared, 100_000, 200_000_000);
    assert_eq!(eng_small.0, expected_mod7_sum(1_000));
    assert_eq!(eng_medium.0, expected_mod7_sum(10_000));
    assert_eq!(eng_large.0, expected_mod7_sum(100_000));

    assert_linear_scale(
        "Engine instructions (1k->10k)",
        u128::from(eng_small.2.dispatches),
        u128::from(eng_medium.2.dispatches),
        10,
    );
    assert_linear_scale(
        "Engine instructions (1k->100k)",
        u128::from(eng_small.2.dispatches),
        u128::from(eng_large.2.dispatches),
        100,
    );
    assert_linear_scale(
        "Engine allocs (1k->100k)",
        eng_small.1.allocations as u128,
        eng_large.1.allocations as u128,
        100,
    );
    #[cfg(not(debug_assertions))]
    assert!(
        eng_large.3 < 1.0,
        "Engine n=100,000 exceeded 1s budget: {:.3}s (1k={:.4}s, 10k={:.4}s)",
        eng_large.3,
        eng_small.3,
        eng_medium.3
    );
}

#[test]
fn queue_bounded_1024_concurrent_pipeline_10000_items() {
    let entry = Name::new("Test.QueuePipeline", "run");
    let program = lower_module(PIPELINE_SRC, &[&entry]);
    let expected = expected_mod7_sum(10_000);

    let mut h_ref = Heap::new();
    let r_ref = reference::execute_program_outcome(
        &mut h_ref,
        &program,
        &entry,
        vec![Value::Int(10_000)],
        50_000_000,
    );
    assert!(
        matches!(r_ref.outcome, ProgramOutcome::Returned(Value::Int(v)) if v == expected),
        "Reference pipeline mismatch: {:?}",
        r_ref.outcome
    );
    assert_eq!(h_ref.finish().expect("ref zero leaks").live_objects, 0);

    let prepared =
        engine::prepare_with_opts(&program, &entry, None, PrepareOpts::default()).expect("prepare");
    let (got, _, _, _) = run_engine_int(&prepared, 10_000, 50_000_000);
    assert_eq!(got, expected);
}

#[test]
fn queue_strategies_fifo_cancellation_and_batch_ops() {
    let entry = Name::new("Test.QueueSemantics", "run");
    let program = lower_module(SEMANTICS_SRC, &[&entry]);

    let expected = "\
fifo: (Some 0, Some 10, Some 20, Some 30, true, true, true)
cancel_offer: (Some 1, Some 2, None, true)
cancel_take: Some 7
dropping: ((true, true, false, true, 2), [4, 5], [1, 2])
sliding: (true, [4, 5])
cap0: (false, false, true, true)
batch1: (Some 1, Some 1, Some [2, 3, 4], Some [], Some [], Some [10, 20])
multi_between: (Some [1, 2], None)
collect: [1, 2, 3, 4, 5]
fail: (Some 42, \"boom:err\", \"await:err\")
shutdown: (true, false, 0, false)";

    let mut h_ref = Heap::new();
    let r_ref = reference::execute_main_program_outcome(&mut h_ref, &program, &entry, 5_000_000);
    let ProgramOutcome::Returned(v_ref) = r_ref.outcome else {
        panic!("Reference failed: {:?}", r_ref.outcome);
    };
    let s_ref = h_ref.string(&v_ref).expect("ref string").to_owned();
    h_ref.drop_value(v_ref).expect("drop ref");
    assert_eq!(s_ref, expected);
    assert_eq!(h_ref.finish().expect("ref zero leaks").live_objects, 0);

    let mut h_eng = Heap::new();
    let r_eng = engine::execute_main_program_outcome(&mut h_eng, &program, &entry, 5_000_000)
        .expect("engine prepares");
    let ProgramOutcome::Returned(v_eng) = r_eng.outcome else {
        panic!("Engine failed: {:?}", r_eng.outcome);
    };
    let s_eng = h_eng.string(&v_eng).expect("engine string").to_owned();
    h_eng.drop_value(v_eng).expect("drop engine");
    assert_eq!(s_eng, expected);
    assert_eq!(h_eng.finish().expect("engine zero leaks").live_objects, 0);
}

#[test]
fn queue_enforces_sandbox_heap_byte_limit_without_leaks() {
    let entry = Name::new("Test.QueueLimit", "run");
    let program = lower_module(LIMIT_SRC, &[&entry]);
    let mut limits = ResourceLimits::default();
    limits.heap_bytes = Some(32 * 1024);
    let sandbox = SandboxConfig {
        limits,
        ..SandboxConfig::default()
    };

    let mut h_ref = Heap::new();
    let r_ref = reference::execute_sandboxed_main_program_outcome(
        &mut h_ref,
        &program,
        &entry,
        HostMode::Deterministic,
        &sandbox,
    );
    assert!(
        matches!(
            r_ref.outcome,
            ProgramOutcome::Fault(Error::LimitExceeded(LimitKind::HeapMemory))
        ),
        "Reference expected HeapMemory limit, got {:?}",
        r_ref.outcome
    );
    assert_eq!(h_ref.finish().expect("ref zero leaks").live_objects, 0);

    let mut h_eng = Heap::new();
    let r_eng = engine::execute_sandboxed_main_program_outcome(
        &mut h_eng,
        &program,
        &entry,
        HostMode::Deterministic,
        &sandbox,
    )
    .expect("engine prepares");
    assert!(
        matches!(
            r_eng.outcome,
            ProgramOutcome::Fault(Error::LimitExceeded(LimitKind::HeapMemory))
        ),
        "Engine expected HeapMemory limit, got {:?}",
        r_eng.outcome
    );
    assert_eq!(h_eng.finish().expect("engine zero leaks").live_objects, 0);
}
