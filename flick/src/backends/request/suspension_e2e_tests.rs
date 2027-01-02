//! End-to-end tests for `#2529` suspension analysis and `#2530` closed pure
//! scalar tail-resume elimination on real Flick source lowered through Perceus
//! and executed on both VM Reference and VM Engine (native off and on).

use std::io;
use std::path::Path;

use flick_backend_support::suspension::{
    SuspensionConfig, TailResumeConfig, optimize_typed_memory,
};
use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{
    Name as MemoryName, TargetMemoryProfile, TypedMemoryProgram, validate_typed_memory_program,
};
use flick_core::project;
use flick_core::repl::memory_lower;
use flick_core::source::SourceMap;
use flick_vm::engine;
use flick_vm::reference::{self, Heap, ProgramOutcome, Value};

const PROBE_CONTROL: &str =
    include_str!("../../../../tests/conformance/tail_resume/probe_control.fl");
const PROBE_TAIL: &str = include_str!("../../../../tests/conformance/tail_resume/probe_tail.fl");
const PROBE_DIRECT: &str =
    include_str!("../../../../tests/conformance/tail_resume/probe_direct.fl");

struct SingleFile<'a>(&'a str);

impl project::Host for SingleFile<'_> {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == Path::new("/fixture/Main.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

fn lower_source(source: &str, entry_module: &str, entry_name: &str) -> TypedMemoryProgram {
    let mut sources = SourceMap::default();
    let host = SingleFile(source);
    let (diagnostics, compilation) =
        project::compile(&host, &mut sources, None, &["/fixture/Main.fl".into()]);
    assert!(
        !diagnostics.iter().any(|d| d.severity == Severity::Error),
        "compile failed:\n{diagnostics:#?}"
    );
    let root = MemoryName::new(entry_module, entry_name);
    let lowered = memory_lower::lower_compilation_typed(
        &compilation,
        &[root],
        false,
        TargetMemoryProfile::target_64(),
    )
    .expect("memory_lower succeeds");
    lowered.typed
}

fn eval_reference_i32(
    typed: &TypedMemoryProgram,
    module: &str,
    name: &str,
    args: Vec<Value>,
) -> i32 {
    let mut heap = Heap::default();
    let executed = reference::execute_program(
        &mut heap,
        &typed.program,
        &MemoryName::new(module, name),
        args,
        200_000_000,
    )
    .expect("reference execution succeeds");
    match executed.value {
        Value::Int(n) => n,
        other => panic!("expected Int from reference VM, got {other:?}"),
    }
}

fn eval_engine_i32(
    typed: &TypedMemoryProgram,
    module: &str,
    name: &str,
    args: Vec<Value>,
    native_accel: bool,
) -> (i32, usize) {
    let mut heap = Heap::default();
    let entry = MemoryName::new(module, name);
    let value = if native_accel {
        let rep = engine::native::execute_program_outcome_with_counters(
            &mut heap,
            &typed.program,
            &entry,
            args,
            200_000_000,
        )
        .expect("native engine prepares");
        match rep.report.outcome {
            ProgramOutcome::Returned(v) => v,
            other => panic!("expected Returned from native engine, got {other:?}"),
        }
    } else {
        let executed =
            engine::execute_program(&mut heap, &typed.program, &entry, args, 200_000_000)
                .expect("bytecode engine prepares")
                .expect("bytecode engine succeeds");
        executed.value
    };
    let allocs = heap.stats().allocations;
    match value {
        Value::Int(n) => (n, allocs),
        other => panic!("expected Int from engine VM, got {other:?}"),
    }
}

/// Independent Rust oracle for `#2530` `Probe.score(n, seed)` using exact wrapping i32 math.
fn oracle_score(n: i32, seed: i32) -> i32 {
    let mut i = 0i32;
    let mut x = seed;
    while i < n {
        let v = x.wrapping_mul(173).wrapping_add(13849) % 65521;
        x = if v < 16384 {
            v.wrapping_add(23)
        } else {
            v.wrapping_sub(7)
        };
        i = i.wrapping_add(1);
    }
    x
}

fn with_driver(base: &str, module_name: &str, n: i32, seed: i32) -> String {
    format!(
        "{}\n\nrun : Int\nlet run = score ({n}) ({seed})\n",
        base.replace(
            &format!("module {module_name} exposing (score)"),
            &format!("module {module_name} exposing (score, run)")
        )
    )
}

#[test]
fn probe_three_variants_match_independent_oracle_and_zero_out_control_alloc_slope() {
    assert_eq!(oracle_score(0, 12345), 12345);
    assert_eq!(oracle_score(1, 0), 13872);
    assert_eq!(oracle_score(1_048_576, 12345), 15158);

    // Check independent edge cases (0 steps, 1 step, negative seeds, overflow, 256 steps)
    // across all 3 committed fixtures, both tail-resume off and on, across Reference + Engine.
    let cases = [
        (0, 12345),
        (0, -99),
        (1, 0),
        (16, -12345),
        (16, i32::MAX),
        (16, i32::MIN),
        (256, 12345),
    ];
    for (label, base, module_name) in [
        ("control", PROBE_CONTROL, "Probe.Control"),
        ("tail", PROBE_TAIL, "Probe.Tail"),
        ("direct", PROBE_DIRECT, "Probe.Direct"),
    ] {
        for &(n, seed) in &cases {
            let expected = oracle_score(n, seed);
            let src = with_driver(base, module_name, n, seed);

            let mut off = lower_source(&src, module_name, "run");
            let (_, m_off) = optimize_typed_memory(
                &mut off,
                &TailResumeConfig {
                    enabled: false,
                    analysis: SuspensionConfig::default(),
                },
            );
            validate_typed_memory_program(&off).expect("off typed memory IR validates");
            assert_eq!(m_off.rewritten_performs, 0);

            let mut on = lower_source(&src, module_name, "run");
            let (opt_report, m_on) = optimize_typed_memory(&mut on, &TailResumeConfig::default());
            validate_typed_memory_program(&on).expect("on typed memory IR validates");

            if label == "control" || label == "tail" {
                assert!(
                    m_on.rewritten_performs >= 1,
                    "{label}: expected real Perceus-lowered Perform to be rewritten, metrics={m_on:?}\ndecisions={:#?}\nfunctions={:#?}",
                    opt_report.decisions,
                    on.program.functions
                );
            }

            let ref_off = eval_reference_i32(&off, module_name, "run", Vec::new());
            let ref_on = eval_reference_i32(&on, module_name, "run", Vec::new());
            let (eng_off, _) = eval_engine_i32(&off, module_name, "run", Vec::new(), false);
            let (eng_on, _) = eval_engine_i32(&on, module_name, "run", Vec::new(), false);
            let (nat_on, _) = eval_engine_i32(&on, module_name, "run", Vec::new(), true);

            assert_eq!(ref_off, expected, "{label} ref_off ({n}, {seed})");
            assert_eq!(ref_on, expected, "{label} ref_on ({n}, {seed})");
            assert_eq!(eng_off, expected, "{label} eng_off ({n}, {seed})");
            assert_eq!(eng_on, expected, "{label} eng_on ({n}, {seed})");
            assert_eq!(nat_on, expected, "{label} nat_on ({n}, {seed})");
        }
    }

    // Scale iterations at fixed call count (n = 16 vs n = 256) on `Probe.Control`
    // and verify that rewritten `control` has ZERO per-iteration allocation slope!
    let mut ctrl_16 = lower_source(
        &with_driver(PROBE_CONTROL, "Probe.Control", 16, 12345),
        "Probe.Control",
        "run",
    );
    let (_, m16) = optimize_typed_memory(&mut ctrl_16, &TailResumeConfig::default());
    assert!(m16.rewritten_performs >= 1 && m16.eliminated_handles >= 1);

    let mut ctrl_256 = lower_source(
        &with_driver(PROBE_CONTROL, "Probe.Control", 256, 12345),
        "Probe.Control",
        "run",
    );
    let (_, m256) = optimize_typed_memory(&mut ctrl_256, &TailResumeConfig::default());
    assert!(m256.rewritten_performs >= 1 && m256.eliminated_handles >= 1);

    let (v16, allocs_16) = eval_engine_i32(&ctrl_16, "Probe.Control", "run", Vec::new(), true);
    let (v256, allocs_256) = eval_engine_i32(&ctrl_256, "Probe.Control", "run", Vec::new(), true);
    assert_eq!(v16, oracle_score(16, 12345));
    assert_eq!(v256, oracle_score(256, 12345));
    assert_eq!(
        allocs_256, allocs_16,
        "rewritten control loop must have 0 per-iteration allocations (n=16: {allocs_16}, n=256: {allocs_256})"
    );
}

#[test]
fn real_flick_negative_handlers_and_exactly_once_arg_evaluation() {
    // 1. Missing resume (aborting control) must NOT be rewritten and must return abort value.
    let abort_src = r"module NegAbort exposing (run)

effect Policy =
  control adjust : Int -> Int

run : Int
let run =
  try
    let mut x = 10
    x = Policy.adjust x
    x + 100
  with
  | Policy.adjust v -> v + 5
";
    let mut p_abort = lower_source(abort_src, "NegAbort", "run");
    let (_, m_abort) = optimize_typed_memory(&mut p_abort, &TailResumeConfig::default());
    assert_eq!(m_abort.rewritten_performs, 0);
    assert_eq!(
        eval_reference_i32(&p_abort, "NegAbort", "run", Vec::new()),
        15
    );

    // 2. Work after resume (`resume v + 1`) must NOT be rewritten and must preserve result.
    let after_src = r"module NegAfter exposing (run)

effect Policy =
  control adjust : Int -> Int

run : Int
let run =
  try
    Policy.adjust 10 + 20
  with
  | Policy.adjust v -> resume (v * 2) + 1
";
    let mut p_after = lower_source(after_src, "NegAfter", "run");
    let (_, m_after) = optimize_typed_memory(&mut p_after, &TailResumeConfig::default());
    assert_eq!(m_after.rewritten_performs, 0);
    assert_eq!(
        eval_reference_i32(&p_after, "NegAfter", "run", Vec::new()),
        41
    );

    // 3. Exactly-once argument evaluation using an observable `Ref` counter!
    let once_src = r"module OnceArg exposing (run)

import Ref

effect Policy =
  control adjust : Int -> Int

bump : Ref Int ->{State} Int
let bump r =
  let _ = Ref.set r (Ref.get r + 1)
  100

run : Unit ->{State} Int
let run () =
  let calls = Ref.make 0
  let res =
    try
      Policy.adjust (bump calls)
    with
    | Policy.adjust x -> resume (if x < 16384 then x + 23 else x - 7)
  res * 10 + Ref.get calls
";
    let mut p_once = lower_source(once_src, "OnceArg", "run");
    let (_, m_once) = optimize_typed_memory(&mut p_once, &TailResumeConfig::default());
    validate_typed_memory_program(&p_once).expect("once-arg rewritten IR validates");
    assert!(m_once.rewritten_performs >= 1);
    assert_eq!(
        eval_reference_i32(&p_once, "OnceArg", "run", vec![Value::Unit]),
        1231
    );
    assert_eq!(
        eval_engine_i32(&p_once, "OnceArg", "run", vec![Value::Unit], true).0,
        1231
    );
}
