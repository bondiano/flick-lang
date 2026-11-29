//! Lean trace-checking certificates for `flick_vm::tier0` executions (#979).
//!
//! Emits Lean trace certificates for:
//! 1. All 49 `memory_source.rs` corpus cases;
//! 2. Explicit LIFO finalization, exception unwinding, arena, and handler cases;
//! 3. Generated `flick_model::generate` programs lowered through Perceus;
//! 4. Corrupted traces (`target/certs/MemoryBad/*.lean`) that Lean MUST reject.

use std::fs;
use std::path::{Path, PathBuf};

use flick_model::generate;
use flick_model::run::{self, CountedMain};
use flick_model::types::Type;
use flick_vm::tier0::{
    ExecutionTrace, Heap, LeanRule, execute_main_program_traced, execute_rooted_main_program_traced,
};

const MEMORY_SOURCE_CASES: &[&str] = &[
    "bootstrap/hello",
    "bootstrap/inline_declarations",
    "bootstrap/inline_module",
    "bootstrap/inline_nested",
    "bootstrap/inline_pack",
    "bootstrap/inline_pack_nominals",
    "bootstrap/packed_module",
    "codegen/call_site",
    "codegen/classes",
    "codegen/closures",
    "codegen/composition",
    "codegen/defaults",
    "codegen/default_signatures",
    "codegen/derive_default",
    "codegen/counted_failures",
    "codegen/stage_order",
    "codegen/eval_order",
    "codegen/errors",
    "codegen/exports",
    "codegen/effect_sets",
    "codegen/enums",
    "codegen/fail",
    "codegen/handlers",
    "codegen/partial_handlers",
    "codegen/prototype_operation",
    "codegen/service_dictionary",
    "codegen/service_place",
    "codegen/services",
    "codegen/task_twice",
    "codegen/given_shadow",
    "codegen/generic",
    "codegen/gadt",
    "codegen/gadt_derive",
    "codegen/gadt_dicts",
    "codegen/higher_rank",
    "codegen/instance_names",
    "codegen/interpolation",
    "codegen/lift",
    "codegen/patterns",
    "codegen/repeated_superclass",
    "codegen/record_constructor",
    "codegen/counted_patterns",
    "runtime/arena_scope",
    "runtime/arena_layer_scope",
    "runtime/arena_owner_list",
    "runtime/counted_layer_merge",
    "effect/row_without",
    "stdlib/effect/mutable_ref",
    "stdlib/effect/optic_parts",
];

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn run_counted_traced(counted: &CountedMain, fuel: u64) -> (String, ExecutionTrace) {
    let mut heap = Heap::new();
    let (report, trace) = match &counted.root {
        Some(root) => execute_rooted_main_program_traced(
            &mut heap,
            &counted.program,
            &counted.entry,
            root,
            fuel,
        ),
        None => execute_main_program_traced(&mut heap, &counted.program, &counted.entry, fuel),
    };
    report.outcome.release(&mut heap).expect("release outcome");
    let stats = heap.finish().expect("zero leaked heap objects");
    assert_eq!(stats.live_objects, 0, "zero live objects after teardown");
    assert_eq!(
        stats.allocations, stats.frees,
        "balanced allocations and frees"
    );
    (report.stdout, trace)
}

fn sanitize_ident(name: &str) -> String {
    name.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

fn wrap_generated_program(p: &generate::Program) -> String {
    let base = generate::source(p);
    let call = match &p.scheme.body {
        Type::Fun(u, _, _) if **u == Type::con("Prelude", "Unit") => "program ()",
        Type::Eff(..) => "await program",
        _ => "program",
    };
    format!(
        "{base}\nmain : Unit ->{{}} Unit\nlet main () =\n  let _ = provide (Layer.succeed Log {{ log = fun _ -> () }}) {{\n    provide (Layer.succeed Counter {{ next = fun () -> 0 }}) {{\n      try\n        let _ = {call}\n        ()\n      with\n      | _ -> ()\n    }}\n  }}\n  ()\n"
    )
}

fn lifo_finalizer_source(should_raise: bool) -> &'static str {
    if should_raise {
        "module App exposing (main)
import Scope

type error Boom = Boom

run_scoped : Unit ->{; Boom} Unit
let run_scoped () =
  Scope.run (fun _ ->
    Scope.add_finalizer (task { () })
    Scope.defer (fun _ -> ())
    Scope.add_finalizer (task { () })
    Fail.fail Boom)

main : Unit ->{} Unit
let main () =
  try run_scoped () with
  | Boom -> ()
"
    } else {
        "module App exposing (main)
import Scope

main : Unit ->{} Unit
let main () =
  Scope.run (fun _ ->
    Scope.add_finalizer (task { () })
    Scope.defer (fun _ -> ())
    Scope.add_finalizer (task { () })
    ())
"
    }
}

fn emit_corrupted_traces(
    bad_dir: &Path,
    hello_trace: &ExecutionTrace,
    lifo_trace: &ExecutionTrace,
) {
    let _ = fs::remove_dir_all(bad_dir);
    fs::create_dir_all(bad_dir).expect("create MemoryBad dir");

    // 1. Corrupt a frame-changing step's rule name to `op_literal` (must fail Lean check).
    let mut bad_rule = hello_trace.clone();
    let call_idx = bad_rule
        .events
        .iter()
        .position(|e| e.frame_before != e.frame_after && e.rule != LeanRule::HaltOk)
        .expect("hello trace has at least one frame-changing step");
    bad_rule.events[call_idx].rule = LeanRule::OpLiteral;
    fs::write(
        bad_dir.join("corrupted_rule.lean"),
        ExecutionTrace::render_lean_batch(&[("corrupted_rule", &bad_rule)]),
    )
    .expect("write corrupted_rule.lean");

    // 2. Drop a frame-changing step to break step-to-step continuity (must fail Lean check).
    let mut bad_drop = hello_trace.clone();
    bad_drop.events.remove(call_idx);
    fs::write(
        bad_dir.join("corrupted_drop_step.lean"),
        ExecutionTrace::render_lean_batch(&[("corrupted_drop_step", &bad_drop)]),
    )
    .expect("write corrupted_drop_step.lean");

    // 3. Swap two LIFO finalizer runs out of reverse registration order (must fail Lean check).
    let mut bad_lifo = lifo_trace.clone();
    let fin_positions: Vec<usize> = bad_lifo
        .events
        .iter()
        .enumerate()
        .filter_map(|(idx, e)| (e.rule == LeanRule::ScopeCloseFinalizer).then_some(idx))
        .collect();
    assert!(
        fin_positions.len() >= 2,
        "expected >= 2 ScopeCloseFinalizer events, got {}",
        fin_positions.len()
    );
    let a = fin_positions[0];
    let b = fin_positions[1];
    let tmp = bad_lifo.events[a].detail;
    bad_lifo.events[a].detail = bad_lifo.events[b].detail;
    bad_lifo.events[b].detail = tmp;
    fs::write(
        bad_dir.join("corrupted_lifo_order.lean"),
        ExecutionTrace::render_lean_batch(&[("corrupted_lifo_order", &bad_lifo)]),
    )
    .expect("write corrupted_lifo_order.lean");
}

#[test]
fn memory_trace_smoke_and_lifo_order() {
    for should_raise in [false, true] {
        let modules =
            run::compile_source(lifo_finalizer_source(should_raise)).expect("lifo source compiles");
        let main = run::main_of(&modules).expect("main export");
        let counted = run::counted_main(&modules, &main, false).expect("counted lowering");
        let (_stdout, trace) = run_counted_traced(&counted, 100_000);
        let registered: Vec<usize> = trace
            .events
            .iter()
            .filter(|e| e.rule == LeanRule::IntrinsicScopeAddFinalizer)
            .map(|e| e.detail)
            .collect();
        let closed: Vec<usize> = trace
            .events
            .iter()
            .filter(|e| e.rule == LeanRule::ScopeCloseFinalizer)
            .map(|e| e.detail)
            .collect();
        assert!(
            registered.len() >= 2,
            "should_raise={should_raise}: expected >= 2 registered finalizers, got {registered:?}"
        );
        let expected_lifo: Vec<usize> = registered.into_iter().rev().collect();
        assert_eq!(
            closed, expected_lifo,
            "should_raise={should_raise}: finalizers must execute in exact LIFO order"
        );
        for pair in trace.events.windows(2) {
            assert_eq!(pair[0].frame_after, pair[1].frame_before);
            assert_eq!(pair[0].owner_after, pair[1].owner_before);
            assert_eq!(pair[0].handler_after, pair[1].handler_before);
            assert_eq!(pair[0].fiber_after, pair[1].fiber_before);
        }
    }
}

/// Emits Lean trace certificates for ALL 49 `memory_source.rs` corpus cases,
/// LIFO finalizer/unwind cases, a batch of generated `flick_model::generate`
/// programs, and corrupted negative certificates checked by `just model-certs`.
#[test]
#[ignore = "certifies memory_source.rs corpus and generated programs; run `just model-certs`"]
fn memory_ir_traces_certify_in_lean() {
    let root = repo().join("tests/run");
    let out_dir = repo().join("target/certs/Memory");
    let bad_dir = repo().join("target/certs/MemoryBad");
    let _ = fs::remove_dir_all(&out_dir);
    fs::create_dir_all(&out_dir).expect("create target/certs/Memory");

    // 1. All 49 memory_source.rs corpus cases (one file per small chunk to stay within Lean memory).
    let mut corpus_traces: Vec<(String, ExecutionTrace)> = Vec::new();
    for case in MEMORY_SOURCE_CASES {
        let modules = run::compile(&root.join(format!("{case}.fl")))
            .unwrap_or_else(|e| panic!("compile {case}: {e}"));
        let main = run::main_of(&modules).expect("main export");
        let expected = fs::read_to_string(root.join(format!("{case}.stdout")))
            .expect("independent corpus stdout");
        let counted = run::counted_main(&modules, &main, false)
            .unwrap_or_else(|e| panic!("lower {case}: {e}"));
        let (stdout, trace) = run_counted_traced(&counted, 1_000_000);
        assert_eq!(stdout, expected, "corpus stdout mismatch for {case}");
        corpus_traces.push((format!("corpus_{}", sanitize_ident(case)), trace));
    }
    assert_eq!(corpus_traces.len(), MEMORY_SOURCE_CASES.len());

    // Write corpus certificates (4 per file for parallel Lean checking and bounded kernel memory).
    for (chunk_idx, chunk) in corpus_traces.chunks(4).enumerate() {
        let refs: Vec<(&str, &ExecutionTrace)> =
            chunk.iter().map(|(n, t)| (n.as_str(), t)).collect();
        fs::write(
            out_dir.join(format!("corpus_{chunk_idx:03}.lean")),
            ExecutionTrace::render_lean_batch(&refs),
        )
        .expect("write corpus cert");
    }

    // 2. Explicit LIFO finalization (normal return + raise/unwind) traces.
    let mut lifo_traces: Vec<(String, ExecutionTrace)> = Vec::new();
    for (label, should_raise) in [("lifo_normal_return", false), ("lifo_raise_unwind", true)] {
        let modules =
            run::compile_source(lifo_finalizer_source(should_raise)).expect("lifo source compiles");
        let main = run::main_of(&modules).expect("main export");
        let counted = run::counted_main(&modules, &main, false).expect("counted lowering");
        let (_stdout, trace) = run_counted_traced(&counted, 100_000);
        lifo_traces.push((label.to_owned(), trace));
    }
    let lifo_refs: Vec<(&str, &ExecutionTrace)> =
        lifo_traces.iter().map(|(n, t)| (n.as_str(), t)).collect();
    fs::write(
        out_dir.join("lifo_unwind.lean"),
        ExecutionTrace::render_lean_batch(&lifo_refs),
    )
    .expect("write lifo_unwind.lean");

    // 3. Generated `flick_model::generate` programs lowered through Perceus.
    let mut gen_traces: Vec<(String, ExecutionTrace)> = Vec::new();
    let mut rng_state: u64 = 0x51a7_e501_cafe_babe;
    let mut next_u32 = || {
        rng_state = rng_state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        u32::try_from(rng_state >> 32).expect("shifted u64 fits u32")
    };
    for i in 0..80 {
        let len = (next_u32() as usize % 48) + 8;
        let choices: Vec<u32> = (0..len).map(|_| next_u32()).collect();
        let p = generate::program(&choices);
        if !generate::runs(&p) {
            continue;
        }
        let source = wrap_generated_program(&p);
        let Ok(modules) = run::compile_source(&source) else {
            continue;
        };
        let Ok(main) = run::main_of(&modules) else {
            continue;
        };
        let Ok(counted) = run::counted_main(&modules, &main, false) else {
            continue;
        };
        let (_stdout, trace) = run_counted_traced(&counted, 50_000);
        gen_traces.push((format!("generated_{i:03}"), trace));
        if gen_traces.len() >= 20 {
            break;
        }
    }
    assert!(
        gen_traces.len() >= 10,
        "expected at least 10 certified generated programs, got {}",
        gen_traces.len()
    );
    for (chunk_idx, chunk) in gen_traces.chunks(5).enumerate() {
        let refs: Vec<(&str, &ExecutionTrace)> =
            chunk.iter().map(|(n, t)| (n.as_str(), t)).collect();
        fs::write(
            out_dir.join(format!("generated_{chunk_idx:03}.lean")),
            ExecutionTrace::render_lean_batch(&refs),
        )
        .expect("write generated cert");
    }

    // 4. Corrupted traces that Lean MUST reject.
    emit_corrupted_traces(&bad_dir, &corpus_traces[0].1, &lifo_traces[0].1);

    println!(
        "Emitted {} corpus + {} LIFO/unwind + {} generated Lean memory-IR trace certificates (plus 3 corrupted negative certificates)",
        corpus_traces.len(),
        lifo_traces.len(),
        gen_traces.len(),
    );
}
