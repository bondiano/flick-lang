//! Evaluation and contract tests for LLVM hot VM regions (#2539).

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

#[allow(dead_code)]
mod debugger_support;
mod native_regions_support;

use std::collections::BTreeSet;
use std::slice;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use flick_core::ir::memory::Name;
use flick_vm::debug::{BreakpointSpec, StepMode, StopReason};
use flick_vm::engine;
use flick_vm::engine::native::backend::{LoopInstance, RegionBackend, RegionImage, RegionModule};
use flick_vm::engine::native::llvm_backend::{LlvmLoopRegionBackend, llvm_toolchain_available};
use flick_vm::engine::native::plan_descriptor::{ValidatedLoopPlan, ValidatedRegionPlan};
use flick_vm::engine::native::{
    self, BailoutHook, NativeRegionCache, RegionBailoutHook,
    compile_prepared_best_effort_with_backend, compile_prepared_with_backend,
};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::{ExecutionTier, RegionInvalidator, SwapBinding, SwapDefinitionsRequest};

use native_regions_support::{lower_source, run_reference_rendered};

const EVAL_SRC: &str = r"
module Eval.Regions exposing (
  hot_int_loop,
  record_closure_region,
  effectful_counter,
)

effect Tick =
  tick : Unit -> Unit

hot_int_loop : Int -> Int -> Int
let hot_int_loop iters seed =
  let mut i = 0
  let mut acc = seed
  while i < iters do
    acc = (acc * 1103515245 + 12345) % 65521
    i = i + 1
  acc

record_closure_region : Int -> Int -> Int
let record_closure_region init delta =
  let make_step = fun d -> fun r -> { sum = r.sum + d; count = r.count + 1 }
  let step = make_step delta
  let r0 = { sum = init; count = 0 }
  let r1 = step r0
  let r2 = step r1
  r2.sum + r2.count

effectful_counter : Int ->{Tick} Int
let effectful_counter n =
  let _ = Tick.tick ()
  n + 1
";

#[derive(Debug, Default)]
struct FailingBackend {
    loop_plans_seen: AtomicUsize,
    region_plans_seen: AtomicUsize,
}

impl RegionBackend for FailingBackend {
    fn compile_loop_plan(
        &self,
        _plan: &ValidatedLoopPlan<'_>,
    ) -> Result<Box<dyn LoopInstance>, String> {
        self.loop_plans_seen.fetch_add(1, Ordering::Relaxed);
        Err("injected loop compilation failure".to_owned())
    }

    fn compile_region_plan(
        &self,
        _plan: &ValidatedRegionPlan<'_>,
    ) -> Result<Box<dyn RegionModule>, String> {
        self.region_plans_seen.fetch_add(1, Ordering::Relaxed);
        Err("injected region compilation failure".to_owned())
    }

    fn instantiate_loop(&self, _wasm_bytes: &[u8]) -> Result<Box<dyn LoopInstance>, String> {
        panic!("pre-Wasm compile_loop_plan must run before Wasm emission")
    }

    fn compile_regions(&self, _image: RegionImage) -> Result<Box<dyn RegionModule>, String> {
        panic!("pre-Wasm compile_region_plan must run before Wasm emission")
    }
}

fn entry(name: &str) -> Name {
    Name::new("Eval.Regions", name)
}

fn run_prepared_int(
    prepared: &native::Prepared,
    args: Vec<Value>,
    fuel: u64,
    loop_hook: BailoutHook,
    region_hook: RegionBailoutHook,
) -> (i32, native::ExecutionCounters) {
    let mut heap = Heap::new();
    let res = native::execute_prepared_with_hooks(
        &mut heap,
        prepared,
        args,
        fuel,
        HostMode::Deterministic,
        loop_hook,
        region_hook,
    );
    let out = match res.report.outcome {
        ProgramOutcome::Returned(Value::Int(n)) => n,
        other => panic!("expected Int return, got {other:?}"),
    };
    heap.finish().expect("zero heap leaks");
    (out, res.counters)
}

#[test]
fn pre_wasm_seam_failure_falls_back_to_interpreter_matching_reference() {
    let loop_entry = entry("hot_int_loop");
    let rec_entry = entry("record_closure_region");
    let eff_entry = entry("effectful_counter");
    let program = lower_source(
        EVAL_SRC,
        &[loop_entry.clone(), rec_entry.clone(), eff_entry.clone()],
    );

    let (ref_loop, _) = run_reference_rendered(
        &program,
        &loop_entry,
        vec![Value::Int(500), Value::Int(12345)],
        10_000_000,
    );
    let (ref_rec, _) = run_reference_rendered(
        &program,
        &rec_entry,
        vec![Value::Int(10), Value::Int(7)],
        1_000_000,
    );

    // Verify hot-region loop + record/closure parity, forced failure fallback, and effect exclusion.
    let failing = Arc::new(FailingBackend::default());
    let loop_bc = engine::prepare(&program, &loop_entry).expect("prepare loop");
    let fallback_loop = compile_prepared_best_effort_with_backend(
        loop_bc,
        Arc::clone(&failing) as Arc<dyn RegionBackend>,
    )
    .expect("best-effort fallback");
    assert!(failing.loop_plans_seen.load(Ordering::Relaxed) >= 1);
    assert_eq!(fallback_loop.compiled_loops(), 0);
    let (got_loop, _) = run_prepared_int(
        &fallback_loop,
        vec![Value::Int(500), Value::Int(12345)],
        10_000_000,
        BailoutHook::None,
        RegionBailoutHook::None,
    );
    assert_eq!(got_loop.to_string(), ref_loop);

    let rec_bc = engine::prepare(&program, &rec_entry).expect("prepare rec");
    let fallback_rec = compile_prepared_best_effort_with_backend(
        rec_bc,
        Arc::clone(&failing) as Arc<dyn RegionBackend>,
    )
    .expect("best-effort rec fallback");
    assert!(failing.region_plans_seen.load(Ordering::Relaxed) >= 1);
    assert_eq!(fallback_rec.compiled_regions(), 0);
    let (got_rec, _) = run_prepared_int(
        &fallback_rec,
        vec![Value::Int(10), Value::Int(7)],
        1_000_000,
        BailoutHook::None,
        RegionBailoutHook::None,
    );
    assert_eq!(got_rec.to_string(), ref_rec);

    // 2. Effectful function is strictly excluded from native region compilation.
    let eff_prepared = native::prepare(&program, &eff_entry).expect("prepare effectful");
    let eff_idx = eff_prepared
        .bytecode
        .global_names
        .iter()
        .position(|n| n == &eff_entry)
        .expect("effectful global");
    let eff_code = eff_prepared.bytecode.globals[eff_idx];
    assert!(
        !eff_prepared.has_compiled_region(eff_code),
        "effectful entry must never be compiled as a pure native region"
    );
}

#[test]
fn deopt_and_fuel_bailout_preserve_exact_semantics() {
    let loop_entry = entry("hot_int_loop");
    let rec_entry = entry("record_closure_region");
    let program = lower_source(EVAL_SRC, &[loop_entry.clone(), rec_entry.clone()]);

    let (ref_loop, _) = run_reference_rendered(
        &program,
        &loop_entry,
        vec![Value::Int(400), Value::Int(99)],
        10_000_000,
    );
    let (ref_rec, _) = run_reference_rendered(
        &program,
        &rec_entry,
        vec![Value::Int(5), Value::Int(11)],
        1_000_000,
    );

    let prepared_loop = native::prepare(&program, &loop_entry).expect("prepare cranelift loop");
    let prepared_rec = native::prepare(&program, &rec_entry).expect("prepare cranelift rec");

    // Forced trap deoptimization with live values replays cleanly with zero leaks.
    let (deopt_loop, loop_cnt) = run_prepared_int(
        &prepared_loop,
        vec![Value::Int(400), Value::Int(99)],
        10_000_000,
        BailoutHook::ForceWasmTrap,
        RegionBailoutHook::None,
    );
    assert_eq!(deopt_loop.to_string(), ref_loop);
    assert!(loop_cnt.loop_bailouts >= 1);

    // Mid-loop fuel bailout replays cleanly with zero leaks.
    let (fuel_bail_loop, fuel_cnt) = run_prepared_int(
        &prepared_loop,
        vec![Value::Int(400), Value::Int(99)],
        10_000_000,
        BailoutHook::ForceFuelBailoutAfter(10),
        RegionBailoutHook::None,
    );
    assert_eq!(fuel_bail_loop.to_string(), ref_loop);
    assert!(fuel_cnt.loop_bailouts >= 1);

    let (deopt_rec, rec_cnt) = run_prepared_int(
        &prepared_rec,
        vec![Value::Int(5), Value::Int(11)],
        1_000_000,
        BailoutHook::None,
        RegionBailoutHook::ForceWasmTrap,
    );
    assert_eq!(deopt_rec.to_string(), ref_rec);
    assert!(rec_cnt.region_bailouts >= 1);

    // Real fuel exhaustion mid-loop stops cleanly without leaking or corrupting state.
    let mut fuel_heap = Heap::new();
    let exhausted = native::execute_prepared_with_counters(
        &mut fuel_heap,
        &prepared_loop,
        vec![Value::Int(50_000), Value::Int(99)],
        250,
        HostMode::Deterministic,
    );
    assert!(matches!(exhausted.report.outcome, ProgramOutcome::Fault(_)));
    let _ = exhausted.report.outcome.release(&mut fuel_heap);
    fuel_heap.finish().expect("zero leaks on fuel exhaustion");
}

#[test]
fn cache_rejects_stale_results_and_handles_eviction_and_abi_bumps() {
    let loop_entry = entry("hot_int_loop");
    let rec_entry = entry("record_closure_region");
    let program = lower_source(EVAL_SRC, &[loop_entry.clone(), rec_entry.clone()]);
    let prepared_loop = native::prepare(&program, &loop_entry).expect("prepare cranelift loop");
    let prepared_rec = native::prepare(&program, &rec_entry).expect("prepare cranelift rec");

    // Stale result rejection, explicit eviction, and ABI version bump on NativeRegionCache.
    let mut cache = NativeRegionCache::new();
    let gen0 = cache.generation();
    let abi0 = cache.abi_version();
    let id1 = cache
        .try_insert_for_generation(
            loop_entry.clone(),
            None,
            Arc::new(prepared_loop.clone()),
            BTreeSet::new(),
            gen0,
            abi0,
        )
        .expect("fresh insert succeeds");
    assert_eq!(cache.len(), 1);

    // Invalidate binding while a background compile for `gen0` finishes -> rejected as stale!
    cache.invalidate(slice::from_ref(&loop_entry));
    assert_eq!(cache.len(), 0);
    assert!(
        cache
            .try_insert_for_generation(
                loop_entry.clone(),
                None,
                Arc::new(prepared_loop.clone()),
                BTreeSet::new(),
                gen0,
                abi0,
            )
            .is_none(),
        "stale generation result must be discarded"
    );
    assert_eq!(cache.stale_rejections(), 1);

    // Explicit eviction bumps generation and drops entry.
    let gen1 = cache.generation();
    let id2 = cache
        .try_insert_for_generation(
            rec_entry.clone(),
            None,
            Arc::new(prepared_rec.clone()),
            BTreeSet::new(),
            gen1,
            abi0,
        )
        .expect("insert gen1");
    assert_ne!(id1, id2);
    assert!(cache.evict(id2));
    assert_eq!(cache.len(), 0);
    assert_eq!(cache.evictions(), 1);

    // ABI version bump discards old-ABI entries and rejects old-ABI inserts.
    let gen2 = cache.generation();
    let _ = cache
        .try_insert_for_generation(
            rec_entry,
            None,
            Arc::new(prepared_rec),
            BTreeSet::new(),
            gen2,
            abi0,
        )
        .expect("insert gen2");
    let abi1 = cache.bump_abi_version();
    assert_eq!(abi1, abi0 + 1);
    assert_eq!(cache.len(), 0);
    assert!(
        cache
            .try_insert_for_generation(
                loop_entry,
                None,
                Arc::new(prepared_loop),
                BTreeSet::new(),
                cache.generation(),
                abi0,
            )
            .is_none(),
        "old ABI version result must be rejected"
    );
    assert_eq!(cache.stale_rejections(), 2);
}

#[test]
fn debugger_entry_and_hot_swap_preserve_frames_and_live_closures() {
    let v1_src = r"module Main exposing (make_adder, saved_fn, compute, run_old, run_new)

make_adder : Int -> (Int -> Int)
let make_adder base = (base +)

saved_fn : Int -> Int
let saved_fn = make_adder 5

compute : Int -> Int
let compute n =
  let f = make_adder 10
  f n

run_old : Unit -> Int
let run_old () = saved_fn 7

run_new : Unit -> Int
let run_new () = compute 7
";
    let v2_src = r"module Main exposing (make_adder, compute)

make_adder : Int -> (Int -> Int)
let make_adder base = fun x -> base + x * 2

compute : Int -> Int
let compute n =
  let f = make_adder 100
  f n
";

    let c1 = debugger_support::compile(v1_src);
    let mut session = debugger_support::session(&c1, ExecutionTier::Engine);

    // Trigger evaluation of `saved_fn` so a live v1 closure lives in persistent globals.
    let task_init = debugger_support::start(&mut session, "run_old", ExecutionTier::Engine);
    assert_eq!(
        debugger_support::finished(debugger_support::advance(
            &mut session,
            task_init,
            StepMode::Continue,
        )),
        "12"
    );

    // Debugger breakpoint on `compute` stops at function entry with intact frame and finishes cleanly.
    let bp = session
        .add_breakpoint(BreakpointSpec::Function(Name::new("Main", "compute")))
        .expect("add breakpoint")
        .id;
    let task_dbg = debugger_support::start(&mut session, "run_new", ExecutionTier::Engine);
    let (reason, snapshot) = debugger_support::stop(&mut session, task_dbg, StepMode::Continue);
    assert_eq!(reason, StopReason::Breakpoint(bp));
    assert!(
        snapshot.frames.iter().any(|f| f.function == "Main.compute"),
        "expected Main.compute in reconstructed frames: {:?}",
        snapshot.frames
    );
    assert_eq!(
        debugger_support::finished(debugger_support::advance(
            &mut session,
            task_dbg,
            StepMode::Continue,
        )),
        "17"
    );
    assert!(session.remove_breakpoint(bp));

    // Hot swap `make_adder` and `compute` to v2 while `saved_fn` keeps holding v1 closure!
    let c2 = debugger_support::compile(v2_src);
    let swap_req = SwapDefinitionsRequest::new(
        c2.program,
        vec![
            SwapBinding {
                name: Name::new("Main", "make_adder"),
                new_scheme: None,
            },
            SwapBinding {
                name: Name::new("Main", "compute"),
                new_scheme: None,
            },
        ],
    );
    let report = session.swap_definitions(swap_req).expect("hot swap v2");
    assert_eq!(report.swapped_bindings.len(), 2);

    // Old live closure (`saved_fn`) still computes v1 (`5 + 7 = 12`) after hot swap!
    let task_old = debugger_support::start(&mut session, "run_old", ExecutionTier::Engine);
    assert_eq!(
        debugger_support::finished(debugger_support::advance(
            &mut session,
            task_old,
            StepMode::Continue,
        )),
        "12"
    );

    // New call to `run_new` picks up hot-swapped v2 (`100 + 7 * 2 = 114`)!
    let task_new = debugger_support::start(&mut session, "run_new", ExecutionTier::Engine);
    assert_eq!(
        debugger_support::finished(debugger_support::advance(
            &mut session,
            task_new,
            StepMode::Continue,
        )),
        "114"
    );

    assert_eq!(session.shutdown(), Ok(()));
}

fn measure_tiers(
    interp_bc: &engine::Prepared,
    cr_prepared: &native::Prepared,
    llvm_prepared: &native::Prepared,
    cr_compile_us: u128,
) {
    for &(label, iters) in &[
        ("short_1k", 1_000),
        ("repl_10k", 10_000),
        ("sustained_250k", 250_000),
    ] {
        let mut h_i = Heap::new();
        let t0 = Instant::now();
        let r_i = engine::execute_prepared_outcome(
            &mut h_i,
            interp_bc,
            vec![Value::Int(iters), Value::Int(12345)],
            500_000_000,
            HostMode::Deterministic,
        );
        let interp_us = t0.elapsed().as_micros();
        let v_i = match r_i.outcome {
            ProgramOutcome::Returned(Value::Int(n)) => n,
            other => panic!("interp: {other:?}"),
        };
        h_i.finish().expect("interp finish");

        let t1 = Instant::now();
        let (v_cr, _) = run_prepared_int(
            cr_prepared,
            vec![Value::Int(iters), Value::Int(12345)],
            500_000_000,
            BailoutHook::None,
            RegionBailoutHook::None,
        );
        let cr_us = t1.elapsed().as_micros();

        let t2 = Instant::now();
        let (v_ll, _) = run_prepared_int(
            llvm_prepared,
            vec![Value::Int(iters), Value::Int(12345)],
            500_000_000,
            BailoutHook::None,
            RegionBailoutHook::None,
        );
        let ll_us = t2.elapsed().as_micros();
        assert_eq!((v_i, v_cr), (v_ll, v_ll), "all tiers must match on {label}");
        eprintln!(
            "[#2539 {label}] interp={interp_us}us cranelift={cr_us}us (compile={cr_compile_us}us) llvm_wasm={ll_us}us"
        );
    }
}

#[test]
fn llvm_loop_backend_matches_cranelift_and_reference_and_reports_timings() {
    if !llvm_toolchain_available() {
        eprintln!("skipping LLVM hot-region backend test: opt/llc/wasm-ld not in PATH");
        return;
    }
    let loop_entry = entry("hot_int_loop");
    let program = lower_source(EVAL_SRC, slice::from_ref(&loop_entry));
    let (ref_val, _) = run_reference_rendered(
        &program,
        &loop_entry,
        vec![Value::Int(2000), Value::Int(12345)],
        10_000_000,
    );

    // 1. LLVM loop backend through pre-Wasm `compile_loop_plan` seam.
    let llvm_backend = Arc::new(LlvmLoopRegionBackend::new());
    let bc_llvm = engine::prepare(&program, &loop_entry).expect("prepare bc");
    let llvm_prepared =
        compile_prepared_with_backend(bc_llvm, Arc::clone(&llvm_backend) as Arc<dyn RegionBackend>)
            .expect("compile llvm loop");
    assert!(llvm_prepared.compiled_loops() >= 1);
    let (got_llvm, _) = run_prepared_int(
        &llvm_prepared,
        vec![Value::Int(2000), Value::Int(12345)],
        10_000_000,
        BailoutHook::None,
        RegionBailoutHook::None,
    );
    assert_eq!(got_llvm.to_string(), ref_val);

    let (got_trap, trap_cnt) = run_prepared_int(
        &llvm_prepared,
        vec![Value::Int(2000), Value::Int(12345)],
        10_000_000,
        BailoutHook::ForceWasmTrap,
        RegionBailoutHook::None,
    );
    assert_eq!(got_trap.to_string(), ref_val);
    assert!(trap_cnt.loop_bailouts >= 1);

    let (got_fuel, fuel_cnt) = run_prepared_int(
        &llvm_prepared,
        vec![Value::Int(2000), Value::Int(12345)],
        10_000_000,
        BailoutHook::ForceFuelBailoutAfter(100),
        RegionBailoutHook::None,
    );
    assert_eq!(got_fuel.to_string(), ref_val);
    assert!(fuel_cnt.loop_bailouts >= 1);

    // Measure Cranelift vs Interpreter vs LLVM->Wasm on the pure integer loop.
    // Note: pass `RegionBailoutHook::ForceBeforeCall(Guard)` when testing pure loop entry directly,
    // or call the loop directly! Notice `hot_int_loop` is ALSO a compiled pure region, so
    // `native::prepare` runs the whole function in the pure region unless guarded.
    let t_cr_c0 = Instant::now();
    let cr_prepared = native::prepare(&program, &loop_entry).expect("cranelift");
    let cr_compile_us = t_cr_c0.elapsed().as_micros();
    let interp_bc = engine::prepare(&program, &loop_entry).expect("interp");
    measure_tiers(&interp_bc, &cr_prepared, &llvm_prepared, cr_compile_us);

    let m = llvm_backend.metrics_snapshot();
    eprintln!(
        "[#2539 llvm metrics] compiles={} compile_us={} cache_bytes={} calls={} transfers_in={} transfers_out={} bailouts={}",
        m.compile_count,
        m.compile_nanos / 1_000,
        m.cache_bytes,
        m.exec_calls,
        m.transfers_in,
        m.transfers_out,
        m.bailouts,
    );
    assert!(m.compile_count >= 1 && m.cache_bytes > 0 && m.exec_calls >= 3);
}
