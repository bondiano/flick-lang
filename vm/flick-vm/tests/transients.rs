//! End-to-end VM regression tests for bounded edit-token transient collection
//! sessions (`#2563`) across `HashMap`, `HashSet`, `Trie`, and `HashRing` on
//! both Reference and Engine tiers.

#[path = "hamt_collections_support/mod.rs"]
#[allow(dead_code)]
mod support;

use std::io;
use std::path::{Path, PathBuf};
use std::time::Instant;

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::{self, execute_prepared_outcome_measured};
use flick_vm::reference::{self, Error, Heap, HostMode, LimitKind, ProgramOutcome, Stats, Value};
use flick_vm::session::render_value;

use support::{measure_reference_fuel, run_engine, run_reference};

struct TestHost {
    path: PathBuf,
    source: Vec<u8>,
}

impl project::Host for TestHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == self.path {
            return Ok(self.source.clone());
        }
        Err(io::Error::new(io::ErrorKind::NotFound, "missing"))
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(&["std"])
    }
}

fn lower_mode(src: &str, roots: &[&Name], with_transients: bool) -> Program {
    let path = PathBuf::from("/virtual/TransientsTest.fl");
    let host = TestHost {
        path: path.clone(),
        source: src.as_bytes().to_vec(),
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
    if with_transients {
        perceus::lower_roots_with_declarations(modules.iter(), decls, roots).expect("lower on")
    } else {
        perceus::lower_roots_with_declarations_without_transients(modules.iter(), decls, roots)
            .expect("lower off")
    }
}

const CORE_WORKLOADS: &str = r#"
module App.Transients exposing (
  map_fold_build,
  map_loop_overwrite_remove,
  map_custom_collisions,
  set_fold_build,
  trie_fold_ops,
  ring_fold_ops,
  midpoint_snapshot_all,
  alias_and_closure_safety,
  failing_update_mid_session
)

import EqHash
import Fail
import HashMap
import HashSet
import HashRing
import List
import Std.Base exposing (identity)
import Trie

type error AbortBoom = AbortBoom String

map_fold_build : Int -> (Int, Option Int, Option Int, Option Int)
let map_fold_build n =
  let m = List.fold_left (fun acc i -> HashMap.insert i (i * 3 + 1) acc) HashMap.empty (List.range 0 n)
  (HashMap.size m, HashMap.get 0 m, HashMap.get (n / 2) m, HashMap.get (n - 1) m)

map_loop_overwrite_remove : Int -> (Int, Option Int, Option Int, Option Int)
let map_loop_overwrite_remove n =
  let mut m = HashMap.empty
  let mut i = 0
  while i < n do
    m = HashMap.insert i (i * 2) m
    i = i + 1
  let mut j = 0
  while j < n do
    if j % 2 == 0 then
      m = HashMap.modify j (+ 10) m
    else
      m = HashMap.remove j m
    j = j + 1
  (HashMap.size m, HashMap.get 0 m, HashMap.get 1 m, HashMap.get 4 m)

map_custom_collisions : Int -> (Int, Int, Option Int)
let map_custom_collisions n =
  EqHash.with (==) (% 7) (fun w ->
    let m =
      List.fold_left
        (fun acc i ->
          let acc1 = HashMap.insert i (i * 5) acc
          if i >= 10 && i % 3 == 0 then HashMap.remove (i - 10) acc1 else acc1
        )
        (HashMap.with w)
        (List.range 0 n)
    let m2 = List.fold_left (fun acc i -> HashMap.insert i (i + 100) acc) m (List.range 0 20)
    (HashMap.size m2, List.length (HashMap.to_list m2), HashMap.get 14 m2)
  )

set_fold_build : Int -> (Int, Bool, Bool)
let set_fold_build n =
  let s = List.fold_left (fun acc i -> HashSet.insert (i % (n / 2)) acc) HashSet.empty (List.range 0 n)
  let s2 = List.fold_left (fun acc i -> HashSet.remove i acc) s (List.range 0 10)
  (HashSet.size s2, HashSet.member 5 s2, HashSet.member 15 s2)

trie_fold_ops : Int -> (Int, Option Int, Option Int, Option Int, Int)
let trie_fold_ops n =
  let t0 =
    List.fold_left
      (fun acc i -> Trie.insert ("key_" ++ show (i % 40) ++ "_" ++ show i) i acc)
      (Trie.insert "" 999 Trie.empty)
      (List.range 0 n)
  let t1 =
    List.fold_left
      (fun acc i ->
        let k = "key_" ++ show (i % 40) ++ "_" ++ show i
        if i % 3 == 0 then Trie.remove k acc else Trie.modify k (+ 1000) acc
      )
      t0
      (List.range 0 (n / 2))
  (
    Trie.size t1,
    Trie.get "" t1,
    Trie.get "key_0_0" t1,
    Trie.get "key_1_1" t1,
    List.length (Trie.keys_with_prefix "key_1_" t1),
  )

ring_fold_ops : Int -> (Bool, Bool, Option String, Int)
let ring_fold_ops n =
  let base = HashRing.make { baseWeight = Some 16 } (fun key -> key)
  let r0 =
    List.fold_left
      (fun acc i -> HashRing.add { weight = Some 1.0 } ("node-" ++ show i) acc)
      base
      (List.range 0 n)
  let r1 =
    List.fold_left
      (fun acc i ->
        if i % 4 == 0 then
          HashRing.remove ("node-" ++ show i) acc
        else
          HashRing.add { weight = Some 2.0 } ("node-" ++ show i) acc
      )
      r0
      (List.range 0 (n / 2))
  let shard_count =
    match HashRing.get_shards 16 r1 with
    | Some xs -> List.length xs
    | None -> 0
  (HashRing.has "node-0" r1, HashRing.has "node-1" r1, HashRing.get "alpha" r1, shard_count)

midpoint_snapshot_all : Int -> (Int, Option Int, Int, Option Int, Int, Option Int, Option Int, Bool, Bool)
let midpoint_snapshot_all n =
  let mid_map = List.fold_left (fun acc i -> HashMap.insert i i acc) HashMap.empty (List.range 0 n)
  let next_map =
    List.fold_left
      (fun acc i ->
        if i % 2 == 0 then HashMap.insert i (i + 5000) acc else HashMap.remove i acc
      )
      mid_map
      (List.range 0 n)
  let mid_trie =
    List.fold_left (fun acc i -> Trie.insert ("p/" ++ show i) i acc) Trie.empty (List.range 0 80)
  let next_trie =
    List.fold_left
      (fun acc i ->
        if i % 2 == 0 then Trie.insert ("p/" ++ show i) (i + 900) acc else Trie.remove ("p/" ++ show i) acc
      )
      mid_trie
      (List.range 0 80)
  let base_ring = HashRing.make { baseWeight = Some 8 } (fun key -> key)
  let mid_ring =
    List.fold_left
      (fun acc i -> HashRing.add { weight = None } ("r-" ++ show i) acc)
      base_ring
      (List.range 0 12)
  let next_ring =
    List.fold_left
      (fun acc i -> HashRing.remove ("r-" ++ show i) acc)
      mid_ring
      (List.range 0 6)
  (
    HashMap.size mid_map,
    HashMap.get 10 mid_map,
    HashMap.size next_map,
    HashMap.get 10 next_map,
    Trie.size mid_trie,
    Trie.get "p/10" mid_trie,
    Trie.get "p/10" next_trie,
    HashRing.has "r-0" mid_ring,
    HashRing.has "r-0" next_ring,
  )

alias_and_closure_safety : Unit -> (Option Int, Option Int, Option Int, Option Int)
let alias_and_closure_safety () =
  let m0 = HashMap.insert 1 10 (HashMap.insert 2 20 HashMap.empty)
  let holder = { snap = m0 }
  let getter = HashMap.get _ m0
  let m1 = HashMap.insert 1 99 (HashMap.insert 3 30 (HashMap.remove 2 m0))
  (HashMap.get 1 holder.snap, getter 2, HashMap.get 1 m1, HashMap.get 2 m1)

failing_update_mid_session : Int -> (Option Int, Int)
let failing_update_mid_session n =
  let base = List.fold_left (fun acc i -> HashMap.insert i i acc) HashMap.empty (List.range 0 32)
  let res =
    try
      let built =
        List.fold_left
          (fun acc i ->
            if i == n / 2 then
              let _ = Fail.fail (AbortBoom "boom")
              acc
            else
              HashMap.insert i (i + 1000) acc
          )
          base
          (List.range 0 n)
      HashMap.size built
    with
    | AbortBoom _ -> -1
  (HashMap.get 5 base, res)
"#;

fn assert_parity_and_stats(
    src: &str,
    entry: &Name,
    arg: Value,
    expect_sessions: bool,
    expect_fewer_allocs: bool,
) -> (Stats, Stats, Stats, Stats) {
    let prog_on = lower_mode(src, &[entry], true);
    let prog_off = lower_mode(src, &[entry], false);
    let prep_on = engine::prepare(&prog_on, entry).expect("prepare on");
    let prep_off = engine::prepare(&prog_off, entry).expect("prepare off");

    let (ref_on, r_stats_on) = run_reference(
        &prog_on,
        entry,
        vec![arg.representation()],
        200_000_000,
        true,
    );
    let (ref_off, r_stats_off) = run_reference(
        &prog_off,
        entry,
        vec![arg.representation()],
        200_000_000,
        true,
    );
    let (eng_on, e_stats_on, _) =
        run_engine(&prep_on, vec![arg.representation()], 200_000_000, true);
    let (eng_off, e_stats_off, _) = run_engine(&prep_off, vec![arg], 200_000_000, true);

    assert_eq!(ref_on, ref_off, "reference parity mismatch for {entry:?}");
    assert_eq!(ref_on, eng_on, "engine parity mismatch for {entry:?}");
    assert_eq!(
        eng_on, eng_off,
        "engine transient/persistent mismatch for {entry:?}"
    );

    if expect_sessions {
        assert!(
            r_stats_on.transient_sessions_entered >= 1,
            "reference {entry:?} did not enter a transient session: {r_stats_on:?}"
        );
        assert!(
            e_stats_on.transient_sessions_entered >= 1,
            "engine {entry:?} did not enter a transient session: {e_stats_on:?}"
        );
        assert!(
            r_stats_on.transient_in_place_edits > 0 && e_stats_on.transient_in_place_edits > 0,
            "expected in-place edits for {entry:?}: ref={r_stats_on:?}, eng={e_stats_on:?}"
        );
    }
    if expect_fewer_allocs {
        assert!(
            e_stats_on.allocations < e_stats_off.allocations,
            "expected fewer engine allocations for {entry:?}: on={}, off={}",
            e_stats_on.allocations,
            e_stats_off.allocations
        );
        assert!(
            r_stats_on.allocations < r_stats_off.allocations,
            "expected fewer reference allocations for {entry:?}: on={}, off={}",
            r_stats_on.allocations,
            r_stats_off.allocations
        );
    }
    (r_stats_on, r_stats_off, e_stats_on, e_stats_off)
}

#[test]
fn hashmap_and_hashset_transient_sessions_reduce_allocations_and_keep_parity() {
    let (_, _, e_fold_on, e_fold_off) = assert_parity_and_stats(
        CORE_WORKLOADS,
        &Name::new("App.Transients", "map_fold_build"),
        Value::Int(1_000),
        true,
        false,
    );
    assert!(
        e_fold_on.transient_copied_nodes * 5 < e_fold_on.transient_in_place_edits,
        "expected far more in-place edits than copied nodes: {e_fold_on:?}"
    );
    assert!(
        e_fold_on.transient_in_place_edits >= 900,
        "expected >=900 in-place edits on 1k fold: {e_fold_on:?}"
    );
    assert!(
        e_fold_on.allocations <= e_fold_off.allocations + 16,
        "expected near-optimal HAMT node count on 1k fold: on={}, off={}",
        e_fold_on.allocations,
        e_fold_off.allocations
    );

    let (_, _, e_loop_on, e_loop_off) = assert_parity_and_stats(
        CORE_WORKLOADS,
        &Name::new("App.Transients", "map_loop_overwrite_remove"),
        Value::Int(600),
        true,
        true,
    );
    assert!(
        e_loop_on.allocations * 2 < e_loop_off.allocations,
        "expected >2x allocation drop on let-mut overwrite/remove loop: on={}, off={}",
        e_loop_on.allocations,
        e_loop_off.allocations
    );

    assert_parity_and_stats(
        CORE_WORKLOADS,
        &Name::new("App.Transients", "map_custom_collisions"),
        Value::Int(300),
        true,
        false,
    );
    assert_parity_and_stats(
        CORE_WORKLOADS,
        &Name::new("App.Transients", "set_fold_build"),
        Value::Int(600),
        true,
        false,
    );
}

#[test]
fn trie_and_hashring_transient_sessions_work_and_reduce_allocations() {
    let (_, _, e_trie_on, e_trie_off) = assert_parity_and_stats(
        CORE_WORKLOADS,
        &Name::new("App.Transients", "trie_fold_ops"),
        Value::Int(200),
        true,
        true,
    );
    assert!(
        e_trie_on.allocations * 2 < e_trie_off.allocations,
        "expected >2x allocation drop on Trie session: on={}, off={}",
        e_trie_on.allocations,
        e_trie_off.allocations
    );

    let (_, _, e_ring_on, e_ring_off) = assert_parity_and_stats(
        CORE_WORKLOADS,
        &Name::new("App.Transients", "ring_fold_ops"),
        Value::Int(24),
        true,
        true,
    );
    // without a session `List.map` changes its list in place, which saves most
    assert!(
        e_ring_on.allocations < 2_600 && e_ring_on.allocations * 3 < e_ring_off.allocations * 2,
        "expected a third fewer allocations on HashRing session: on={}, off={}",
        e_ring_on.allocations,
        e_ring_off.allocations
    );
}

#[test]
fn retained_midpoint_snapshots_and_aliases_remain_bit_for_bit_unchanged() {
    let mid = Name::new("App.Transients", "midpoint_snapshot_all");
    let prog = lower_mode(CORE_WORKLOADS, &[&mid], true);
    let prep = engine::prepare(&prog, &mid).expect("prepare mid");
    let (r_out, r_stats) = run_reference(&prog, &mid, vec![Value::Int(200)], 200_000_000, true);
    let (e_out, e_stats, _) = run_engine(&prep, vec![Value::Int(200)], 200_000_000, true);
    assert_eq!(
        r_out,
        "(200, Some 10, 100, Some 5010, 80, Some 10, Some 910, true, false)"
    );
    assert_eq!(e_out, r_out);
    assert!(r_stats.transient_sessions_entered >= 4);
    assert!(e_stats.transient_sessions_entered >= 4);
    assert!(r_stats.transient_copied_nodes > 0 && e_stats.transient_copied_nodes > 0);
    assert!(r_stats.transient_in_place_edits > 0 && e_stats.transient_in_place_edits > 0);

    let alias = Name::new("App.Transients", "alias_and_closure_safety");
    let prog_a = lower_mode(CORE_WORKLOADS, &[&alias], true);
    let prep_a = engine::prepare(&prog_a, &alias).expect("prepare alias");
    let (ra, _) = run_reference(&prog_a, &alias, vec![Value::Unit], 50_000_000, true);
    let (ea, _, _) = run_engine(&prep_a, vec![Value::Unit], 50_000_000, true);
    assert_eq!(ra, "(Some 10, Some 20, Some 99, None)");
    assert_eq!(ea, ra);
}

#[test]
fn failing_update_and_resource_limits_abort_sessions_with_zero_leaks() {
    let fail = Name::new("App.Transients", "failing_update_mid_session");
    let prog_f = lower_mode(CORE_WORKLOADS, &[&fail], true);
    let prep_f = engine::prepare(&prog_f, &fail).expect("prepare fail");
    let (rf, _) = run_reference(&prog_f, &fail, vec![Value::Int(40)], 50_000_000, true);
    let (ef, _, _) = run_engine(&prep_f, vec![Value::Int(40)], 50_000_000, true);
    assert_eq!(rf, "(Some 5, -1)");
    assert_eq!(ef, rf);

    let targets = [
        (Name::new("App.Transients", "map_fold_build"), 80),
        (Name::new("App.Transients", "trie_fold_ops"), 40),
        (Name::new("App.Transients", "ring_fold_ops"), 12),
    ];
    let roots: Vec<&Name> = targets.iter().map(|(n, _)| n).collect();
    let prog = lower_mode(CORE_WORKLOADS, &roots, true);

    for (entry, n) in &targets {
        let prep = engine::prepare(&prog, entry).expect("prepare limit target");
        let full = measure_reference_fuel(&prog, entry, *n, 100_000_000);
        let step = (full / 16).max(1);
        for budget in (step..full).step_by(usize::try_from(step).expect("step")) {
            let mut rheap = Heap::new();
            let rep = reference::execute_program_outcome(
                &mut rheap,
                &prog,
                entry,
                vec![Value::Int(*n)],
                budget,
            );
            if let ProgramOutcome::Returned(v) = rep.outcome {
                let _ = render_value(&rheap, &v);
                rheap.drop_value(v).expect("drop ref");
            }
            rheap.finish().expect("reference zero leaks on OutOfFuel");

            let mut eheap = Heap::new();
            let (erep, _) = execute_prepared_outcome_measured(
                &mut eheap,
                &prep,
                vec![Value::Int(*n)],
                budget,
                HostMode::Deterministic,
            );
            if let ProgramOutcome::Returned(v) = erep.outcome {
                eheap.drop_value(v).expect("drop eng");
            }
            eheap.finish().expect("engine zero leaks on OutOfFuel");
        }

        // Heap-memory limit sweep during active transient session.
        for cap in [8_192usize, 16_384, 32_768] {
            let mut rheap = Heap::new();
            rheap.set_byte_limit(Some(cap));
            let rep = reference::execute_program_outcome(
                &mut rheap,
                &prog,
                entry,
                vec![Value::Int(*n)],
                100_000_000,
            );
            match rep.outcome {
                ProgramOutcome::Returned(v) => rheap.drop_value(v).expect("drop ref"),
                ProgramOutcome::Fault(Error::LimitExceeded(LimitKind::HeapMemory)) => {}
                other => panic!("unexpected ref heap-limit outcome for {entry:?}: {other:?}"),
            }
            rheap.finish().expect("reference zero leaks on HeapMemory");

            let mut eheap = Heap::new();
            eheap.set_byte_limit(Some(cap));
            let (erep, _) = execute_prepared_outcome_measured(
                &mut eheap,
                &prep,
                vec![Value::Int(*n)],
                100_000_000,
                HostMode::Deterministic,
            );
            match erep.outcome {
                ProgramOutcome::Returned(v) => eheap.drop_value(v).expect("drop eng"),
                ProgramOutcome::Fault(Error::LimitExceeded(LimitKind::HeapMemory)) => {}
                other => panic!("unexpected eng heap-limit outcome for {entry:?}: {other:?}"),
            }
            eheap.finish().expect("engine zero leaks on HeapMemory");
        }
    }
}

#[test]
#[ignore = "opt-in measurement harness for docs/backends/transients.md"]
fn measure_vm_transients_before_after() {
    for (name, n) in [
        ("map_fold_build", 10_000),
        ("map_loop_overwrite_remove", 4_000),
        ("set_fold_build", 8_000),
        ("trie_fold_ops", 800),
        ("ring_fold_ops", 40),
    ] {
        let entry = Name::new("App.Transients", name);
        let t0 = Instant::now();
        let p_on = lower_mode(CORE_WORKLOADS, &[&entry], true);
        let lu_on = t0.elapsed().as_micros();
        let t1 = Instant::now();
        let p_off = lower_mode(CORE_WORKLOADS, &[&entry], false);
        let lu_off = t1.elapsed().as_micros();
        let prep_on = engine::prepare(&p_on, &entry).expect("prep on");
        let prep_off = engine::prepare(&p_off, &entry).expect("prep off");
        let e0 = Instant::now();
        let (_, st_on, mt_on) = run_engine(&prep_on, vec![Value::Int(n)], 500_000_000, true);
        let dt_on = e0.elapsed().as_secs_f64() * 1e3;
        let e1 = Instant::now();
        let (_, st_off, mt_off) = run_engine(&prep_off, vec![Value::Int(n)], 500_000_000, true);
        let dt_off = e1.elapsed().as_secs_f64() * 1e3;
        println!(
            "VM {name}({n}): lu={lu_on}/{lu_off} ms={dt_on:.2}/{dt_off:.2} alloc={}/{} \
             sess={} in={} cp={} pk={}/{} disp={}/{} live={}",
            st_on.allocations,
            st_off.allocations,
            st_on.transient_sessions_entered,
            st_on.transient_in_place_edits,
            st_on.transient_copied_nodes,
            st_on.peak_live_objects,
            st_off.peak_live_objects,
            mt_on.dispatches,
            mt_off.dispatches,
            st_on.live_objects,
        );
    }
}
