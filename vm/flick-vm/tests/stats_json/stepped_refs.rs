//! A cooperative yield must not pin every request-local cell in the session.

use super::{HostMode, Name, build_static_image, lower_program};
use flick_vm::session::{EvalOutcome, ExecutionTier, StepEvalOutcome, StepOutcome, VmSession};

#[test]
fn stepped_requests_reclaim_dead_refs_and_preserve_a_live_cycle() {
    let (program, entry, root) = lower_program(
        r"
module StatsBench exposing (main)

import Host
import Platform
import Ref

type Node = Node Int (Ref (Option Node))

main : Unit ->{State, Host.Console} Unit
let main () =
  let live : Ref (Option Node) = Ref.make None
  Ref.set live (Some (Node 42 live))
  let mut i = 0
  let mut ok = 0
  while i < 2048 do
    let cell = Ref.make i
    if Ref.get cell == i then ok = ok + 1
    i = i + 1
  match Ref.get live with
  | Some (Node n alias) ->
      if Ref.same alias live then Platform.stdout_line (show (ok + n))
  | None -> Platform.stdout_line (show 0)
",
    );
    let image = build_static_image(program, vec![], Some(entry.clone()), Some(root))
        .expect("build stepped server");
    for tier in [ExecutionTier::Reference, ExecutionTier::Engine] {
        let mut session = VmSession::with_host_mode(HostMode::Deterministic);
        session.set_tier(tier);
        session.load_image(&image).expect("load stepped server");
        session.start_eval_loaded(&entry, true).expect("start main");
        if tier == ExecutionTier::Engine {
            assert!(session.cached_engine_stats(&entry).is_some());
        }

        // Every entry in SessionPersistentState.cells holds at least one
        // counted slot. Sample the session heap before teardown, including
        // the Engine's exported cells, even when the hot heap has shrunk.
        let baseline = session.heap_inventory().total;
        let mut yields = 0;
        loop {
            let outcome = session.step(256);
            let slots = session.heap_inventory().total;
            assert!(
                slots <= baseline + 256,
                "{tier:?} after {yields} yields: {slots} live slots, baseline {baseline}"
            );
            match outcome {
                StepOutcome::Yielded { fuel_used } => {
                    assert!(fuel_used > 0);
                    yields += 1;
                    assert!(yields < 10_000, "{tier:?} did not finish");
                }
                StepOutcome::Completed(EvalOutcome::Value { stdout, .. }) => {
                    assert_eq!(stdout, "2090\n", "{tier:?}");
                    break;
                }
                other => panic!("{tier:?} unexpected step outcome: {other:?}"),
            }
        }
        assert!(yields >= 32, "{tier:?} only yielded {yields} times");
        session.shutdown().expect("release all session roots");
    }
}

#[test]
fn interleaved_engine_tasks_keep_distinct_cycles_while_reclaiming_transient_refs() {
    let (program, _, _) = lower_program(
        r"
module StatsBench exposing (main, first, second, constant)

import Host
import Platform
import Ref

type Node = Node Int (Ref (Option Node))

visit : Int ->{State} Int
let visit tag =
  let live : Ref (Option Node) = Ref.make None
  Ref.set live (Some (Node tag live))
  let mut i = 0
  let mut ok = 0
  while i < 512 do
    let cell = Ref.make (Some (i + tag))
    if Ref.get cell == Some (i + tag) then ok = ok + 1
    i = i + 1
  match Ref.get live with
  | Some (Node n alias) -> if Ref.same alias live then ok + n else -1
  | None -> -2

first : Unit ->{State} Int
let first () = visit 11

second : Unit ->{State} Int
let second () = visit 37

constant : Int
let constant = 42

main : Unit ->{State, Host.Console} Unit
let main () = Platform.stdout_line (show (first () + second () + constant))
",
    );
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.load_program(&program);
    // Unequal slices vary the positions of the two stacks at collection.
    // The faster task also finishes while the other still owns its cycle.
    let mut tasks =
        [("first", 97, "523"), ("second", 113, "549")].map(|(name, slice, expected)| {
            let task = session
                .start_step_call(&Name::new("StatsBench", name), ExecutionTier::Engine)
                .expect("start stepped function");
            (Some(task), slice, expected)
        });
    let baseline = session.heap_inventory().total;
    let mut rounds = 0;
    let mut shared_rounds = 0;
    while tasks.iter().any(|(task, _, _)| task.is_some()) {
        rounds += 1;
        assert!(rounds < 10_000, "stepped calls did not finish");
        if tasks.iter().all(|(task, _, _)| task.is_some()) {
            shared_rounds += 1;
            if shared_rounds == 8 {
                // Both stacks now own cycles invisible to this synchronous call.
                assert_eq!(
                    session.eval_existing_on_tier(
                        ExecutionTier::Engine,
                        &Name::new("StatsBench", "constant"),
                    ),
                    EvalOutcome::Value {
                        rendered: "42".to_owned(),
                        stdout: String::new(),
                    }
                );
            }
        }
        for (task, slice, expected) in &mut tasks {
            let Some(id) = *task else { continue };
            match session
                .step_eval(id, *slice)
                .expect("advance stepped function")
            {
                StepEvalOutcome::Running { steps_taken } => assert!(steps_taken > 0),
                StepEvalOutcome::Finished(outcome) => {
                    assert_eq!(
                        outcome,
                        EvalOutcome::Value {
                            rendered: (*expected).to_owned(),
                            stdout: String::new(),
                        }
                    );
                    *task = None;
                }
            }
            let slots = session.heap_inventory().total;
            assert!(
                slots <= baseline + 256,
                "round {rounds}: {slots} live session slots, baseline {baseline}"
            );
        }
    }
    assert!(
        shared_rounds >= 32,
        "only {shared_rounds} interleaved rounds"
    );
    session
        .shutdown()
        .expect("release both tasks' session roots");
}
