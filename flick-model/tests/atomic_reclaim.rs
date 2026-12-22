//! Counted reference-VM release accounting for `AtomicRef` paused readers and
//! repeated snapshot replacement (`#1290`).
//!
//! Verifies that a retained snapshot survives 200 replacements and that
//! quiescence releases every single retired snapshot slot (`Heap::finish()`
//! reports zero occupied/leaked slots).

use flick_model::run;
use flick_model::syntax::Path as ModelPath;
use flick_vm::reference::{Heap, ProgramOutcome};

const RECLAIM_SOURCE: &str = r#"module App.AtomicReclaimModel exposing (main)

import AtomicRef
import Host
import Platform

churn : AtomicRef.AtomicRef String -> Int -> Int ->{State} Unit
let rec churn ref current limit =
  if current > limit then
    ()
  else
    AtomicRef.store ("snap-" ++ show current) ref
    churn ref (current + 1) limit

main : Unit ->{State, Host.Console} Unit
let main () =
  let ref = AtomicRef.make "snap-0"
  let paused = AtomicRef.load ref
  churn ref 1 200
  let paused_ok =
    AtomicRef.value paused == "snap-0"
      && AtomicRef.version paused == 0i64
      && not (AtomicRef.compare_and_set paused "stale" ref)
  let cur = AtomicRef.load ref
  let fresh_ok =
    AtomicRef.value cur == "snap-200"
      && AtomicRef.version cur == 200i64
      && AtomicRef.compare_and_set cur "snap-final" ref
  Platform.stdout_line (show paused_ok ++ "," ++ show fresh_ok ++ "," ++ AtomicRef.get ref)
"#;

#[test]
fn counted_vm_releases_all_retired_snapshots_at_quiescence_1290() {
    let modules = run::compile_source(RECLAIM_SOURCE).expect("reclaim source compiles");
    let main = ModelPath::new("App.AtomicReclaimModel", "main");

    let mut heap = Heap::new();
    let report = run::run_main_counted_outcome(&mut heap, &modules, &main, 20_000_000, false)
        .expect("counted VM lowers");
    assert!(
        matches!(report.outcome, ProgramOutcome::Returned(_)),
        "counted VM failed: {:?}",
        report.outcome
    );
    assert_eq!(report.stdout, "true,true,snap-final\n");
    if let ProgramOutcome::Returned(value) = report.outcome {
        heap.drop_value(value).expect("drop return value");
    }
    // Every retired snapshot (200 churn publications + initial + final) must
    // be released with zero leaked heap slots once the paused reader exits.
    heap.finish()
        .expect("zero leaked heap slots after quiescent reclamation");
}
