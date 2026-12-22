//! Reference-model and counted-VM tests for versioned `AtomicRef` snapshot
//! publication (`#1288`).

use flick_model::eval::Outcome;
use flick_model::run;
use flick_model::syntax::Path as ModelPath;
use flick_vm::reference::{Heap, ProgramOutcome};

const ATOMIC_REF_SOURCE: &str = r#"module App.AtomicRefModel exposing (main)

import AtomicRef
import Host
import Platform

type NoEq =
  | ValA Int
  | ValB Int
  | ValC Int

decode : NoEq -> Int
let decode v =
  match v with
  | ValA n -> n
  | ValB n -> n + 100
  | ValC n -> n + 200

main : Unit ->{State, Host.Console} Unit
let main () =
  let r1 = AtomicRef.make (ValA 7)
  let r2 = AtomicRef.make (ValA 7)
  let t0 = AtomicRef.load r1
  let other0 = AtomicRef.load r2
  let cross_ok = AtomicRef.compare_and_set other0 (ValC 9) r1
  let swapped = AtomicRef.swap (ValB 1) r1
  let t2 = AtomicRef.publish (ValA 7) r1
  let stale_ok = AtomicRef.compare_and_set t0 (ValC 3) r1
  let (cx_stale_ver, cx_fresh_ver, cur_val) =
    match AtomicRef.compare_exchange t0 (ValC 3) r1 with
    | Ok _ -> (-1i64, -1i64, -1)
    | Err obs ->
      match AtomicRef.compare_exchange obs (ValC 5) r1 with
      | Ok next -> (AtomicRef.version obs, AtomicRef.version next, decode (AtomicRef.value next))
      | Err _ -> (AtomicRef.version obs, -2i64, -2)
  Platform.stdout_line
    (show cross_ok
      ++ ","
      ++ show stale_ok
      ++ ","
      ++ show (AtomicRef.same_publication swapped t0)
      ++ ","
      ++ show (AtomicRef.same_publication t0 t2)
      ++ ","
      ++ show (decode (AtomicRef.value t0))
      ++ ","
      ++ show cx_stale_ver
      ++ ","
      ++ show cx_fresh_ver
      ++ ","
      ++ show cur_val)
"#;

const EXPECTED_STDOUT: &str = "false,false,true,false,7,2,3,205\n";

#[test]
fn atomic_ref_runs_identically_in_model_and_counted_vm_1288() {
    let modules = run::compile_source(ATOMIC_REF_SOURCE).expect("atomic ref source compiles");
    let program = run::program(&modules);
    let main = ModelPath::new("App.AtomicRefModel", "main");

    let model_ran = run::run_main(&program, &main, 10_000_000);
    assert!(
        matches!(model_ran.outcome, Outcome::Value(_)),
        "model failed: {:?}",
        model_ran.outcome
    );
    assert_eq!(model_ran.stdout, EXPECTED_STDOUT);

    let mut heap = Heap::new();
    let report = run::run_main_counted_outcome(&mut heap, &modules, &main, 10_000_000, false)
        .expect("counted VM lowers");
    assert!(
        matches!(report.outcome, ProgramOutcome::Returned(_)),
        "counted VM failed: {:?}",
        report.outcome
    );
    assert_eq!(report.stdout, EXPECTED_STDOUT);
    if let ProgramOutcome::Returned(value) = report.outcome {
        heap.drop_value(value).expect("drop return value");
    }
    heap.finish().expect("zero leaked heap slots");
}
