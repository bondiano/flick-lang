//! Reference-model and counted-VM tests for separated one-shot (`try_modify`)
//! and retrying (`modify_retry`) `AtomicRef` callbacks (`#1289`).

use flick_model::eval::Outcome;
use flick_model::run;
use flick_model::syntax::Path as ModelPath;
use flick_vm::reference::{Heap, ProgramOutcome};

const MODIFY_SOURCE: &str = r#"module App.AtomicRefModifyModel exposing (main)

import AtomicRef
import Host
import Platform
import Ref

main : Unit ->{State, Host.Console} Unit
let main () =
  let r1 = AtomicRef.make 0
  let c1 = Ref.make 0
  let try_res =
    AtomicRef.try_modify_before_cas
      (fun _ ->
        Ref.update c1 (+ 1)
        AtomicRef.store 10 r1
      )
      (fun cur -> (cur + 100, cur + 1))
      r1
  let try_ok =
    match try_res with
    | AtomicRef.Conflict obs ->
      AtomicRef.value obs == 10 && Ref.get c1 == 1 && AtomicRef.get r1 == 10
    | AtomicRef.Committed _ _ -> false
  let r2 = AtomicRef.make 0
  let c2 = Ref.make 0
  let seen = Ref.make []
  let retry_out =
    AtomicRef.modify_retry_before_cas
      (fun attempt snap ->
        Ref.update c2 (+ 1)
        Ref.update seen (++ [AtomicRef.value snap])
        if attempt == 1 then AtomicRef.store 10 r2 else ()
      )
      (fun cur -> (cur + 1, cur + 1))
      r2
  let retry_ok =
    retry_out == 11
      && AtomicRef.get r2 == 11
      && Ref.get c2 == 2
      && Ref.get seen == [0, 10]
  Platform.stdout_line (show try_ok ++ "," ++ show retry_ok)
"#;

const EXPECTED_STDOUT: &str = "true,true\n";

#[test]
fn atomic_ref_modify_runs_identically_in_model_and_counted_vm_1289() {
    let modules = run::compile_source(MODIFY_SOURCE).expect("atomic ref modify source compiles");
    let program = run::program(&modules);
    let main = ModelPath::new("App.AtomicRefModifyModel", "main");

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
