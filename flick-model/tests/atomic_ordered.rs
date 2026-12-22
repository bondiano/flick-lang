//! Reference-model and counted-VM tests for validated memory orders
//! (`Atomic.Ordered`, `#1287`).

use flick_model::eval::Outcome;
use flick_model::run;
use flick_model::syntax::Path as ModelPath;
use flick_vm::reference::{Heap, ProgramOutcome};

const ORDERED_SOURCE: &str = r#"module App.AtomicOrderedModel exposing (main)

import Atomic
import Atomic.Ordered as Ordered
import Host
import List
import Platform
import Record

all_orders : List Ordered.MemoryOrder
let all_orders =
  [
    Ordered.OrderRelaxed,
    Ordered.OrderAcquire,
    Ordered.OrderRelease,
    Ordered.OrderAcqRel,
    Ordered.OrderSeqCst,
  ]

is_ok : Result e a -> Bool
let is_ok r =
  match r with
  | Ok _ -> true
  | Err _ -> false

count_ok : List Bool -> Int
let count_ok xs = List.length (List.filter identity xs)

main : Unit ->{State, Host.Console} Unit
let main () =
  let c1 : { atomic x : Int } = { x = 10 }
  let c2 : { atomic x : Int } = { x = 10 }
  let d1 = Atomic.fetch_add_field (Record.label : Record.Label "x") 5 c1
  let d2 = Ordered.fetch_add_field Ordered.SeqCst (Record.label : Record.Label "x") 5 c2
  let _ = Atomic.compare_and_set_field (Record.label : Record.Label "x") 15 40 c1
  let _ =
    Ordered.compare_and_set_field Ordered.SeqCst Ordered.SeqCst (Record.label : Record.Label "x") 15 40 c2
  let parity =
    d1 == d2
      && Atomic.load_field (Record.label : Record.Label "x") c1
        == Ordered.load_field Ordered.SeqCst (Record.label : Record.Label "x") c2
  let loads = count_ok (List.map (fun o -> is_ok (Ordered.validate_load_order o)) all_orders)
  let stores = count_ok (List.map (fun o -> is_ok (Ordered.validate_store_order o)) all_orders)
  let rmws = count_ok (List.map (fun o -> is_ok (Ordered.validate_rmw_order o)) all_orders)
  let cas =
    count_ok
      (List.flat_map
        (fun s -> List.map (fun f -> is_ok (Ordered.validate_cas_orders s f)) all_orders)
        all_orders)
  let bad =
    Ordered.try_store_field Ordered.OrderAcquire (Record.label : Record.Label "x") 999 c1
  let intact = Atomic.load_field (Record.label : Record.Label "x") c1 == 40
  let bad_ok = bad == Err (Ordered.InvalidStoreOrder Ordered.OrderAcquire) && intact
  Platform.stdout_line
    (show parity
      ++ ","
      ++ show loads
      ++ ","
      ++ show stores
      ++ ","
      ++ show rmws
      ++ ","
      ++ show cas
      ++ ","
      ++ show bad_ok)
"#;

const EXPECTED_STDOUT: &str = "true,3,3,5,9,true\n";

#[test]
fn atomic_ordered_runs_identically_in_model_and_counted_vm_1287() {
    let modules = run::compile_source(ORDERED_SOURCE).expect("atomic ordered source compiles");
    let program = run::program(&modules);
    let main = ModelPath::new("App.AtomicOrderedModel", "main");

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
