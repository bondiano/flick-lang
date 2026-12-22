//! Reference-model and counted-VM execution tests for typed scalar atomic
//! fields and explicit RMW (`#1285`).

use flick_model::eval::Outcome;
use flick_model::run;
use flick_model::syntax::Path as ModelPath;
use flick_vm::reference::{Heap, ProgramOutcome};

const ATOMIC_SOURCE: &str = r#"module App.AtomicModel exposing (main)

import Atomic
import Host
import Platform
import Record

type alias Scalars =
  {
    atomic flag : Bool;
    atomic i32 : Int;
    atomic i8 : Int8;
    atomic u8 : UInt8;
    tag : String;
  }

make_scalars : Unit ->{Alloc} Scalars
let make_scalars () = { flag = false; i32 = 10; i8 = 126i8; u8 = 254u8; tag = "v1" }

main : Unit ->{State, Host.Console} Unit
let main () =
  let s = make_scalars ()
  let b0 = Atomic.load_field (Record.label : Record.Label "flag") s
  let b_prev = Atomic.swap_field (Record.label : Record.Label "flag") true s
  let cas_ok = Atomic.compare_and_set_field (Record.label : Record.Label "flag") true false s
  let cx_err = Atomic.compare_exchange_field (Record.label : Record.Label "flag") true true s
  let cx_ok = Atomic.compare_exchange_field (Record.label : Record.Label "flag") false true s
  let prev_add = Atomic.fetch_add_field (Record.label : Record.Label "i32") 5 s
  let prev_sub = Atomic.fetch_sub_field (Record.label : Record.Label "i32") 3 s
  let cur_i32 = Atomic.load_field (Record.label : Record.Label "i32") s
  let _ = Atomic.fetch_add_field (Record.label : Record.Label "i8") 3i8 s
  let i8_wrapped = Atomic.load_field (Record.label : Record.Label "i8") s
  let _ = Atomic.fetch_add_field (Record.label : Record.Label "u8") 5u8 s
  let u8_wrapped = Atomic.load_field (Record.label : Record.Label "u8") s
  Atomic.store_field (Record.label : Record.Label "i32") 99 s
  let copy : Scalars = { ...s; tag = "v2" }
  let copied = Atomic.load_field (Record.label : Record.Label "i32") copy
  Platform.stdout_line
    (show b0
      ++ ","
      ++ show b_prev
      ++ ","
      ++ show cas_ok
      ++ ","
      ++ show (cx_err == Err false)
      ++ ","
      ++ show (cx_ok == Ok false)
      ++ ","
      ++ show prev_add
      ++ ","
      ++ show prev_sub
      ++ ","
      ++ show cur_i32
      ++ ","
      ++ show (i8_wrapped == -127i8)
      ++ ","
      ++ show (u8_wrapped == 3u8)
      ++ ","
      ++ show copied)
"#;

const EXPECTED_STDOUT: &str = "false,false,true,true,true,10,15,12,true,true,99\n";

#[test]
fn atomic_fields_run_identically_in_model_and_counted_vm_1285() {
    let modules = run::compile_source(ATOMIC_SOURCE).expect("atomic source compiles");
    let program = run::program(&modules);
    let main = ModelPath::new("App.AtomicModel", "main");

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
