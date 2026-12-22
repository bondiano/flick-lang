//! Runtime single-receiver-evaluation and update parity tests comparing
//! explicit callback loans with `use p <- borrow_owned recv` continuation
//! sugar (`#1284`).

mod common;

use std::process::Command;

use common::{APP, flick_in, project};

const MAIN_FL: &str = r#"module App.Main exposing (main)

import Host
import Platform
import Ref

type alias Counter = { id : Int; mut count : Int }

make_counter : Int ->{Alloc} Owned Counter
let make_counter n = { id = n; count = 0 }

next_owner : Ref Int ->{State} Owned Counter
let next_owner calls =
  Ref.update calls (+ 1)
  make_counter (Ref.get calls)

by_callback : Ref Int ->{State} Int
let by_callback calls =
  borrow_owned (next_owner calls) (fun loc ->
    loc.count = loc.id * 10 + 3
    loc.count
  )

by_use_sugar : Ref Int ->{State} Int
let by_use_sugar calls =
  use loc <- borrow_owned (next_owner calls)
  loc.count = loc.id * 10 + 3
  loc.count

sequential_use : Unit ->{State} Int
let sequential_use () =
  let c = make_counter 7
  let first =
    use loc <- borrow_owned c
    loc.count = loc.count + 4
    loc.count
  let second =
    use loc <- borrow_owned c
    loc.count = loc.count + 5
    loc.count
  let id =
    use view <- borrow_read c
    view.id
  ignore c
  first * 100 + second * 10 + id

main : Unit ->{State, Host.Console} Unit
let main () =
  let cb_calls = Ref.make 0
  let cb_val = by_callback cb_calls
  let use_calls = Ref.make 0
  let use_val = by_use_sugar use_calls
  let seq_val = sequential_use ()
  Platform.stdout_line
    ("cb="
      ++ show cb_val
      ++ " calls="
      ++ show (Ref.get cb_calls)
      ++ " use="
      ++ show use_val
      ++ " calls="
      ++ show (Ref.get use_calls)
      ++ " seq="
      ++ show seq_val)
"#;

#[test]
fn borrow_syntax_use_sugar_and_callback_check_cleanly_1284() {
    let root = project(
        "borrow_syntax_1284_check",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    let out = flick_in(&root, &["check"]);
    assert!(
        out.status.success(),
        "check failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
#[ignore = "runs JS build and Node via official component; run `just e2e-tests`"]
fn borrow_syntax_evaluates_observable_receiver_once_in_both_forms_1284() {
    let root = project(
        "borrow_syntax_1284_run",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    let build = flick_in(&root, &["build", "--target", "js"]);
    assert!(
        build.status.success(),
        "JS build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new("node")
        .arg(root.join("dist/flick-main.js"))
        .current_dir(&root)
        .output()
        .expect("node executes");
    assert!(
        run.status.success(),
        "node failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "cb=13 calls=1 use=13 calls=1 seq=497\n"
    );
}
