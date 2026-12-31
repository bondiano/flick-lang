//! `OwnedArray.freeze_zero_copy` and `share` give the storage itself away, or
//! the target refuses the program. Host code inside the program holds on to
//! the storage and writes to it afterwards: a list that shows the write is the
//! storage and no copy of it.

mod common;

use std::process::Command;

use common::{APP, flick_in, project};

const MAIN_FL: &str = r#"module App.Main exposing (main)

import Host
import List
import OwnedArray exposing (OwnedArray)
import Platform

foreign module inline """
  let slots;
  let copies = 0;
  for (const name of ["slice", "concat", "map", "filter", Symbol.iterator]) {
    const plain = Array.prototype[name];
    Array.prototype[name] = function (...args) {
      if (this.length >= 1000) copies += 1;
      return plain.apply(this, args);
    };
  }
  """

/// Keeps the storage of the array and starts to count the walks over a whole one.
watch : OwnedArray Int ->{IO} OwnedArray Int
foreign watch from inline "(arr) => { slots = arr.backing.slots; copies = 0; return arr; }"
  owned 0
  reviewed "inline@1.0.0"

/// Appends to the kept storage and gives the walks since `watch`.
write_behind : Unit ->{IO} Int
foreign write_behind from inline "() => { const seen = copies; slots.push(-1); return seen; }"
  arity 0

report : String -> Result (OwnedArray Int) (List Int) ->{IO, Host.Console} Unit
let report name outcome =
  let copies = write_behind ()
  match outcome with
  | Ok xs -> Platform.stdout_line "\{name}: \{List.length xs} items, \{copies} copies"
  | Err arr ->
    let (len, arr) = OwnedArray.length arr
    ignore arr
    Platform.stdout_line "\{name}: owner of \{len} back, \{copies} copies"

wrote : OwnedArray Int ->{State} OwnedArray Int
let wrote arr =
  match OwnedArray.set 0 5 arr with
  | Ok arr -> arr
  | Err (_, arr) -> arr

main : Unit ->{IO, State, Host.Console} Unit
let main () =
  let many = List.range 0 5000
  report "whole" (OwnedArray.freeze_zero_copy (watch (wrote (OwnedArray.from_list many))))
  report "empty" (OwnedArray.freeze_zero_copy (watch (OwnedArray.from_list [])))
  let frozen = OwnedArray.freeze_unique (watch (OwnedArray.from_list many))
  let (first, frozen) = OwnedArray.frozen_get 0 frozen
  let again = OwnedArray.freeze_unique (wrote (OwnedArray.thaw_unique frozen))
  match OwnedArray.share again with
  | Ok xs ->
    report "thawed" (Ok xs)
    Platform.stdout_line (show (first, List.head xs))
  | Err again -> report "thawed" (Err (OwnedArray.thaw_unique again))
  match OwnedArray.split_at 2000 (watch (OwnedArray.from_list many)) with
  | Ok (left, right) ->
    ignore right
    report "part" (OwnedArray.freeze_zero_copy left)
  | Err (_, arr) -> report "part" (Err arr)
  // the ordinary conversion copies here, and the count sees it
  report "freeze" (Ok (OwnedArray.freeze (watch (OwnedArray.from_list many))))
"#;

const EXPECTED: &str = "\
whole: 5001 items, 0 copies
empty: 1 items, 0 copies
thawed: 5001 items, 0 copies
(Ok 0, Some 5)
part: owner of 2000 back, 0 copies
freeze: 5000 items, 1 copies
";

#[test]
#[ignore = "runs JS builds and Node via official component; run `just e2e-tests`"]
fn the_list_is_the_storage_of_the_array_on_javascript() {
    for runtime in ["rt", "effect"] {
        let config = format!("{APP}\n[target.js]\nruntime = \"{runtime}\"\n");
        let root = project(
            &format!("storage_reuse_{runtime}"),
            &[("flick.toml", &config), ("src/App/Main.fl", MAIN_FL)],
        );
        for profile in ["debug", "release"] {
            let build = flick_in(&root, &["build", "--target", "js", "--profile", profile]);
            let err = String::from_utf8_lossy(&build.stderr);
            assert!(build.status.success(), "{runtime} {profile}:\n{err}");
            let run = Command::new("node")
                .arg(root.join("dist/flick-main.js"))
                .current_dir(&root)
                .output()
                .expect("node executes");
            let err = String::from_utf8_lossy(&run.stderr);
            assert!(run.status.success(), "{runtime} {profile}:\n{err}");
            assert_eq!(
                String::from_utf8_lossy(&run.stdout),
                EXPECTED,
                "{runtime} {profile}"
            );
        }
    }
}

const PLAIN_FL: &str = r"module App.Main exposing (main)

import Host
import OwnedArray
import Platform

main : Unit ->{State, Host.Console} Unit
let main () =
  match OwnedArray.CALL with
  | Ok xs -> Platform.stdout_line (show xs)
  | Err _ -> ()
";

/// Neither copies in secret: the program does not build, and the message is at
/// the call. An array that is only frozen and thawed runs.
#[test]
#[ignore = "checks through official components; run `just e2e-tests`"]
fn other_targets_refuse_to_hand_the_storage_over() {
    for call in [
        "freeze_zero_copy (OwnedArray.from_list [1])",
        "share (OwnedArray.freeze_unique (OwnedArray.from_list [1]))",
    ] {
        let root = project(
            "storage_reuse_refused",
            &[
                ("flick.toml", APP),
                ("src/App/Main.fl", &PLAIN_FL.replace("CALL", call)),
            ],
        );
        for target in ["vm", "go", "native", "wasm"] {
            let out = flick_in(&root, &["build", "--target", target]);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(!out.status.success(), "{target} built {call}");
            assert!(err.contains("FLICK-P013"), "{target}:\n{err}");
            assert!(err.contains("`storage.reuse`"), "{target}:\n{err}");
            assert!(err.contains("1 error in"), "{target}:\n{err}");
            assert!(err.contains("Main.fl:9:9"), "{target}:\n{err}");
            assert!(!root.join("dist").exists(), "{target} wrote files");
        }
    }
}

/// Native code keeps the storage of a frozen array too. The case prints
/// whether the array has the backing it had before.
#[test]
#[ignore = "runs LLVM tools and a native binary; run `just e2e-tests`"]
fn native_code_thaws_an_array_in_place() {
    if !common::has_llvm_native_tools() {
        return;
    }
    let manifest = APP.replace(
        "[tools]\n",
        "[tools]\n\"flick/native\" = [\"opt\", \"llc\", \"clang\"]\n",
    );
    let root = project(
        "storage_reuse_native",
        &[
            ("flick.toml", manifest.as_str()),
            (
                "src/App/Main.fl",
                include_str!("../../tests/run/stdlib/frozen_array.fl"),
            ),
        ],
    );
    for profile in ["debug", "release"] {
        let build = flick_in(
            &root,
            &["build", "--target", "native", "--profile", profile],
        );
        let err = String::from_utf8_lossy(&build.stderr);
        assert!(build.status.success(), "{profile}:\n{err}");
        let run = Command::new(root.join("dist/flick-main"))
            .output()
            .expect("native binary executes");
        assert_eq!(
            String::from_utf8_lossy(&run.stdout),
            include_str!("../../tests/run/stdlib/frozen_array.stdout"),
            "{profile}"
        );
    }
}
