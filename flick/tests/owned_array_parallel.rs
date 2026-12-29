//! End-to-end tests for `OwnedArray.parallel_chunks` and `try_parallel_chunks`
//! (`#1306`) across `flick/js`, `flick/go` (real multi-goroutine parallel
//! workers, also verified with the Go race detector), and `flick/vm`:
//! - Differential equivalence across `Sequential`, `Workers 1`, `Workers 2`,
//!   `Workers 4`, and `Workers 8` on empty, singleton, odd, and uneven lengths
//!   with zero-copy backing reuse (`same_backing == true`) and deterministic
//!   chunk-index result order.
//! - Out-of-bounds write attempts inside a chunk fail locally without touching
//!   neighboring partitions.
//! - Exclusive `Owned` elements updated across disjoint parallel chunks.
//! - Forced-schedule interruption/failure while a sibling worker is paused on
//!   a `Deferred`: all children drain and join (`live_writers_after_drain == 0`,
//!   `entered == exited`) before the recovered `OwnedArray` is exposed.

mod common;

use std::process::Command;

use common::{APP, flick_in, project};

const MAIN_FL: &str = r#"module App.Main exposing (main)

import Atomic
import Deferred
import Host
import List
import Option
import OwnedArray
import Platform
import Record

type alias Counter = { id : Int; mut count : Int }

make_counter : Int ->{Alloc} Owned Counter
let make_counter id = { id = id; count = 0 }

bump_and_read : Owned Counter ->{State} Int
let bump_and_read c =
  c.count = c.count + 1
  c.id * 100 + c.count

update_chunk : List Int -> (Int, OwnedArray.Slice s Int) ->{State} (Int, Int, Int)
let update_chunk weights (chunk_idx, s) =
  let len = OwnedArray.slice_length s
  let off = OwnedArray.slice_offset s
  let loop i acc =
    if i >= len then
      acc
    else
      let w = Option.with_default 1 (List.at ((off + i) % List.length weights) weights)
      let _ = OwnedArray.slice_update s i (fun x -> x * w + chunk_idx)
      let cur =
        match OwnedArray.slice_get s i with
        | Ok v -> v
        | Err _ -> 0
      loop (i + 1) (acc + cur)
  let total = loop 0 0
  let oob_neg = OwnedArray.slice_set s (-1) 999
  let oob_end = OwnedArray.slice_set s len 999
  let oob_ok =
    match (oob_neg, oob_end) with
    | (Err (OwnedArray.IndexOutOfBounds _), Err (OwnedArray.IndexOutOfBounds _)) -> 1
    | _ -> 0
  (chunk_idx, total, oob_ok)

run_schedule : OwnedArray.Schedule -> Int -> Int ->{State, Async} (Bool, List (Int, Int, Int), List Int)
let run_schedule sched n chunk_size =
  let weights = [2, 3, 5]
  let arr = OwnedArray.initialize n (+ 1)
  let (bid0, arr) = OwnedArray.backing_id arr
  let cfg = { schedule = sched; chunk_size }
  let (summaries, arr) = OwnedArray.parallel_chunks cfg arr (update_chunk weights _)
  let (bid1, arr) = OwnedArray.backing_id arr
  (OwnedArray.same_backing bid0 bid1, summaries, OwnedArray.into_list arr)

check_diff_case : Int -> Int ->{State, Async} Bool
let check_diff_case n chunk_size =
  let expected = run_schedule OwnedArray.Sequential n chunk_size
  let (b_seq, s_seq, _) = expected
  let all_oob_ok = List.all (fun (_, _, oob) -> oob == 1) s_seq
  b_seq
    && all_oob_ok
    && run_schedule (OwnedArray.Workers 1) n chunk_size == expected
    && run_schedule (OwnedArray.Workers 2) n chunk_size == expected
    && run_schedule (OwnedArray.Workers 4) n chunk_size == expected
    && run_schedule (OwnedArray.Workers 8) n chunk_size == expected

check_differential_all : Unit ->{State, Async} Bool
let check_differential_all () =
  check_diff_case 0 3
    && check_diff_case 1 3
    && check_diff_case 7 3
    && check_diff_case 10 3
    && check_diff_case 13 4
    && check_diff_case 25 4

bump_owned_chunk : (Int, OwnedArray.Slice s (Owned Counter)) ->{State} Int
let bump_owned_chunk (idx, s) =
  let (res, s) = OwnedArray.slice_swap s 0 (make_counter (idx + 10))
  ignore s
  match res with
  | Ok old -> bump_and_read old
  | Err (_, back) ->
    ignore back
    0

sum_counters : List (Owned Counter) -> Int ->{State} Int
let sum_counters xs acc =
  match xs with
  | [] -> acc
  | [c, ...rest] -> sum_counters rest (acc + bump_and_read c)

check_owned_parallel : Unit ->{State, Async} Bool
let check_owned_parallel () =
  let arr = OwnedArray.initialize_owned 4 make_counter
  let (bid0, arr) = OwnedArray.backing_id arr
  let (old_vals, arr) = OwnedArray.parallel_chunks (OwnedArray.workers_config 4 1) arr bump_owned_chunk
  let (bid1, arr) = OwnedArray.backing_id arr
  let new_sum = sum_counters (OwnedArray.into_list arr) 0
  OwnedArray.same_backing bid0 bid1 && old_vals == [1, 101, 201, 301] && new_sum == 4604

verify_cancel_outcome :
  OwnedArray.BackingId ->
  { atomic entered : Int; atomic exited : Int; atomic live : Int } ->
  Result (OwnedArray.ChunkFailure, OwnedArray.OwnedArray Int) (List Int, OwnedArray.OwnedArray Int) ->{State}
  Bool
let verify_cancel_outcome bid0 tracker outcome =
  match outcome with
  | Ok (_, back) ->
    ignore back
    false
  | Err (OwnedArray.ChunkFailed { failed_chunk; partial_writes; live_writers_after_drain }, back) ->
    let (bid1, back) = OwnedArray.backing_id back
    let live_now = Atomic.load_field (Record.label : Record.Label "live") tracker
    let entered = Atomic.load_field (Record.label : Record.Label "entered") tracker
    let exited = Atomic.load_field (Record.label : Record.Label "exited") tracker
    let vals = OwnedArray.into_list back
    failed_chunk == 0
      && partial_writes
      && live_writers_after_drain == 0
      && live_now == 0
      && entered == 2
      && exited == 2
      && OwnedArray.same_backing bid0 bid1
      && vals == [99, 20, 30, 40]
  | Err (_, back) ->
    ignore back
    false

check_forced_cancel_drain : Unit ->{State, Async} Bool
let check_forced_cancel_drain () =
  let arr = OwnedArray.from_list [10, 20, 30, 40]
  let (bid0, arr) = OwnedArray.backing_id arr
  let paused = Deferred.make ()
  let hold = Deferred.make ()
  let tracker : { atomic entered : Int; atomic exited : Int; atomic live : Int } =
    { entered = 0; exited = 0; live = 0 }
  let outcome =
    OwnedArray.try_parallel_chunks
      (OwnedArray.workers_config 2 2)
      arr
      (fun (idx, s) ->
        scope w_sc {
          let _ = Atomic.fetch_add_field (Record.label : Record.Label "entered") 1 tracker
          let _ = Atomic.fetch_add_field (Record.label : Record.Label "live") 1 tracker
          defer {
            let _ = Atomic.fetch_sub_field (Record.label : Record.Label "live") 1 tracker
            let _ = Atomic.fetch_add_field (Record.label : Record.Label "exited") 1 tracker
            ()
          }
          if idx == 1 then
            let _ = Deferred.succeed () paused
            Deferred.await_ hold
            Ok 1
          else
            Deferred.await_ paused
            let _ = OwnedArray.slice_set s 0 99
            Err "abort-chunk-0"
        }
      )
  verify_cancel_outcome bid0 tracker outcome

check_forced_interrupt_drain : Unit ->{State, Async} Bool
let check_forced_interrupt_drain () =
  let arr = OwnedArray.from_list [1, 2, 3, 4]
  let paused1 = Deferred.make ()
  let paused0 = Deferred.make ()
  let hold = Deferred.make ()
  let tracker : { atomic entered : Int; atomic exited : Int; atomic live : Int } =
    { entered = 0; exited = 0; live = 0 }
  scope outer_sc {
    let child =
      Fiber.spawn_once
        outer_sc
        (fun _ -> ())
        (task {
          let res =
            OwnedArray.try_parallel_chunks
              (OwnedArray.workers_config 2 2)
              arr
              (fun (idx, s) ->
                scope w_sc {
                  let _ = Atomic.fetch_add_field (Record.label : Record.Label "entered") 1 tracker
                  let _ = Atomic.fetch_add_field (Record.label : Record.Label "live") 1 tracker
                  defer {
                    let _ = Atomic.fetch_sub_field (Record.label : Record.Label "live") 1 tracker
                    let _ = Atomic.fetch_add_field (Record.label : Record.Label "exited") 1 tracker
                    ()
                  }
                  if idx == 1 then
                    let _ = Deferred.succeed () paused1
                    Deferred.await_ hold
                    Ok 1
                  else
                    Deferred.await_ paused1
                    let _ = OwnedArray.slice_set s 0 77
                    let _ = Deferred.succeed () paused0
                    Deferred.await_ hold
                    Ok 0
                }
              )
          match res with
          | Ok (_, back) -> ignore back
          | Err (_, back) -> ignore back
        })
    Deferred.await_ paused0
    Fiber.interrupt child
    let live_now = Atomic.load_field (Record.label : Record.Label "live") tracker
    let entered = Atomic.load_field (Record.label : Record.Label "entered") tracker
    let exited = Atomic.load_field (Record.label : Record.Label "exited") tracker
    live_now == 0 && entered == 2 && exited == 2
  }

main : Unit ->{State, Async, Host.Console} Unit
let main () =
  let diff = check_differential_all ()
  let owned = check_owned_parallel ()
  let cancel = check_forced_cancel_drain ()
  let intr = check_forced_interrupt_drain ()
  Platform.stdout_line
    ("diff=" ++ show diff ++ " owned=" ++ show owned ++ " cancel=" ++ show cancel ++ " intr=" ++ show intr)
"#;

const EXPECTED_STDOUT: &str = "diff=true owned=true cancel=true intr=true\n";

#[test]
fn owned_array_parallel_checks_cleanly_1306() {
    let root = project(
        "owned_array_parallel_1306_check",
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
fn owned_array_parallel_runs_on_js_1306() {
    let root = project(
        "owned_array_parallel_1306_js",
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
    assert_eq!(String::from_utf8_lossy(&run.stdout), EXPECTED_STDOUT);
}

#[test]
#[ignore = "runs Go build and real parallel goroutine execution (with -race) via official component; run `just e2e-tests`"]
fn owned_array_parallel_runs_on_go_with_race_1306() {
    let root = project(
        "owned_array_parallel_1306_go",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    common::assert_go_race_stdout(&root, EXPECTED_STDOUT);
}

#[test]
#[ignore = "runs VM execution; run `just e2e-tests`"]
fn owned_array_parallel_runs_on_vm_1306() {
    let root = project(
        "owned_array_parallel_1306_vm",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    let run = flick_in(&root, &["run", "--target", "vm", "--offline"]);
    assert!(
        run.status.success(),
        "VM run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), EXPECTED_STDOUT);
}

#[test]
#[ignore = "runs Native LLVM execution at W=1 and W=4; run `just e2e-tests`"]
fn owned_array_parallel_runs_on_native_2569() {
    let manifest = APP.replace(
        "[tools]\n",
        "[tools]\n\"flick/native\" = [\"opt\", \"llc\", \"clang\"]\n",
    );
    let root = project(
        "owned_array_parallel_2569_native",
        &[
            ("flick.toml", manifest.as_str()),
            ("src/App/Main.fl", MAIN_FL),
        ],
    );
    if !common::has_llvm_native_tools() {
        let ir = flick_in(
            &root,
            &[
                "build",
                "--target",
                "native",
                "--ir-only",
                "--out-dir",
                "dist",
            ],
        );
        assert!(
            ir.status.success(),
            "native --ir-only build failed:\n{}",
            String::from_utf8_lossy(&ir.stderr)
        );
        return;
    }
    let build = flick_in(&root, &["build", "--target", "native", "--out-dir", "dist"]);
    assert!(
        build.status.success(),
        "native build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    for workers in ["1", "4"] {
        let run = Command::new(root.join("dist/flick-main"))
            .env("FLICK_MAX_WORKERS", workers)
            .current_dir(&root)
            .output()
            .expect("native binary executes");
        assert!(
            run.status.success(),
            "native W={workers} failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout), EXPECTED_STDOUT);
    }
}
