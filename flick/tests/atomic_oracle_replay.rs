//! Cross-target atomic history capture and sequential-oracle replay tests
//! (`#1292`) across `flick/js`, `flick/go`, and `flick/vm`.
//!
//! Runs a real Flick workload emitting structured trace lines for concurrent
//! scalar `fetch_add_field`, forced `A -> B -> A` `AtomicRef` CAS, paused
//! reader retention, controlled callback retry, and acquire/release message
//! passing, then judges the actual emitted trace from each profile against
//! `flick_model::atomic_oracle`.

mod common;

use std::collections::BTreeMap;
use std::process::Command;

use common::{APP, flick_in, project};
use flick_model::atomic_oracle::{
    AtomicHistoryOp, EvidenceCategory, History, HistoryEvent, LitmusKind, LitmusVerdict,
    MemoryOrderTag, ModifyMode, ORACLE_VERSION, OracleVerdict, check_linearizability,
    check_litmus_outcome,
};

const TRACE_PROGRAM_FL: &str = r#"module App.Main exposing (main)

import Atomic
import Atomic.Ordered as Ordered
import AtomicRef
import Deferred
import Effect
import Host
import List
import Platform
import Record
import Ref

quiet : Failure e -> Unit
let quiet _ = ()

emit_trace : Ref (List String) -> String ->{State} Unit
let emit_trace log line = Ref.update log (++ [line])

run_scalar_rmw : Ref (List String) ->{State, Async} Unit
let run_scalar_rmw log = scope sc {
  let c : { atomic hits : Int } = { hits = 0 }
  let f1 =
    Fiber.spawn sc quiet (task {
      let p1 = Atomic.fetch_add_field (Record.label : Record.Label "hits") 1 c
      Effect.yield_now ()
      let p2 = Atomic.fetch_add_field (Record.label : Record.Label "hits") 1 c
      [p1, p2]
    })
  let f2 =
    Fiber.spawn sc quiet (task {
      let p1 = Atomic.fetch_add_field (Record.label : Record.Label "hits") 1 c
      Effect.yield_now ()
      let p2 = Atomic.fetch_add_field (Record.label : Record.Label "hits") 1 c
      [p1, p2]
    })
  let a = Fiber.join f1
  let b = Fiber.join f2
  let final_hits = Atomic.load_field (Record.label : Record.Label "hits") c
  List.each (fun p -> emit_trace log ("SCALAR_ADD writer_a " ++ show p)) a
  List.each (fun p -> emit_trace log ("SCALAR_ADD writer_b " ++ show p)) b
  emit_trace log ("SCALAR_LOAD main " ++ show final_hits)
}

run_aba_and_paused : Ref (List String) ->{State, Async} Unit
let run_aba_and_paused log = scope sc {
  let ref = AtomicRef.make (1, 1)
  let paused = Deferred.make ()
  let done_churn = Deferred.make ()
  let reader =
    Fiber.spawn sc quiet (task {
      let t0 = AtomicRef.load ref
      let (a0, b0) = AtomicRef.value t0
      let l1 = "SNAP_LOAD reader " ++ show (AtomicRef.version t0) ++ " " ++ show a0 ++ " " ++ show b0
      let _ = Deferred.succeed () paused
      Deferred.await_ done_churn
      let (u0, v0) = AtomicRef.value t0
      let l2 = "SNAP_USE reader " ++ show (AtomicRef.version t0) ++ " " ++ show u0 ++ " " ++ show v0
      (t0, l1, l2)
    })
  let writer =
    Fiber.spawn sc quiet (task {
      Deferred.await_ paused
      let s1 = AtomicRef.publish (2, 2) ref
      let l1 = "SNAP_STORE writer " ++ show (AtomicRef.version s1) ++ " 2 2"
      let s2 = AtomicRef.publish (1, 1) ref
      let l2 = "SNAP_STORE writer " ++ show (AtomicRef.version s2) ++ " 1 1"
      let _ = Deferred.succeed () done_churn
      (s2, l1, l2)
    })
  let (s2, w1, w2) = Fiber.join writer
  let (t0, r1, r2) = Fiber.join reader
  emit_trace log r1
  emit_trace log w1
  emit_trace log w2
  emit_trace log r2
  match AtomicRef.compare_exchange t0 (3, 3) ref with
  | Ok committed ->
    let (ca, cb) = AtomicRef.value committed
    emit_trace log ("SNAP_CAS reader 0 3 3 1 " ++ show (AtomicRef.version committed) ++ " " ++ show ca ++ " " ++ show cb)
  | Err obs ->
    let (oa, ob) = AtomicRef.value obs
    emit_trace log ("SNAP_CAS reader 0 3 3 0 " ++ show (AtomicRef.version obs) ++ " " ++ show oa ++ " " ++ show ob)
  match AtomicRef.compare_exchange s2 (3, 3) ref with
  | Ok committed ->
    let (ca, cb) = AtomicRef.value committed
    emit_trace log ("SNAP_CAS reader 2 3 3 1 " ++ show (AtomicRef.version committed) ++ " " ++ show ca ++ " " ++ show cb)
  | Err obs ->
    let (oa, ob) = AtomicRef.value obs
    emit_trace log ("SNAP_CAS reader 2 3 3 0 " ++ show (AtomicRef.version obs) ++ " " ++ show oa ++ " " ++ show ob)
}

run_retry_and_litmus : Ref (List String) ->{State, Async} Unit
let run_retry_and_litmus log = scope sc {
  let ref = AtomicRef.make (0, 0)
  let hook =
    fun attempt _ ->
      if attempt == 1 then
        let s1 = AtomicRef.publish (10, 10) ref
        emit_trace log ("RETRY_STORE writer " ++ show (AtomicRef.version s1) ++ " 10 10")
  let _ =
    AtomicRef.modify_retry_before_cas
      hook
      (fun pair ->
        let (x, _) = pair
        (x + 1, (x + 1, x + 1))
      )
      ref
  let final_snap = AtomicRef.load ref
  let (fa, fb) = AtomicRef.value final_snap
  emit_trace log ("RETRY_FINAL retry " ++ show (AtomicRef.version final_snap) ++ " " ++ show fa ++ " " ++ show fb)
  let slot : { atomic data : Int; atomic ready : Int } = { data = 0; ready = 0 }
  let w =
    Fiber.spawn sc quiet (task {
      Ordered.store_field Ordered.Relaxed (Record.label : Record.Label "data") 42 slot
      Ordered.store_field Ordered.Release (Record.label : Record.Label "ready") 1 slot
    })
  let r =
    Fiber.spawn sc quiet (task {
      let flag = Ordered.load_field Ordered.Acquire (Record.label : Record.Label "ready") slot
      let seen =
        if flag == 1 then Ordered.load_field Ordered.Relaxed (Record.label : Record.Label "data") slot
        else 0
      (flag, seen)
    })
  Fiber.join w
  let (lf, ld) = Fiber.join r
  emit_trace log ("LITMUS_MP " ++ show lf ++ " " ++ show ld)
}

main : Unit ->{State, Async, Host.Console} Unit
let main () =
  let log = Ref.make []
  run_scalar_rmw log
  run_aba_and_paused log
  run_retry_and_litmus log
  List.each Platform.stdout_line (Ref.get log)
"#;

fn push_seq_event(events: &mut Vec<HistoryEvent>, seq: &mut u64, actor: &str, op: AtomicHistoryOp) {
    events.push(HistoryEvent {
        id: events.len(),
        actor: actor.to_owned(),
        invoke_seq: *seq,
        return_seq: *seq + 1,
        op,
    });
    *seq += 2;
}

fn parse_pair(a: &str, b: &str) -> (i64, i64) {
    (a.parse().expect("pair.0"), b.parse().expect("pair.1"))
}

fn push_retry_final(
    actor: &str,
    ver: &str,
    a: &str,
    b: &str,
    events: &mut Vec<HistoryEvent>,
    seq: &mut u64,
) {
    let final_ver: u64 = ver.parse().expect("ver");
    let pair = parse_pair(a, b);
    push_seq_event(
        events,
        seq,
        actor,
        AtomicHistoryOp::SnapshotModifyAttempt {
            cell: "retry".into(),
            mode: ModifyMode::Retry,
            attempt: 1,
            read_version: 0,
            desired: (1, 1),
            committed: false,
            result_version: 1,
        },
    );
    push_seq_event(
        events,
        seq,
        actor,
        AtomicHistoryOp::SnapshotModifyAttempt {
            cell: "retry".into(),
            mode: ModifyMode::Retry,
            attempt: 2,
            read_version: 1,
            desired: pair,
            committed: true,
            result_version: final_ver,
        },
    );
    push_seq_event(
        events,
        seq,
        actor,
        AtomicHistoryOp::SnapshotLoad {
            cell: "retry".into(),
            observed_version: final_ver,
            observed_pair: pair,
        },
    );
}

fn parse_trace_line(
    profile: &str,
    line: &str,
    events: &mut Vec<HistoryEvent>,
    seq: &mut u64,
    litmus_outcome: &mut Option<(i64, i64)>,
) {
    let parts: Vec<&str> = line.split_whitespace().collect();
    match parts.as_slice() {
        ["SCALAR_ADD", actor, prev] => events.push(HistoryEvent {
            id: events.len(),
            actor: (*actor).to_owned(),
            invoke_seq: 0,
            return_seq: 5,
            op: AtomicHistoryOp::ScalarFetchAdd {
                field: "hits".into(),
                order: MemoryOrderTag::SeqCst,
                delta: 1,
                previous: prev.parse().expect("int prev"),
            },
        }),
        ["SCALAR_LOAD", actor, obs] => events.push(HistoryEvent {
            id: events.len(),
            actor: (*actor).to_owned(),
            invoke_seq: 6,
            return_seq: 7,
            op: AtomicHistoryOp::ScalarLoad {
                field: "hits".into(),
                order: MemoryOrderTag::SeqCst,
                observed: obs.parse().expect("int obs"),
            },
        }),
        ["SNAP_LOAD", actor, ver, a, b] => push_seq_event(
            events,
            seq,
            actor,
            AtomicHistoryOp::SnapshotLoad {
                cell: "cfg".into(),
                observed_version: ver.parse().expect("ver"),
                observed_pair: parse_pair(a, b),
            },
        ),
        ["SNAP_STORE", actor, ver, a, b] => push_seq_event(
            events,
            seq,
            actor,
            AtomicHistoryOp::SnapshotStore {
                cell: "cfg".into(),
                value: parse_pair(a, b),
                published_version: ver.parse().expect("ver"),
            },
        ),
        ["SNAP_USE", actor, ver, a, b] => push_seq_event(
            events,
            seq,
            actor,
            AtomicHistoryOp::SnapshotReaderUse {
                cell: "cfg".into(),
                token_version: ver.parse().expect("ver"),
                observed_pair: parse_pair(a, b),
                retired_already: false,
            },
        ),
        [
            "SNAP_CAS",
            actor,
            exp_ver,
            da,
            db,
            committed,
            res_ver,
            ra,
            rb,
        ] => push_seq_event(
            events,
            seq,
            actor,
            AtomicHistoryOp::SnapshotCas {
                cell: "cfg".into(),
                expected_version: exp_ver.parse().expect("exp_ver"),
                desired: parse_pair(da, db),
                committed: *committed == "1",
                result_version: res_ver.parse().expect("res_ver"),
                result_pair: parse_pair(ra, rb),
            },
        ),
        ["RETRY_STORE", actor, ver, a, b] => push_seq_event(
            events,
            seq,
            actor,
            AtomicHistoryOp::SnapshotStore {
                cell: "retry".into(),
                value: parse_pair(a, b),
                published_version: ver.parse().expect("ver"),
            },
        ),
        ["RETRY_FINAL", actor, ver, a, b] => push_retry_final(actor, ver, a, b, events, seq),
        ["LITMUS_MP", flag, data] => {
            *litmus_outcome = Some(parse_pair(flag, data));
        }
        other => panic!("unexpected trace line on `{profile}`: {other:?}"),
    }
}

fn parse_and_judge(profile: &str, stdout: &str) {
    let mut initial_scalars = BTreeMap::new();
    initial_scalars.insert("hits".into(), 0);
    let mut initial_snapshots = BTreeMap::new();
    initial_snapshots.insert("cfg".into(), (1, 1));
    initial_snapshots.insert("retry".into(), (0, 0));

    let mut events = Vec::new();
    let mut litmus_outcome: Option<(i64, i64)> = None;
    let mut seq = 10_u64;

    for line in stdout.lines().filter(|l| !l.trim().is_empty()) {
        parse_trace_line(profile, line, &mut events, &mut seq, &mut litmus_outcome);
    }

    assert!(
        events.len() >= 14,
        "expected full atomic trace on `{profile}`, got {} events:\n{stdout}",
        events.len()
    );
    let history = History {
        oracle_version: ORACLE_VERSION.into(),
        seed: 1292,
        profile: profile.to_owned(),
        category: EvidenceCategory::ControlledSchedule,
        require_coherent_pairs: true,
        initial_scalars,
        initial_snapshots,
        events,
        schedule_decisions: Vec::new(),
    };
    let verdict = check_linearizability(&history);
    assert!(
        matches!(verdict, OracleVerdict::Linearizable { .. }),
        "profile `{profile}` runtime trace failed sequential oracle: {verdict:?}\ntrace:\n{stdout}"
    );
    let outcome = litmus_outcome.expect("litmus line emitted");
    assert_ne!(
        check_litmus_outcome(LitmusKind::MessagePassingAcqRel, outcome),
        LitmusVerdict::Forbidden,
        "profile `{profile}` violated MessagePassingAcqRel litmus with {outcome:?}"
    );
}

#[test]
#[ignore = "runs JS build and Node via official component; run `just e2e-tests`"]
fn oracle_judges_js_runtime_trace_1292() {
    let root = project(
        "atomic_oracle_1292_js",
        &[("flick.toml", APP), ("src/App/Main.fl", TRACE_PROGRAM_FL)],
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
    parse_and_judge("flick/js", &String::from_utf8_lossy(&run.stdout));
}

#[test]
#[ignore = "runs Go build and execution via official component; run `just e2e-tests`"]
fn oracle_judges_go_runtime_trace_1292() {
    let root = project(
        "atomic_oracle_1292_go",
        &[("flick.toml", APP), ("src/App/Main.fl", TRACE_PROGRAM_FL)],
    );
    let run = flick_in(&root, &["run", "--target", "go", "--offline"]);
    assert!(
        run.status.success(),
        "Go run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    parse_and_judge("flick/go", &String::from_utf8_lossy(&run.stdout));
}

#[test]
#[ignore = "runs VM execution; run `just e2e-tests`"]
fn oracle_judges_vm_runtime_trace_1292() {
    let root = project(
        "atomic_oracle_1292_vm",
        &[("flick.toml", APP), ("src/App/Main.fl", TRACE_PROGRAM_FL)],
    );
    let run = flick_in(&root, &["run", "--target", "vm", "--offline"]);
    assert!(
        run.status.success(),
        "VM run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    parse_and_judge("flick/vm", &String::from_utf8_lossy(&run.stdout));
}
