//! Regression tests for live host monotonic timer scheduling on VM Reference and the Engine (#1219).

#![cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
//!
//! Covers:
//! 1. Idle scheduler sleeping on the live monotonic clock (`HostMode::LiveOs`),
//! 2. Concurrent runnable work executing alongside a live sleeper without
//!    advancing the sleeper's deadline via virtual quantum ticks,
//! 3. Prompt cancellation of a long sleeper via `Fiber.interrupt`, `timeout_option`,
//!    and Reference `VmSession` external interruption,
//! 4. Deterministic (`HostMode::Deterministic`) and `Test.clock_test` virtual
//!    time still fast-forwarding cleanly without real sleeping.

use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine;
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome};
use flick_vm::session::{EvalOutcome, VmSession};

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/Main.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

fn lower_module(src: &str, entry: &Name) -> (Program, Name) {
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(
        &MemHost(src),
        &mut sources,
        None,
        &[PathBuf::from("/Main.fl")],
    );
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let modules: Vec<_> = comp
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .chain(build::builtin_modules().iter().cloned())
        .collect();
    let decls: Vec<_> = comp
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .chain(build::builtin_declarations().iter().map(AsRef::as_ref))
        .collect();
    let root = Name::new("Host", "live");
    let program = perceus::lower_roots_with_declarations(modules.iter(), decls, &[entry, &root])
        .expect("perceus lower program");
    (program, root)
}

fn run_main_both_tiers(
    program: &Program,
    entry: &Name,
    root: &Name,
    host_mode: HostMode,
) -> [(String, Duration); 2] {
    let mut h0 = Heap::new();
    let t0 = Instant::now();
    let r0 = reference::execute_rooted_main_program_outcome_with_host(
        &mut h0,
        program,
        entry,
        root,
        u64::MAX,
        host_mode,
    );
    let d0 = t0.elapsed();
    assert!(
        matches!(r0.outcome, ProgramOutcome::Returned(_)),
        "reference failed: {:?}",
        r0.outcome
    );
    r0.outcome.release(&mut h0).expect("release reference");
    let stats0 = h0.finish().expect("zero leaks reference");
    assert_eq!(stats0.live_objects, 0);

    let mut h1 = Heap::new();
    let t1 = Instant::now();
    let r1 = engine::execute_rooted_main_program_outcome_with_args(
        &mut h1,
        program,
        entry,
        root,
        u64::MAX,
        host_mode,
        Vec::new(),
    )
    .expect("engine prepare");
    let d1 = t1.elapsed();
    assert!(
        matches!(r1.outcome, ProgramOutcome::Returned(_)),
        "engine failed: {:?}",
        r1.outcome
    );
    r1.outcome.release(&mut h1).expect("release engine");
    let stats1 = h1.finish().expect("zero leaks engine");
    assert_eq!(stats1.live_objects, 0);
    assert_eq!(stats1.allocations, stats1.frees);

    [(r0.stdout, d0), (r1.stdout, d1)]
}

fn parse_single_u128(stdout: &str, label: &str) -> u128 {
    let trimmed = stdout.trim();
    let digits = trimmed.strip_suffix('n').unwrap_or(trimmed);
    digits
        .parse::<u128>()
        .unwrap_or_else(|e| panic!("{label}: expected integer ns, got {stdout:?}: {e}"))
}

#[test]
fn live_idle_sleep_waits_for_real_monotonic_time_on_both_tiers() {
    let source = r"
module Timer exposing (main)

import Host
import Clock
import Effect
import Duration
import Platform
import Result

main : Unit ->{Async, Host.Console, Host.Clock} Unit
let main () =
  let before = Clock.monotonic_time_nanos ()
  Effect.sleep (Result.with_default Duration.zero (Duration.millis 120))
  let after = Clock.monotonic_time_nanos ()
  Platform.stdout_line (show (after - before))
";
    let entry = Name::new("Timer", "main");
    let (program, root) = lower_module(source, &entry);

    let results = run_main_both_tiers(&program, &entry, &root, HostMode::LiveOs);
    for (tier, (stdout, wall)) in results.iter().enumerate() {
        let reported_ns = parse_single_u128(stdout, &format!("tier{tier}"));
        assert!(
            reported_ns >= 100_000_000,
            "tier{tier} fast-forwarded live sleep: Clock.monotonic_time_nanos delta was {reported_ns} ns (wall={wall:?})"
        );
        assert!(
            *wall >= Duration::from_millis(100),
            "tier{tier} returned in {wall:?}, expected >= 100ms for a 120ms live sleep"
        );
    }
}

#[test]
fn live_concurrent_work_runs_while_sleeper_waits_without_quantum_fast_forward() {
    // Worker runs an immediate step (must execute while the sleeper is parked)
    // and then spins across hundreds of cooperative quantums while a sibling
    // fiber sleeps for 120ms. Regardless of CPU speed, the worker must run
    // before the sleeper wakes, and the sleeper must observe >= 100ms of real
    // monotonic time (not fast-forwarded by QUANTUM_VIRTUAL_NS).
    let source = r#"
module ConcurrentSleep exposing (main)

import Host
import Clock
import Deferred
import Effect
import Duration
import Platform
import Result

spin : Int -> Int -> Int
let rec spin n acc =
  if n <= 0 then acc else spin (n - 1) (acc + 1)

main : Unit ->{State, Async, Host.Console, Host.Clock} Unit
let main () =
  let t0 = Clock.monotonic_time_nanos ()
  scope s {
    let started : Deferred.Deferred none Unit = Deferred.make ()
    let sleeper = Fiber.spawn s (fun _ -> ()) (task {
      let _ = Deferred.succeed () started
      Effect.sleep (Result.with_default Duration.zero (Duration.millis 120))
      let woke = Clock.monotonic_time_nanos ()
      Platform.stdout_line "sleeper_done"
      woke - t0
    })
    Deferred.await_ started
    let first = spin 200 0
    Platform.stdout_line ("worker_started:" ++ show first)
    let total = spin 40000 0
    Platform.stdout_line ("worker_done:" ++ show total)
    let elapsed_ns = Fiber.join sleeper
    Platform.stdout_line ("sleeper_ns:" ++ show elapsed_ns)
  }
"#;
    let entry = Name::new("ConcurrentSleep", "main");
    let (program, root) = lower_module(source, &entry);

    let results = run_main_both_tiers(&program, &entry, &root, HostMode::LiveOs);
    for (tier, (stdout, wall)) in results.iter().enumerate() {
        let lines: Vec<&str> = stdout.lines().collect();
        assert_eq!(
            lines.len(),
            4,
            "tier{tier} unexpected stdout lines: {lines:?}"
        );
        assert_eq!(
            lines[0], "worker_started:200",
            "tier{tier} concurrent worker should execute while 120ms sleeper is parked; got {lines:?}"
        );
        assert!(
            lines.contains(&"worker_done:40000"),
            "tier{tier} worker did not complete: {lines:?}"
        );
        assert!(
            lines.contains(&"sleeper_done"),
            "tier{tier} sleeper did not complete: {lines:?}"
        );
        let ns_line = lines[3]
            .strip_prefix("sleeper_ns:")
            .unwrap_or_else(|| panic!("tier{tier} missing sleeper_ns line: {lines:?}"));
        let elapsed_ns = parse_single_u128(ns_line, &format!("tier{tier} elapsed"));
        assert!(
            elapsed_ns >= 100_000_000,
            "tier{tier} sleeper woke early at {elapsed_ns} ns (wall={wall:?}); quantum ticks must not fast-forward live timers"
        );
        assert!(
            *wall >= Duration::from_millis(100),
            "tier{tier} wall time {wall:?} was < 100ms"
        );
    }
}

#[test]
fn live_interrupted_sleeper_wakes_promptly_on_both_tiers() {
    let source = r#"
module InterruptSleep exposing (main)

import Host
import Clock
import Deferred
import Effect
import Platform
import Duration
import Result
import Std.Base exposing (timeout_option)

main : Unit ->{State, Async, Host.Console, Host.Clock} Unit
let main () =
  let t0 = Clock.monotonic_time_nanos ()
  scope s {
    let started : Deferred.Deferred none Unit = Deferred.make ()
    let sleeper = Fiber.spawn s (fun _ -> ()) (task {
      Effect.ensuring
        (task { Platform.stdout_line "sleeper_cleaned" })
        (task {
          let _ = Deferred.succeed () started
          Effect.sleep (Result.with_default Duration.zero (Duration.seconds 5))
          Platform.stdout_line "sleeper_finished"
        })
    })
    Deferred.await_ started
    Effect.sleep (Result.with_default Duration.zero (Duration.millis 40))
    Fiber.interrupt sleeper
  }
  let cut =
    timeout_option
      60
      (task {
        Effect.sleep (Result.with_default Duration.zero (Duration.seconds 5))
        "late"
      })
  Platform.stdout_line (show cut)
  let elapsed_ns = Clock.monotonic_time_nanos () - t0
  Platform.stdout_line (show elapsed_ns)
"#;
    let entry = Name::new("InterruptSleep", "main");
    let (program, root) = lower_module(source, &entry);

    let results = run_main_both_tiers(&program, &entry, &root, HostMode::LiveOs);
    for (tier, (stdout, wall)) in results.iter().enumerate() {
        let lines: Vec<&str> = stdout.lines().collect();
        assert_eq!(
            lines.len(),
            3,
            "tier{tier} unexpected stdout lines: {lines:?}"
        );
        assert_eq!(lines[0], "sleeper_cleaned");
        assert_eq!(lines[1], "None");
        let elapsed_ns = parse_single_u128(lines[2], &format!("tier{tier} elapsed"));
        // 40ms sleep before interrupt + 60ms timeout_option => ~100ms real time,
        // never 5s!
        assert!(
            elapsed_ns >= 80_000_000,
            "tier{tier} short sleeps/timeouts fast-forwarded: {elapsed_ns} ns (wall={wall:?})"
        );
        assert!(
            *wall < Duration::from_secs(2),
            "tier{tier} interrupted 5s sleeper blocked for {wall:?}"
        );
    }
}

#[test]
fn reference_live_session_external_interrupt_wakes_long_sleep_promptly() {
    let source = r#"
module SessionSleep exposing (it)

import Host
import Effect
import Platform
import Duration
import Result

it : Eff {Async, Host.Console} none Unit
let it = task {
  Effect.ensuring
    (task { Platform.stdout_line "cleaned" })
    (task {
      Effect.sleep (Result.with_default Duration.zero (Duration.seconds 10))
      Platform.stdout_line "slept"
    })
}
"#;
    let entry = Name::new("SessionSleep", "it");
    let (program, root) = lower_module(source, &entry);

    let mut session = VmSession::with_host_mode(HostMode::LiveOs);
    let flag = Arc::new(AtomicBool::new(false));
    let trigger = Arc::clone(&flag);
    let waiter = thread::spawn(move || {
        // Long enough for a busy machine to reach the sleep: an earlier
        // interrupt finds no finalizer to run.
        thread::sleep(Duration::from_millis(500));
        trigger.store(true, Ordering::Release);
    });

    let started = Instant::now();
    let outcome = session.eval_phrase(&program, &entry, Some(&root), true, Some(flag));
    let elapsed = started.elapsed();
    waiter.join().expect("trigger thread");

    assert_eq!(
        outcome,
        EvalOutcome::Interrupted {
            stdout: "cleaned\n".to_owned(),
        }
    );
    assert!(
        elapsed < Duration::from_secs(2),
        "external interrupt on live 10s sleep took {elapsed:?}"
    );
    assert_eq!(session.shutdown(), Ok(()));
}

#[test]
fn deterministic_host_mode_still_fast_forwards_without_real_sleeping() {
    let source = r"
module DetTimer exposing (main)

import Host
import Clock
import Effect
import Duration
import Platform
import Result

main : Unit ->{Async, Host.Console, Host.Clock} Unit
let main () =
  let before = Clock.monotonic_time_nanos ()
  Effect.sleep (Result.with_default Duration.zero (Duration.seconds 5))
  let after = Clock.monotonic_time_nanos ()
  Platform.stdout_line (show (after - before))
";
    let entry = Name::new("DetTimer", "main");
    let (program, root) = lower_module(source, &entry);

    let results = run_main_both_tiers(&program, &entry, &root, HostMode::Deterministic);
    for (tier, (stdout, wall)) in results.iter().enumerate() {
        let reported_ns = parse_single_u128(stdout, &format!("tier{tier}"));
        assert_eq!(
            reported_ns, 5_000_000_000,
            "tier{tier} deterministic virtual clock should advance by exactly 5s"
        );
        assert!(
            *wall < Duration::from_secs(1),
            "tier{tier} deterministic 5s sleep slept in real time ({wall:?})"
        );
    }
}

#[test]
fn test_clock_fast_forwards_under_both_deterministic_and_live_host_modes() {
    let source = r#"
module ClockSuite exposing (tests)

import Clock
import Duration
import Test
import Effect
import Result

five_sec : Duration.Duration
let five_sec = Result.with_default Duration.zero (Duration.seconds 5)

tests : List Test.Test
let tests = [
  Test.clock_test "virtual sleep advances only via Test.adjust" (task {
    scope s {
      let sleeper = Fiber.spawn s (fun _ -> ()) (task {
        Effect.sleep five_sec
        Clock.current_time_millis ()
      })
      Test.adjust five_sec
      Test.check (Test.equal 5000 (Fiber.join sleeper))
    }
  }),
]
"#;
    let entry = Name::new("ClockSuite", "tests");
    let (program, root) = lower_module(source, &entry);

    for host_mode in [HostMode::Deterministic, HostMode::LiveOs] {
        let mut h0 = Heap::new();
        let t0 = Instant::now();
        let r0 = reference::execute_tests_program_with_host(
            &mut h0,
            &program,
            &entry,
            Some(&root),
            42,
            2_000_000,
            &[],
            host_mode,
        )
        .expect("reference test runner");
        let d0 = t0.elapsed();
        assert_eq!(r0.len(), 1);
        assert!(
            r0[0].passed,
            "reference clock_test failed ({host_mode:?}): {r0:?}"
        );
        assert!(
            d0 < Duration::from_secs(1),
            "reference Test.clock_test slept in real time ({host_mode:?}, {d0:?})"
        );
        assert_eq!(h0.finish().expect("zero leaks reference").live_objects, 0);

        let mut h1 = Heap::new();
        let t1 = Instant::now();
        let r1 = engine::execute_tests_program_with_host(
            &mut h1,
            &program,
            &entry,
            Some(&root),
            42,
            2_000_000,
            &[],
            host_mode,
        )
        .expect("engine prepare")
        .expect("engine test runner");
        let d1 = t1.elapsed();
        assert_eq!(r1.len(), 1);
        assert!(
            r1[0].passed,
            "engine clock_test failed ({host_mode:?}): {r1:?}"
        );
        assert!(
            d1 < Duration::from_secs(1),
            "engine Test.clock_test slept in real time ({host_mode:?}, {d1:?})"
        );
        assert_eq!(h1.finish().expect("zero leaks engine").live_objects, 0);
    }
}
