//! Engine bytecode test-runner integration tests: all supported `Test.Test.$*`
//! combinators, virtual `TestClock`, seeded 100-draw properties, fuel limits,
//! and zero heap-slot / host-handle leaks.

use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine;
use flick_vm::reference::{
    self, DiscoveredTest, Error, Heap, HostMode, OnlyMode, TestRunOptions, TestRunOutcome,
};

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/Suite.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

fn lower_suite(src: &str, entry: &Name) -> (Program, Option<Name>) {
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(
        &MemHost(src),
        &mut sources,
        None,
        &[PathBuf::from("/Suite.fl")],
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
        .expect("perceus lower suite");
    (program, Some(root))
}

#[test]
fn engine_test_runner_supports_all_combinators_clock_and_properties_matching_reference() {
    let source = r#"
module App.RunnerTest exposing (tests)

import Clock
import Duration
import Gen
import Test
import Result

ms : Float -> Duration.Duration
let ms n = Result.with_default Duration.zero (Duration.millis n)

tests : List Test.Test
let tests = [
  Test.group "combinators" [
    Test.test "pure pass" (fun () -> Test.equal 4 (2 + 2)),
    Test.test "pure fail" (fun () -> Test.equal 4 5),
    Test.skip (Test.test "skipped fail" (fun () -> Test.equal 1 2)),
    Test.serial (Test.test "serial pass" (fun () -> Test.equal "a" "a")),
    Test.timeout 5000 (Test.test "timeout pass" (fun () -> Test.equal 9 (3 * 3))),
    Test.effect_test "effect pass" (task {
      let n = await (task { 42 })
      Test.expect n |> Test.to.equal 42
    }),
    Test.clock_test "clock adjust and set_time" (task {
      let t0 = Clock.current_time_millis ()
      Test.adjust (ms 250)
      let t1 = Clock.current_time_millis ()
      Test.set_time 1000
      let t2 = Clock.current_time_millis ()
      Test.expect (t0, t1, t2) |> Test.to.equal (0, 250, 1000)
    }),
    Test.property "seeded 100-draw property" (Gen.int (-100) 100) (fun n ->
      Test.is_true "bounded" (n >= -100 && n <= 100)
    ),
    Test.property "failing seeded property" (Gen.int 0 1000) (fun n ->
      Test.is_true "must be tiny" (n < 10)
    ),
  ],
]
"#;
    let entry = Name::new("App.RunnerTest", "tests");
    let (program, root) = lower_suite(source, &entry);

    let mut heap0 = Heap::new();
    let r0 = reference::execute_tests_program(
        &mut heap0,
        &program,
        &entry,
        root.as_ref(),
        42,
        2_000_000,
        &[],
    )
    .expect("reference runner");
    let stats0 = heap0.finish().expect("reference leaked");
    assert_eq!(stats0.live_objects, 0);

    let mut heap1 = Heap::new();
    let r1 = engine::execute_tests_program(
        &mut heap1,
        &program,
        &entry,
        root.as_ref(),
        42,
        2_000_000,
        &[],
    )
    .expect("engine prepare")
    .expect("engine runner");
    let stats1 = heap1.finish().expect("engine zero leaks");
    assert_eq!(stats1.live_objects, 0);
    assert_eq!(stats1.allocations, stats1.frees);

    assert_eq!(
        r0, r1,
        "reference and engine test results must match exactly"
    );
    assert_eq!(r1.len(), 9);
    assert!(r1[0].passed);
    assert!(!r1[1].passed);
    assert!(r1[2].skipped);
    assert!(r1[3].passed);
    assert!(r1[4].passed);
    assert!(r1[5].passed);
    assert!(r1[6].passed);
    assert!(r1[7].passed);
    assert!(!r1[8].passed);
    assert!(
        r1[8]
            .message
            .as_deref()
            .is_some_and(|m| m.contains("(case "))
    );
}

#[test]
fn reference_and_engine_discovery_carries_metadata_without_executing_bodies() {
    let source = r#"
module App.DiscoverTest exposing (tests)

import Test

tests : List Test.Test
let tests = [
  Test.timeout 250 (Test.group "outer" [
    Test.only (Test.test "focused" (fun () -> todo)),
    Test.skip (Test.serial (Test.test "skipped_serial" (fun () -> todo))),
    Test.timeout 50 (Test.test "inner_timeout" (fun () -> todo)),
  ]),
  Test.test "default_timeout" (fun () -> todo),
]
"#;
    let entry = Name::new("App.DiscoverTest", "tests");
    let (program, root) = lower_suite(source, &entry);

    let options = TestRunOptions {
        default_timeout_ms: Some(1000.0),
        ..Default::default()
    };
    let mut heap0 = Heap::new();
    let d0 = reference::discover_tests_program_with_host(
        &mut heap0,
        &program,
        &entry,
        root.as_ref(),
        2_000_000,
        options,
        HostMode::Deterministic,
    )
    .expect("reference discover");
    assert_eq!(heap0.finish().expect("reference leaked").live_objects, 0);

    let mut heap1 = Heap::new();
    let d1 = engine::discover_tests_program_with_host(
        &mut heap1,
        &program,
        &entry,
        root.as_ref(),
        2_000_000,
        options,
        HostMode::Deterministic,
    )
    .expect("engine prepare")
    .expect("engine discover");
    assert_eq!(heap1.finish().expect("engine zero leaks").live_objects, 0);

    assert_eq!(d0, d1, "reference and engine discovery must match exactly");
    assert_eq!(
        d1,
        vec![
            DiscoveredTest {
                name: "App.DiscoverTest > outer > focused".into(),
                place: Some("App.DiscoverTest:9".into()),
                skip: false,
                only: true,
                serial: false,
                timeout_ms: Some(250.0),
            },
            DiscoveredTest {
                name: "App.DiscoverTest > outer > skipped_serial".into(),
                place: Some("App.DiscoverTest:10".into()),
                skip: true,
                only: false,
                serial: true,
                timeout_ms: Some(250.0),
            },
            DiscoveredTest {
                name: "App.DiscoverTest > outer > inner_timeout".into(),
                place: Some("App.DiscoverTest:11".into()),
                skip: false,
                only: false,
                serial: false,
                timeout_ms: Some(50.0),
            },
            DiscoveredTest {
                name: "App.DiscoverTest > default_timeout".into(),
                place: Some("App.DiscoverTest:13".into()),
                skip: false,
                only: false,
                serial: false,
                timeout_ms: Some(1000.0),
            },
        ]
    );
}

#[test]
fn reference_and_engine_enforce_only_and_forbid_only_before_running_bodies() {
    let source = r#"
module App.PolicyTest exposing (tests)

import Test

tests : List Test.Test
let tests = [
  Test.only (Test.test "selected" (fun () -> Test.equal 1 1)),
  Test.test "ordinary_boom" (fun () -> todo),
  Test.skip (Test.test "skipped_boom" (fun () -> todo)),
]
"#;
    let entry = Name::new("App.PolicyTest", "tests");
    let (program, root) = lower_suite(source, &entry);

    // 1. Default Auto mode: `only` runs `selected` and skips `ordinary_boom` & `skipped_boom`
    // without executing either `todo` body.
    let mut heap0 = Heap::new();
    let r0 = reference::execute_tests_program(
        &mut heap0,
        &program,
        &entry,
        root.as_ref(),
        1,
        2_000_000,
        &[],
    )
    .expect("reference only run");
    assert_eq!(heap0.finish().expect("reference leaked").live_objects, 0);

    let mut heap1 = Heap::new();
    let r1 = engine::execute_tests_program(
        &mut heap1,
        &program,
        &entry,
        root.as_ref(),
        1,
        2_000_000,
        &[],
    )
    .expect("engine prepare")
    .expect("engine only run");
    assert_eq!(heap1.finish().expect("engine zero leaks").live_objects, 0);

    assert_eq!(r0, r1);
    assert_eq!(r1.len(), 3);
    assert!(r1[0].passed && !r1[0].skipped);
    assert!(r1[1].skipped);
    assert!(r1[2].skipped);

    // 2. OnlyMode::Forbid rejects before executing any body, even with a filter excluding `only`.
    let forbid_opts = TestRunOptions {
        filter: Some("ordinary_boom"),
        only_mode: OnlyMode::Forbid,
        ..Default::default()
    };
    let mut heap0 = Heap::new();
    let f0 = reference::execute_tests_program_with_options(
        &mut heap0,
        &program,
        &entry,
        root.as_ref(),
        1,
        2_000_000,
        forbid_opts,
        HostMode::Deterministic,
    )
    .expect("reference forbid-only");
    assert_eq!(heap0.finish().expect("reference leaked").live_objects, 0);

    let mut heap1 = Heap::new();
    let f1 = engine::execute_tests_program_with_options(
        &mut heap1,
        &program,
        &entry,
        root.as_ref(),
        1,
        2_000_000,
        forbid_opts,
        HostMode::Deterministic,
    )
    .expect("engine prepare")
    .expect("engine forbid-only");
    assert_eq!(heap1.finish().expect("engine zero leaks").live_objects, 0);

    assert_eq!(f0, f1);
    assert_eq!(
        f1,
        TestRunOutcome::ForbiddenOnly(vec!["App.PolicyTest > selected".into()])
    );
}

#[test]
fn reference_and_engine_handle_skipped_only_and_force_only() {
    // Skipped `Test.only` still triggers OnlyMode::Forbid, but does not suppress ordinary tests.
    let skipped_only_src = r#"
module App.SkippedOnlyTest exposing (tests)

import Test

tests : List Test.Test
let tests = [
  Test.skip (Test.only (Test.test "skipped_only" (fun () -> todo))),
  Test.test "ordinary" (fun () -> Test.equal 2 (1 + 1)),
]
"#;
    let entry2 = Name::new("App.SkippedOnlyTest", "tests");
    let (program2, root2) = lower_suite(skipped_only_src, &entry2);

    let mut heap0 = Heap::new();
    let so0 = reference::execute_tests_program(
        &mut heap0,
        &program2,
        &entry2,
        root2.as_ref(),
        1,
        2_000_000,
        &[],
    )
    .expect("reference skipped-only");
    assert_eq!(heap0.finish().expect("reference leaked").live_objects, 0);

    let mut heap1 = Heap::new();
    let so1 = engine::execute_tests_program(
        &mut heap1,
        &program2,
        &entry2,
        root2.as_ref(),
        1,
        2_000_000,
        &[],
    )
    .expect("engine prepare")
    .expect("engine skipped-only");
    assert_eq!(heap1.finish().expect("engine zero leaks").live_objects, 0);

    assert_eq!(so0, so1);
    assert_eq!(so1.len(), 2);
    assert!(so1[0].skipped);
    assert!(so1[1].passed && !so1[1].skipped);

    let mut heap1 = Heap::new();
    let sf1 = engine::execute_tests_program_with_options(
        &mut heap1,
        &program2,
        &entry2,
        root2.as_ref(),
        1,
        2_000_000,
        TestRunOptions {
            only_mode: OnlyMode::Forbid,
            ..Default::default()
        },
        HostMode::Deterministic,
    )
    .expect("engine prepare")
    .expect("engine skipped-only forbid");
    assert_eq!(heap1.finish().expect("engine zero leaks").live_objects, 0);
    assert_eq!(
        sf1,
        TestRunOutcome::ForbiddenOnly(vec!["App.SkippedOnlyTest > skipped_only".into()])
    );

    // OnlyMode::ForceOnly skips ordinary tests without executing bodies.
    let mut heap0 = Heap::new();
    let fo0 = reference::execute_tests_program_with_options(
        &mut heap0,
        &program2,
        &entry2,
        root2.as_ref(),
        1,
        2_000_000,
        TestRunOptions {
            only_mode: OnlyMode::ForceOnly,
            ..Default::default()
        },
        HostMode::Deterministic,
    )
    .expect("reference force-only");
    assert_eq!(heap0.finish().expect("reference leaked").live_objects, 0);

    let mut heap1 = Heap::new();
    let fo1 = engine::execute_tests_program_with_options(
        &mut heap1,
        &program2,
        &entry2,
        root2.as_ref(),
        1,
        2_000_000,
        TestRunOptions {
            only_mode: OnlyMode::ForceOnly,
            ..Default::default()
        },
        HostMode::Deterministic,
    )
    .expect("engine prepare")
    .expect("engine force-only");
    assert_eq!(heap1.finish().expect("engine zero leaks").live_objects, 0);
    assert_eq!(fo0, fo1);
    let TestRunOutcome::Completed(fo_cases) = fo1 else {
        panic!("expected Completed for ForceOnly");
    };
    assert_eq!(fo_cases.len(), 2);
    assert!(fo_cases.iter().all(|c| c.skipped));
}

#[test]
fn reference_and_engine_enforce_per_test_and_default_timeouts_with_zero_leaks() {
    let source = r#"
module App.TimeoutUnitTest exposing (tests)

import Clock
import Duration
import Effect
import Gen
import Resource
import Test
import Result

ms : Float -> Duration.Duration
let ms n = Result.with_default Duration.zero (Duration.millis n)

spin : Int -> Int
let rec spin n = if n <= 0 then 0 else spin (n - 1)

tests : List Test.Test
let tests = [
  Test.timeout 1 (Test.test "pure_spin" (fun () -> Test.equal 0 (spin 5000000))),
  Test.timeout 20 (Test.effect_test "effect_sleep" (task {
    Effect.sleep (ms 200)
    ()
  })),
  Test.effect_test "default_sleep" (task {
    Effect.sleep (ms 200)
    ()
  }),
  Test.clock_test "clock_jump_passes" (task {
    Test.adjust (ms 3600000)
    Test.check (Test.equal 3600000 (Clock.current_time_millis ()))
  }),
  Test.timeout 1 (Test.property "prop_spin" (Gen.int 0 10) (fun _ ->
    Test.equal 0 (spin 5000000)
  )),
  Test.timeout 500 (Test.effect_test "override_passes" (task {
    let _r = Resource.acquire_release (task { 1 }) (fun _ -> ())
    Effect.sleep (ms 50)
    ()
  })),
]
"#;
    let entry = Name::new("App.TimeoutUnitTest", "tests");
    let (program, root) = lower_suite(source, &entry);
    let opts = TestRunOptions {
        default_timeout_ms: Some(10.0),
        ..Default::default()
    };

    let mut heap0 = Heap::new();
    let r0 = reference::execute_tests_program_with_options(
        &mut heap0,
        &program,
        &entry,
        root.as_ref(),
        1,
        u64::MAX,
        opts,
        HostMode::Deterministic,
    )
    .expect("reference timeout run");
    let stats0 = heap0.finish().expect("reference zero leaks after timeouts");
    assert_eq!(stats0.live_objects, 0);
    assert_eq!(stats0.allocations, stats0.frees);

    let mut heap1 = Heap::new();
    let r1 = engine::execute_tests_program_with_options(
        &mut heap1,
        &program,
        &entry,
        root.as_ref(),
        1,
        u64::MAX,
        opts,
        HostMode::Deterministic,
    )
    .expect("engine prepare")
    .expect("engine timeout run");
    let stats1 = heap1.finish().expect("engine zero leaks after timeouts");
    assert_eq!(stats1.live_objects, 0);
    assert_eq!(stats1.allocations, stats1.frees);

    assert_eq!(r0, r1, "reference and engine timeout outcomes must match");
    let TestRunOutcome::Completed(cases) = r1 else {
        panic!("expected Completed outcome");
    };
    assert_eq!(cases.len(), 6);
    assert!(!cases[0].passed);
    assert_eq!(cases[0].message.as_deref(), Some("timed out after 1 ms"));
    assert!(!cases[1].passed);
    assert_eq!(cases[1].message.as_deref(), Some("timed out after 20 ms"));
    assert!(!cases[2].passed);
    assert_eq!(cases[2].message.as_deref(), Some("timed out after 10 ms"));
    assert!(
        cases[3].passed,
        "clock_test must not fail on virtual time jump: {:?}",
        cases[3]
    );
    assert!(!cases[4].passed);
    assert_eq!(cases[4].message.as_deref(), Some("timed out after 1 ms"));
    assert!(
        cases[5].passed,
        "longer Test.timeout must override shorter default: {:?}",
        cases[5]
    );
}

#[test]
fn engine_test_runner_enforces_fuel_limits_with_zero_leaks() {
    let source = r#"
module App.FuelTest exposing (tests)

import Test

spin : Int -> Int
let rec spin n = if n == 0 then 0 else spin (n - 1)

tests : List Test.Test
let tests = [
  Test.test "exhausts fuel" (fun () -> Test.equal 0 (spin 50000)),
]
"#;
    let entry = Name::new("App.FuelTest", "tests");
    let (program, root) = lower_suite(source, &entry);

    for fuel in [50_u64, 500, 2_000] {
        let mut heap = Heap::new();
        let res = engine::execute_tests_program_with_host(
            &mut heap,
            &program,
            &entry,
            root.as_ref(),
            42,
            fuel,
            &[],
            HostMode::Deterministic,
        )
        .expect("engine prepare");
        assert!(
            matches!(res, Err(Error::OutOfFuel)),
            "expected OutOfFuel at fuel={fuel}, got {res:?}"
        );
        let stats = heap
            .finish()
            .unwrap_or_else(|e| panic!("engine leaked on OutOfFuel at fuel={fuel}: {e}"));
        assert_eq!(stats.live_objects, 0);
        assert_eq!(stats.allocations, stats.frees);
    }
}

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
#[test]
fn live_sleep_respects_test_timeout_promptly_on_both_tiers() {
    use std::time::{Duration, Instant};

    let source = r#"
module App.LiveSleepTimeoutTest exposing (tests)

import Duration
import Effect
import Test
import Result

tests : List Test.Test
let tests = [
  Test.timeout 25 (Test.effect_test "long_live_sleep" (task {
    Effect.sleep (Result.with_default Duration.zero (Duration.seconds 5))
    ()
  })),
]
"#;
    let entry = Name::new("App.LiveSleepTimeoutTest", "tests");
    let (program, root) = lower_suite(source, &entry);
    let opts = TestRunOptions::default();

    for tier in ["reference", "engine"] {
        let mut heap = Heap::new();
        let start = Instant::now();
        let outcome = if tier == "reference" {
            reference::execute_tests_program_with_options(
                &mut heap,
                &program,
                &entry,
                root.as_ref(),
                1,
                u64::MAX,
                opts,
                HostMode::LiveOs,
            )
            .expect("reference live timeout")
        } else {
            engine::execute_tests_program_with_options(
                &mut heap,
                &program,
                &entry,
                root.as_ref(),
                1,
                u64::MAX,
                opts,
                HostMode::LiveOs,
            )
            .expect("engine prepare")
            .expect("engine live timeout")
        };
        let elapsed = start.elapsed();
        let stats = heap.finish().expect("zero leaks on live sleep timeout");
        assert_eq!(stats.live_objects, 0);
        assert!(
            elapsed < Duration::from_secs(1),
            "{tier} waited {elapsed:?} instead of timing out at 25 ms"
        );
        let TestRunOutcome::Completed(results) = outcome else {
            panic!("expected Completed outcome");
        };
        assert_eq!(results.len(), 1);
        assert!(!results[0].passed);
        assert_eq!(
            results[0].message.as_deref(),
            Some("timed out after 25 ms"),
            "{tier}: {:?}",
            results[0]
        );
    }
}
