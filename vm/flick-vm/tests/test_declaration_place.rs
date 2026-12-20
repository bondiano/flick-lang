//! Declaration place (`Module:line`) reporting across all three VM tiers
//! (Reference, Engine bytecode, and Engine with native code) for every test
//! combinator and failure mode.

use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine;
use flick_vm::reference::{self, Heap, HostMode, TestCaseResult, TestRunOptions, TestRunOutcome};

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/Place.fl") {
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
        &[PathBuf::from("/Place.fl")],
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

const PLACE_SUITE: &str = "\
module App.PlaceTest exposing (tests)

import Clock
import Duration
import Effect
import Gen
import Host
import Test

type error Boom = Boom String

spin : Int -> BigInt ->{Host.Clock} Unit
let rec spin remaining deadline =
  if remaining > 0 && Clock.monotonic_time_nanos () < deadline then
    spin (remaining - 1) deadline

tests : List Test.Test
let tests = [
  Test.test \"pass\" (fun () -> Test.equal 1 1),
  Test.skip (Test.test \"skipped\" (fun () -> Test.equal 1 2)),
  Test.test \"pure_assert\" (fun () -> Test.equal 5 4),
  Test.effect_test \"effect_typed\" (task { Fail.fail (Boom \"nope\") }),
  Test.effect_test \"effect_defect\" (task { Effect.die \"boom\" }),
  Test.effect_test \"effect_interrupt\" (task { Effect.interrupt () }),
  Test.clock_test \"clock_assert\" (task {
    Test.adjust Duration.zero
    Test.check (Test.equal 1 2)
  }),
  Test.timeout 1 (Test.effect_test \"effect_timeout\" (task {
    let start = Clock.monotonic_time_nanos ()
    spin 1000000 (start + 100000000n)
  })),
  Test.group \"nested\" [
    Test.property \"prop_fail\" (Gen.int 1 10) (fun n -> Test.is_true \"too big\" (n < 0)),
  ],
]
";

fn assert_place_summary(tier: &str, results: &[TestCaseResult]) {
    let summary: Vec<(&str, bool, bool, Option<&str>)> = results
        .iter()
        .map(|r| (r.name.as_str(), r.passed, r.skipped, r.place.as_deref()))
        .collect();
    assert_eq!(
        summary,
        vec![
            ("App.PlaceTest > pass", true, false, None),
            ("App.PlaceTest > skipped", true, true, None),
            (
                "App.PlaceTest > pure_assert",
                false,
                false,
                Some("App.PlaceTest:21")
            ),
            (
                "App.PlaceTest > effect_typed",
                false,
                false,
                Some("App.PlaceTest:22")
            ),
            (
                "App.PlaceTest > effect_defect",
                false,
                false,
                Some("App.PlaceTest:23")
            ),
            (
                "App.PlaceTest > effect_interrupt",
                false,
                false,
                Some("App.PlaceTest:24")
            ),
            (
                "App.PlaceTest > clock_assert",
                false,
                false,
                Some("App.PlaceTest:25")
            ),
            (
                "App.PlaceTest > effect_timeout",
                false,
                false,
                Some("App.PlaceTest:29")
            ),
            (
                "App.PlaceTest > nested > prop_fail",
                false,
                false,
                Some("App.PlaceTest:34")
            ),
        ],
        "{tier} results mismatch"
    );
}

#[test]
fn all_vm_tiers_report_declaration_place_on_every_failure_mode_only() {
    let entry = Name::new("App.PlaceTest", "tests");
    let (program, root) = lower_suite(PLACE_SUITE, &entry);
    let options = TestRunOptions::default();

    let mut heap_ref = Heap::new();
    let TestRunOutcome::Completed(ref_results) = reference::execute_tests_program_with_options(
        &mut heap_ref,
        &program,
        &entry,
        root.as_ref(),
        7,
        2_000_000,
        options,
        HostMode::Deterministic,
    )
    .expect("reference run") else {
        panic!("expected Completed");
    };
    assert_eq!(heap_ref.finish().expect("ref leaks").live_objects, 0);

    let mut heap_eng = Heap::new();
    let prepared = match root.as_ref() {
        Some(r) => engine::prepare_rooted(&program, &entry, r).expect("engine prepare"),
        None => engine::prepare(&program, &entry).expect("engine prepare"),
    };
    let TestRunOutcome::Completed(eng_results) = engine::execute_prepared_tests_with_options(
        &mut heap_eng,
        &prepared,
        7,
        2_000_000,
        options,
        HostMode::Deterministic,
    )
    .expect("engine run") else {
        panic!("expected Completed");
    };
    assert_eq!(heap_eng.finish().expect("engine leaks").live_objects, 0);

    let mut heap_nat = Heap::new();
    let native_img = match root.as_ref() {
        Some(r) => engine::native::prepare_rooted(&program, &entry, r).expect("native prepare"),
        None => engine::native::prepare(&program, &entry).expect("native prepare"),
    };
    let TestRunOutcome::Completed(nat_results) =
        engine::native::execute_prepared_tests_with_options(
            &mut heap_nat,
            &native_img,
            7,
            2_000_000,
            options,
            HostMode::Deterministic,
        )
        .expect("native run")
    else {
        panic!("expected Completed");
    };
    assert_eq!(heap_nat.finish().expect("native leaks").live_objects, 0);

    assert_place_summary("reference", &ref_results);
    assert_place_summary("engine", &eng_results);
    assert_place_summary("native", &nat_results);
    assert_eq!(ref_results, eng_results, "reference vs engine mismatch");
    assert_eq!(eng_results, nat_results, "engine vs native mismatch");
}
