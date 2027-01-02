//! A build in units gives the files of the build of the whole program, and
//! runs only what changed.

use std::collections::HashMap;
use std::sync::{Mutex, PoisonError};

use flick_backend::{
    Artifact, BuildResult, Limits, Policy, Shared, UnitCounts, UnitStore, generate, generate_units,
};
use flick_backend_js::Javascript;

use super::Prepared;
use super::component_tests::{compile_fixture, prepare_fixture};

/// The answers of the builds before.
#[derive(Default)]
struct Kept(Mutex<HashMap<String, Shared>>);

impl UnitStore for Kept {
    fn load(&self, _: &str, key: &str) -> Option<Shared> {
        let kept = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        kept.get(key).cloned()
    }

    fn keep(&self, _: &str, key: &str, answer: Shared) {
        let mut kept = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        kept.insert(key.to_owned(), answer);
    }
}

fn policy() -> Policy<'static> {
    Policy {
        toolchains: &[],
        environment: &[],
        reserved_paths: &[],
        limits: Limits::default(),
        authorize_step: &|_| Ok(()),
        authorize_launch: &|_| Ok(()),
    }
}

fn whole(prepared: &Prepared) -> BuildResult {
    let read = |id: &str| prepared.bytes.get(id).cloned();
    let built = generate(&Javascript, &prepared.request, &policy(), read, true);
    built.expect("the whole program").result().clone()
}

fn in_units(prepared: &Prepared, kept: &Kept) -> Option<(BuildResult, UnitCounts)> {
    let read = |id: &str| prepared.bytes.get(id).cloned();
    let view = prepared.program.as_view();
    let built = generate_units(
        &Javascript,
        &prepared.request,
        &view,
        &policy(),
        read,
        kept,
        Some(&Javascript),
    );
    let (generated, counts) = built.expect("no unit fails")?;
    Some((generated.result().clone(), counts))
}

fn same(units: &BuildResult, whole: &BuildResult) {
    let paths = |result: &BuildResult| -> Vec<_> {
        result.artifacts.iter().map(|a| a.path.clone()).collect()
    };
    assert_eq!(paths(units), paths(whole));
    for (unit, whole) in units.artifacts.iter().zip(&whole.artifacts) {
        let text = |artifact: &Artifact| String::from_utf8_lossy(&artifact.bytes).into_owned();
        assert_eq!(text(unit), text(whole), "{}", whole.path);
    }
    assert_eq!(units, whole);
}

#[test]
fn units_give_the_files_of_the_whole_program() {
    for (path, release) in [
        ("tests/run/bootstrap/inline_nested.fl", false),
        ("tests/rt/owner_foreign_policy.fl", false),
        ("tests/run/bootstrap/inline_nested.fl", true),
        ("tests/rt/owner_foreign_policy.fl", true),
    ] {
        let (host, mut sources, compilation) = compile_fixture(path, true);
        let (prepared, _) =
            prepare_fixture(&host, &mut sources, &compilation, false, release, true);
        let kept = Kept::default();
        let expected = whole(&prepared);
        let (cold, counts) = in_units(&prepared, &kept).expect("the build has units");
        same(&cold, &expected);
        assert_eq!(counts.summarized, counts.modules);
        assert_eq!(counts.emitted, counts.units);
        assert!(counts.planned);
        assert_eq!(counts.concluded, release);
        let (warm, counts) = in_units(&prepared, &kept).expect("the build has units");
        assert_eq!(warm, cold);
        let ran = (counts.summarized, counts.planned, counts.emitted);
        assert_eq!((ran, counts.concluded), ((0, false, 0), false));
    }
}

#[test]
fn a_build_that_needs_the_whole_program_is_refused() {
    let path = "tests/run/bootstrap/inline_nested.fl";
    for release in [false, true] {
        let (host, mut sources, compilation) = compile_fixture(path, true);
        let (prepared, _) = prepare_fixture(&host, &mut sources, &compilation, true, release, true);
        assert!(in_units(&prepared, &Kept::default()).is_none());
    }
}
