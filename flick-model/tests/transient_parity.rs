//! Reference-model parity and type-checking test for automatic transient
//! collection sessions (`#1055`): verifies that the shared fixture
//! `tests/run/codegen/transient_sessions.fl` (covering `Trie` and `HashRing`
//! across `fold_left`, `fold_right`, self tail loops, uncaptured `let mut`,
//! pipelines, single-use `let` chains, multi-use read after next update,
//! closure capture, record store, cross-fiber read, unknown call, and
//! `try`-recovered mid-chain failure) typechecks and evaluates to the exact
//! expected `.stdout` in the reference model.

use flick_model::eval::Outcome;
use flick_model::run;

const FUEL: u64 = 50_000_000;

#[test]
fn transient_sessions_fixture_matches_reference_model() {
    let source = include_str!("../../tests/run/codegen/transient_sessions.fl");
    let expected = include_str!("../../tests/run/codegen/transient_sessions.stdout");
    let modules = run::compile_source(source).expect("transient_sessions.fl compiles");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert!(
        errors.is_empty(),
        "reference model rejected transient_sessions.fl: {errors:?}"
    );
    let main = run::main_of(&modules).expect("App.Main.main");
    let ran = run::run_main(&program, &main, FUEL);
    assert!(
        matches!(ran.outcome, Outcome::Value(_)),
        "expected value outcome, got {:?}",
        ran.outcome
    );
    assert_eq!(ran.stdout, expected);
}
