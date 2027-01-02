//! What a real component tells of its phases, and what the host makes of it.

use super::{common, fixture};
use flick_backend::host::Budget;
use flick_backend::{
    Backend, BuildRequest, Failure, Generated, Limits, OptionValue, Policy, StageTimings, generate,
    generate_with_timings,
};

const TEXT: &[u8] = common::TEXT.as_bytes();

fn compile<T>(
    case: &str,
    run: impl Fn(&dyn Backend, &BuildRequest, &Policy) -> Result<T, Failure>,
) -> Result<T, Failure> {
    let (backend, mut request) = fixture(Budget::default());
    request.target.options.push(OptionValue {
        key: "fixture.case".into(),
        value: case.into(),
    });
    let policy = Policy {
        toolchains: &request.toolchains,
        environment: &[],
        reserved_paths: &[],
        authorize_step: &common::authorize,
        authorize_launch: &common::authorize_launch,
        limits: Limits::default(),
    };
    run(&backend, &request, &policy)
}

fn timed(case: &str) -> Result<(Generated, StageTimings), Failure> {
    compile(case, |backend, request, policy| {
        generate_with_timings(backend, request, policy, |_| Some(TEXT.to_vec()), true)
    })
}

fn untimed(case: &str) -> Result<Generated, Failure> {
    compile(case, |backend, request, policy| {
        generate(backend, request, policy, |_| Some(TEXT.to_vec()), true)
    })
}

#[test]
#[ignore = "build the real component fixture with `just wasm-backends`"]
fn the_phases_of_a_call_add_up_to_the_call() {
    let (generated, stages) = timed("spans").expect("a timed generation");
    let first = stages.generate_first_call.expect("the first call");
    let spans = first.spans.expect("its phases");
    let [outer, inner] = &spans.phases[..] else {
        panic!("two phases: {spans:?}")
    };
    assert_eq!((outer.name.as_str(), outer.spans), ("outer", 1));
    assert_eq!((inner.name.as_str(), inner.spans), ("inner", 1));
    assert_eq!(spans.counters, [("turns".to_owned(), 5)]);
    // what was allocated inside belongs to the inner phase alone
    assert!(inner.grown >= 8 << 20 && outer.grown < 8 << 20, "{spans:?}");
    assert_eq!(spans.total(), first.guest);
    // the replay had no listener and gave the same
    let replay = stages.generate_replay_call.expect("the replay");
    assert!(replay.spans.is_none_or(|spans| spans.phases.is_empty()));
    assert_eq!(
        generated.result(),
        untimed("spans").expect("generated").result()
    );
}

#[test]
#[ignore = "build the real component fixture with `just wasm-backends`"]
fn a_component_that_tells_nonsense_of_its_phases_is_refused() {
    for (case, why) in [
        ("spans-left", "left a phase it did not enter"),
        ("spans-unnamed", "entered a phase it did not name"),
        ("spans-uncounted", "counted what it did not name"),
        ("spans-twice", "named its phases twice"),
    ] {
        let Err(Failure::Rejected(diagnostics)) = timed(case) else {
            panic!("{case} is refused")
        };
        assert!(diagnostics[0].message.contains(why), "{diagnostics:?}");
        // it has nobody to tell it to in an ordinary build
        assert!(untimed(case).is_ok(), "{case}");
    }
}
