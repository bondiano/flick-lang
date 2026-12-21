//! The target preflight gates the generation: its refusal is what the driver
//! reports, whether the host generated beside it or skipped the generation.

use std::time::Duration;

use flick_backend::*;

use super::common::{self, descriptor, diagnostic, request};

fn refusal(message: &str) -> Vec<Diagnostic> {
    let mut found = diagnostic();
    found.severity = Severity::Error;
    found.message = message.into();
    vec![found]
}

fn call(outcome: Result<BuildResult, Vec<Diagnostic>>) -> GenerateCall {
    GenerateCall {
        outcome,
        took: Duration::ZERO,
        parts: None,
    }
}

/// Runs the preflight and both generations at once, as the component host
/// does, answering each with what `answers` gives.
struct Beside {
    answers: fn() -> Checked,
}

/// Refuses its target and must never be asked to generate.
struct Refusing;

impl Backend for Beside {
    fn describe(&self) -> Descriptor {
        descriptor()
    }

    fn check_target(
        &self,
        _request: &BuildRequest,
        _inputs: &mut dyn Inputs,
    ) -> Result<TargetSupport, Vec<Diagnostic>> {
        unreachable!("the preflight runs beside the generation")
    }

    fn generate(
        &self,
        _request: &BuildRequest,
        _inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        unreachable!("the generation runs beside the preflight")
    }

    fn check_and_generate(
        &self,
        _request: &BuildRequest,
        _inputs: &mut dyn Inputs,
        _replay: bool,
    ) -> Checked {
        (self.answers)()
    }
}

impl Backend for Refusing {
    fn describe(&self) -> Descriptor {
        descriptor()
    }

    fn check_target(
        &self,
        _request: &BuildRequest,
        _inputs: &mut dyn Inputs,
    ) -> Result<TargetSupport, Vec<Diagnostic>> {
        Err(refusal("preflight"))
    }

    fn generate(
        &self,
        _request: &BuildRequest,
        _inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        unreachable!("a refused preflight stops the generation")
    }
}

fn run(backend: &dyn Backend) -> Result<Generated, Failure> {
    let policy = Policy {
        authorize_step: &common::authorize,
        authorize_launch: &common::authorize_launch,
        toolchains: &[],
        environment: &[],
        reserved_paths: &[],
        limits: Limits::default(),
    };
    let read = |_: &str| Some(common::TEXT.as_bytes().to_vec());
    generate(backend, &request(), &policy, read, true)
}

fn refused_check() -> CheckCall {
    CheckCall {
        outcome: Err(refusal("preflight")),
        took: Duration::ZERO,
        parts: None,
    }
}

fn reported(backend: &dyn Backend) -> String {
    let Err(Failure::Rejected(found)) = run(backend) else {
        panic!("a refused preflight")
    };
    found[0].message.clone()
}

#[test]
fn a_refused_preflight_discards_the_generation_beside_it() {
    let answers = || Checked {
        check: refused_check(),
        generated: Some((call(Ok(common::result())), Some(call(Ok(common::result()))))),
        generation: Duration::ZERO,
    };
    assert_eq!(reported(&Beside { answers }), "preflight");
}

#[test]
fn a_refused_preflight_wins_over_a_failed_generation_beside_it() {
    let answers = || Checked {
        check: refused_check(),
        generated: Some((call(Err(refusal("first"))), None)),
        generation: Duration::ZERO,
    };
    assert_eq!(reported(&Beside { answers }), "preflight");
}

#[test]
fn a_preflight_that_passes_without_a_generation_is_a_protocol_failure() {
    let answers = || Checked {
        check: CheckCall {
            outcome: Ok(TargetSupport {
                capabilities: descriptor().capabilities,
            }),
            took: Duration::ZERO,
            parts: None,
        },
        generated: None,
        generation: Duration::ZERO,
    };
    let Err(Failure::Protocol(why)) = run(&Beside { answers }) else {
        panic!("a generation is required")
    };
    assert!(why.contains("generated nothing"), "{why}");
}

#[test]
fn a_host_in_turn_never_generates_after_a_refused_preflight() {
    assert_eq!(reported(&Refusing), "preflight");
}
