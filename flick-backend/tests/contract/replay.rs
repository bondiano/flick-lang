use std::time::Duration;

use flick_backend::*;

use super::common::{self, descriptor, diagnostic, request};

/// Answers both calls of the replay at once, as the component host does,
/// with the outcome `calls` gives for each.
struct AtOnce {
    calls: fn(&str) -> Option<GenerateCall>,
}

impl Backend for AtOnce {
    fn describe(&self) -> Descriptor {
        descriptor()
    }

    fn check_target(
        &self,
        _request: &BuildRequest,
        _inputs: &mut dyn Inputs,
    ) -> Result<TargetSupport, Vec<Diagnostic>> {
        Ok(TargetSupport {
            capabilities: descriptor().capabilities,
        })
    }

    fn generate(
        &self,
        _request: &BuildRequest,
        _inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        unreachable!("a replayed generation asks for both calls at once")
    }

    fn generate_twice(
        &self,
        _request: &BuildRequest,
        _inputs: &mut dyn Inputs,
    ) -> (GenerateCall, Option<GenerateCall>) {
        let first = (self.calls)("first").expect("a first call");
        (first, (self.calls)("replay"))
    }
}

fn refused(message: &str) -> GenerateCall {
    let mut found = diagnostic();
    found.severity = Severity::Error;
    found.message = message.into();
    GenerateCall {
        outcome: Err(vec![found]),
        took: Duration::ZERO,
        parts: None,
    }
}

fn replay(backend: &AtOnce) -> Result<Generated, Failure> {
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

#[test]
fn when_both_calls_fail_the_first_one_is_reported() {
    let calls = |which: &str| Some(refused(which));
    let Err(Failure::Rejected(found)) = replay(&AtOnce { calls }) else {
        panic!("a refused generation")
    };
    assert_eq!(found[0].message, "first");
}

#[test]
fn a_skipped_replay_is_a_protocol_failure() {
    let calls = |which: &str| {
        (which == "first").then(|| GenerateCall {
            outcome: Ok(common::result()),
            took: Duration::ZERO,
            parts: None,
        })
    };
    let Err(Failure::Protocol(why)) = replay(&AtOnce { calls }) else {
        panic!("a replay is required")
    };
    assert!(why.contains("skipped the determinism replay"), "{why}");
}
