//! What a generation tells the host about its time.

use flick_backend::Inputs;
use flick_backend::spans::Spans;
use flick_backend_support::opt::{OptimizeReport, Phase};

/// The phases of this backend, which come after those of the optimizer.
#[derive(Clone, Copy)]
#[repr(u32)]
pub(super) enum Work {
    Read = Phase::Finalize as u32 + 1,
    Print,
    Map,
}

const WORK: [&str; 3] = ["read the request", "print", "map to the sources"];

/// Names the phases and the counters. Gives nobody when nobody listens, so
/// that the host is not called for nothing.
pub(super) fn begin(inputs: &dyn Inputs) -> &'static dyn Spans {
    let optimizer = Phase::NAMES.map(|name| format!("optimizer: {name}"));
    let phases: Vec<_> = (optimizer.iter().map(String::as_str)).chain(WORK).collect();
    let counters = OptimizeReport::default().counters().map(|(name, _)| name);
    let spans = inputs.spans();
    if spans.begin(&phases, &counters) {
        spans
    } else {
        &()
    }
}

pub(super) fn timed<T>(spans: &dyn Spans, work: Work, run: impl FnOnce() -> T) -> T {
    spans.enter(work as u32);
    let result = run();
    spans.leave();
    result
}
