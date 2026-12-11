//! `λRT` on traces (docs/formal/runtime.md). With `FLICK_TRACE` set, both
//! runtimes write the steps of the owner contract as JSON lines; the
//! `flick-trace` crate parses them and projects them. [`monitor::check`]
//! replays a trace and reports the first step `λRT` does not allow;
//! [`project::project`] is what of a trace must agree between the JS and Go
//! runs of one program: per owner, not the ids of fibers or the global
//! order of steps.

pub mod monitor;

pub use flick_trace::{Event, parse, project};
