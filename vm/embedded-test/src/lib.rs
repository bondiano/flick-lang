//! A board made of software. A [`Scenario`] says what happens to its devices
//! and when: the clock moves only when the scenario moves it, so a run never
//! sleeps and always leaves the same trace.
//!
//! The programs, the scenarios and their traces do not depend on this board: a
//! real one can run the same images and compare its trace. The times in a
//! [`Report`] are simulated and say nothing about hardware.

mod board;
mod run;
mod scenario;
mod trace;

pub use run::{Report, run};
pub use scenario::Scenario;
