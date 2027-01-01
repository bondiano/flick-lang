//! Runs a state machine by its description, for a spec that says what the
//! machine must do. Nothing here runs the program or an effect: a decision is
//! a rule of [`flick_spec::Machine`] applied to values.

mod awaited;
mod claim;
mod explored;
pub mod form;
mod inputs;
mod inside;
mod record;
pub mod review;
mod runs;
mod scenario;
mod search;
pub mod sim;
pub mod simulate;
mod spec;
mod steps;
mod text;
mod theorem;
pub mod tla;
pub mod trace;
mod value;
mod written;

pub use claim::{Assumption, Claim, Fairness, Form, Statement, Subject};
pub use explored::Explored;
pub use inputs::{Given, Inputs, inputs, values};
pub use inside::{Fault, Inner, Unsettled};
pub use record::{At, Checker, Evidence, Graph, Record, Report, Sample, Tool, Unread, digest};
pub use scenario::{Answer, Occurrence, Run, Verdict, run};
pub use search::{
    Finding, How, Met, Move, Reached, Search, Stop, Wait, search, search_whole, search_with,
};
pub use spec::{Domain, Expected, Fair, Property, Rule, Scenario, Spec, Step, Where, spec};
pub use steps::{Moment, Step as Taken};
pub use text::Shown;
pub use theorem::{Artifact, Function, Theorem};
