//! Runs a state machine by its description, for a spec that says what the
//! machine must do. Nothing here runs the program or an effect: a decision is
//! a rule of [`flick_spec::Machine`] applied to values.

mod explored;
mod inputs;
mod record;
mod scenario;
mod search;
mod spec;
mod text;
pub mod trace;
mod value;

pub use explored::Explored;
pub use inputs::Given;
pub use record::{
    Assumption, At, Claim, Evidence, Form, Graph, Moment, Record, Report, Sample, Statement,
    Step as Taken, Subject, Tool, digest,
};
pub use scenario::{Answer, Occurrence, Run, Verdict, run};
pub use search::{Finding, Move, Reached, Search, Stop, search};
pub use spec::{Domain, Expected, Property, Rule, Scenario, Spec, Step, spec};
pub use text::Shown;
