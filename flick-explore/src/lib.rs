//! Runs a state machine by its description, for a spec that says what the
//! machine must do. Nothing here runs the program or an effect: a decision is
//! a rule of [`flick_spec::Machine`] applied to values.

mod inputs;
mod scenario;
mod search;
mod spec;
mod text;

pub use inputs::Given;
pub use scenario::{Answer, Occurrence, Run, Verdict, run};
pub use search::{Finding, Search, Stop, replays, search};
pub use spec::{Domain, Expected, Property, Rule, Scenario, Spec, Step, spec};
pub use text::Shown;
