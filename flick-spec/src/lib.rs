//! What a checked state machine does, read from its typed IR.
//!
//! [`machine`] takes the value a package marks as a machine and reads its
//! functions into a [`Machine`]: the rule for each pair of a phase and an
//! input, with its conditions, the state it leads to and the commands it
//! gives. The graph, an exploration of the states, and a translation for
//! another checker start from this one description, so they cannot differ in
//! what they take the program to do.
//!
//! The crate reads no source and runs no program. Code whose meaning a term
//! cannot say stays in the description as [`Unsupported`], with its place.

mod chart;
mod decide;
mod graph;
mod layout;
mod list;
mod literal;
mod looked;
mod machine;
pub mod outline;
mod read;
mod size;
mod system;
mod term;
mod text;

pub use chart::{Chart, End, Inside, Microstep};
pub use decide::{Decision, known};
pub use graph::{Accepted, GRAPH, Graph, Named, Transition};
pub use looked::{Answer, Levels, Looked};
pub use machine::{Case, Channel, Machine, Outcome, Rule, declared, machine, reached, same_model};
pub use read::{Reader, known_host};
pub use system::System;
pub use term::{Con, Given, Place, Term, Unsupported};
pub use text::{Path, phase_of};

/// The version of what the terms of a description mean. It changes when the
/// same description would be read as another machine.
pub const SEMANTICS: u32 = 1;

/// The kind of `@label` that marks the type of a machine.
pub const LABEL: &str = "machine";

/// The kind of `@label` that marks the type of the single rules of a machine.
pub const CHART_LABEL: &str = "chart";

/// The kind of `@label` that marks the type of a system.
pub const SYSTEM_LABEL: &str = "system";

/// The kind of `@label` that marks the type of a spec.
pub const SPEC_LABEL: &str = "spec";
