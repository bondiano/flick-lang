//! What an exported module is: its files, and what its names and numbers mean
//! in the program.

use flick_spec::{Channel, Term};
use serde::{Deserialize, Serialize};

use crate::claim::Form;
use crate::record::Sample;

/// The files of an exported spec.
pub struct Exported {
    pub module: String,
    pub config: String,
    pub map: Map,
}

impl Exported {
    /// The configuration that asks for one property alone, so that an answer
    /// is of that one.
    pub fn alone(&self, property: &Exposed) -> String {
        let others = |line: &&str| {
            let mut all = self.map.properties.iter();
            !all.any(|one| one.name != property.name && line.ends_with(&format!(" {}", one.name)))
        };
        let lines: Vec<&str> = self.config.lines().filter(others).collect();
        lines.join("\n") + "\n"
    }
}

/// What the names and numbers of a module mean in the program.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Map {
    /// Always [`FORMAT`](super::FORMAT).
    pub format: String,
    /// Always [`VERSION`](super::VERSION): a reader of another one refuses the file.
    pub version: u32,
    /// The digest of the description that the module was made from.
    pub system: String,
    pub spec: String,
    /// The module with the SHA-256 of its text and that of its configuration.
    pub module: String,
    pub text: String,
    pub config: String,
    /// What the module lists. None for one of the rules, which TLC makes the
    /// states from.
    pub table: Option<Table>,
    /// The steps that the states furthest from the start are away, when they
    /// got no input.
    pub max_depth: Option<usize>,
    /// The variables that each state of a run has.
    pub variables: Vec<String>,
    /// The fields that got some values of their type.
    pub sampled: Vec<Sample>,
    /// The inputs that no state got.
    pub untried: Vec<String>,
    /// What the parameter of an action counts, from 1 on.
    pub inputs: Vec<(Channel, Term)>,
    pub actions: Vec<Action>,
    pub properties: Vec<Exposed>,
    /// What is asked of the machine and not of the module.
    pub left: Vec<Left>,
    /// Where the rules have no formula. TLC ends when it comes there.
    pub stops: Vec<Stops>,
}

/// The size of the graph in a module.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Table {
    pub states: usize,
    pub steps: usize,
    /// Of all states and steps, as evidence has it.
    pub graph: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Stops {
    /// The input whose decision it is. None for what a state shows or whether
    /// it is done.
    pub input: Option<usize>,
    pub whys: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Action {
    /// In the module.
    pub name: String,
    /// In the description: `Wire.Deliver`.
    pub id: String,
    pub inputs: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Exposed {
    /// In the module.
    pub name: String,
    pub property: String,
    pub form: Form,
    /// Whether TLC computes the condition. Else the module lists the states or
    /// the steps for which Flick did, for this reason.
    pub listed: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Left {
    pub property: String,
    pub why: String,
}
