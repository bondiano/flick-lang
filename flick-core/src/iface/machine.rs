//! A state machine as the interface of its module tells it.

use flick_spec::{Graph, Machine};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct MachineModel {
    /// The value of the module that is the machine.
    pub name: String,
    /// The version of what the description means.
    pub semantics: u32,
    /// Names the behavior of the machine: its code with all the code it
    /// calls, and `semantics`. Absent where a part of that code has no
    /// identity.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub digest: Option<String>,
    /// Where each input leads. A constructor that the module does not export
    /// is `_1`, by its place in its type.
    pub graph: Graph,
    /// The rules with their conditions and data, where the block says
    /// `publish model`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub model: Option<Box<Machine>>,
}
