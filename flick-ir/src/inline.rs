//! The `@inline` preference a checked function carries to the optimizer.

use serde::{Deserialize, Serialize};

/// How a function asks to be expanded at its calls, as `@inline`,
/// `@inline always` or `@inline never` writes it. A function without one
/// leaves the choice to the optimizer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum InlineHint {
    /// `@inline`: favor expansion where it pays, across modules too.
    Prefer,
    /// `@inline always`: expand even where the size heuristic would decline.
    Always,
    /// `@inline never`: keep the call, in every copy of the function too.
    Never,
}

impl InlineHint {
    /// The hint the argument of `@inline` names: none for a bare one.
    pub fn from_argument(argument: &str) -> Option<Self> {
        match argument {
            "" => Some(Self::Prefer),
            "always" => Some(Self::Always),
            "never" => Some(Self::Never),
            _ => None,
        }
    }
}
