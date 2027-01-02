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

/// The release optimization goal for one function, including its nested
/// lambdas. An absent attribute leaves the target's normal policy in force.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum OptimizeMode {
    /// Favor fewer calls, even if the body grows.
    Speed,
    /// Favor compact code, even if a call remains.
    Size,
    /// Skip optional body optimizations and keep the function out of line.
    None,
}

impl OptimizeMode {
    pub const fn argument(self) -> &'static str {
        match self {
            Self::Speed => "speed",
            Self::Size => "size",
            Self::None => "none",
        }
    }

    pub fn from_argument(argument: &str) -> Option<Self> {
        match argument {
            "speed" => Some(Self::Speed),
            "size" => Some(Self::Size),
            "none" => Some(Self::None),
            _ => None,
        }
    }
}
