//! The invariants of refined types an interface carries
//! (`docs/formal/refinements.md` §6).

use serde::{Deserialize, Serialize};

/// The invariant of a type: the type, its hidden constructor, the
/// companions of its check and value, the member that proves one, its base
/// and what its check is of the parameter. An importer validates it against
/// the exports before it proves anything with it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Invariant {
    pub module: String,
    pub ty: String,
    pub constructor: String,
    pub check: String,
    pub value: String,
    pub prove: String,
    /// `Int`, `Float`, `String` or `Bool`.
    pub base: String,
    pub summary: CheckOf,
}

/// The check of an invariant, of its parameter, in the order it runs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CheckOf {
    Const(bool),
    Not(Box<CheckOf>),
    And(Box<CheckOf>, Box<CheckOf>),
    Or(Box<CheckOf>, Box<CheckOf>),
    /// `f x` of a top-level function that takes no dictionary.
    Call {
        module: String,
        name: String,
    },
    /// The parameter itself, a `Bool`.
    Truth,
    /// `x op c`: `<`, `<=`, `>`, `>=`; an `Int` or the bits of a finite `Float`.
    Compare {
        op: String,
        int: Option<i32>,
        float: Option<u64>,
    },
    /// `x == c`: a number by its bits, a text or a `Bool`.
    Equals {
        number: Option<u64>,
        text: Option<String>,
        boolean: Option<bool>,
    },
    Opaque,
}
