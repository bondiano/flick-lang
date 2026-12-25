//! The data and dictionary ABI of a compiled module, and summaries of its
//! values, as a build records them in its interface.

use flick_ir::InlineHint;
use serde::{Deserialize, Serialize};

use crate::types::EnumLit;

/// A target compiled code of a module exists for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Target {
    Js,
    Go,
}

/// The ABI of a compiled module.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Abi {
    /// The constructors of each type and error the module declares.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub data: Vec<Data>,
    /// The dictionary of each instance the module declares.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dictionaries: Vec<Dictionary>,
    /// Summaries of the module's top-level values.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub values: Vec<Summary>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Data {
    #[serde(rename = "type")]
    pub ty: String,
    pub constructors: Vec<ConstructorAbi>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConstructorAbi {
    pub name: String,
    /// The qualified id: package, module, type and name.
    pub id: String,
    /// The `_tag` of its values: the name and a hash of the id; absent for
    /// an `unboxed` or `untagged` type, whose values are their field.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tag: Option<String>,
    /// Fields `_0` … `_{arity - 1}`.
    pub arity: usize,
    /// The dictionaries a value of a GADT holds after its fields: `$0` … in
    /// JS, the fields after the others in Go.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub dicts: usize,
    /// The literal its value is, for a constructor of an enum.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub literal: Option<EnumLit>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Dictionary {
    /// The instance head, as `Dict::Instance` names it.
    pub instance: String,
    /// The JS export of the dictionary.
    pub export: String,
    /// Dictionaries of the context it takes.
    pub context: usize,
    pub methods: Vec<String>,
    /// Superclasses it has a getter `$Class` for.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub supers: Vec<String>,
}

/// What an optimizing importer may rely on about a value.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Summary {
    /// Direct requests in source order, followed by those of referenced helpers.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub memory: Vec<flick_ir::MemoryEvidence>,
    /// Checked move, loan, and exclusivity summary of this value (`#1678`).
    #[cfg(not(target_arch = "wasm32"))]
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ownership: Option<flick_ir::OwnershipSummary>,
    pub name: String,
    /// One character per parameter of its definition: `.` pure, `!` runtime.
    pub stages: String,
    /// Dictionaries it takes before its parameters.
    pub dicts: usize,
    /// Whether applying it to all its parameters may throw or not end;
    /// `false` only when that is certain.
    pub partial: bool,
    /// The `@inline` hint of its definition. An importer reading the
    /// interface alone has no body to expand and keeps the call.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub inline: Option<InlineHint>,
    /// The release optimization goal of the exported function.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub optimize: Option<flick_ir::OptimizeMode>,
}

/// Whether a count is left out of the interface file.
#[allow(clippy::trivially_copy_pass_by_ref)]
fn is_zero(n: &usize) -> bool {
    *n == 0
}
