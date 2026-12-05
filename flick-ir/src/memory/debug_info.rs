//! Source names a debugger shows for memory-IR functions and their values.
//!
//! The table sits beside a [`super::Program`] like its `op_spans`: no
//! operation reads it, so execution, validation and ownership never depend
//! on it, and an empty table serializes as nothing.

use std::collections::BTreeMap;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::{CodeId, Local, MemorySpan, Name};

/// Where a function defines a value: a parameter, or the `Let` with this
/// pre-order instruction index, numbered as the keys of `op_spans` are.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum DebugSite {
    Param(Local),
    Let(usize),
}

/// The source binder of a value and its type, when the checker knew it.
/// Types are text, as `IrType` displays them, so a VM that only reads them
/// links no type decoder.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DebugLocal {
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ty: Option<String>,
}

/// What a function is in the source.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DebugFunctionKind {
    /// Evaluates a global's value once.
    Initializer,
    /// The function a global binds: where a breakpoint on its name stops.
    Entry,
    /// Any other lambda, curried stage or task body.
    Lambda,
    /// A generated branch, match or loop helper. A debugger counts it as
    /// part of the function that calls it.
    Helper,
}

/// The global a function belongs to and its kind.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DebugFunction {
    pub name: Name,
    pub kind: DebugFunctionKind,
    /// The source of a lambda or task. Its prologue, which unpacks captures
    /// and the argument, carries this span, which no body expression has.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<MemorySpan>,
    /// The type of what the function returns, when the checker knew it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub result: Option<String>,
}

/// Names and kinds of a program's functions and values, for a debugger.
#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
pub struct DebugInfo {
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty", with = "entries")]
    pub locals: BTreeMap<(CodeId, DebugSite), DebugLocal>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub functions: BTreeMap<CodeId, DebugFunction>,
}

impl DebugInfo {
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.locals.is_empty() && self.functions.is_empty()
    }

    /// Whether a debugger counts `code` as part of its caller; code without
    /// names, such as an image's, counts as a function of its own.
    #[must_use]
    pub fn is_helper(&self, code: CodeId) -> bool {
        self.functions
            .get(&code)
            .is_some_and(|function| function.kind == DebugFunctionKind::Helper)
    }

    /// Copies the entries of `codes` renamed by `remap`, dropping the others.
    #[must_use]
    pub fn remapped(&self, remap: &BTreeMap<CodeId, CodeId>) -> Self {
        Self {
            locals: self
                .locals
                .iter()
                .filter_map(|(&(code, site), local)| {
                    Some(((*remap.get(&code)?, site), local.clone()))
                })
                .collect(),
            functions: self
                .functions
                .iter()
                .filter_map(|(code, function)| Some((*remap.get(code)?, function.clone())))
                .collect(),
        }
    }

    /// Adds `other`'s entries, which describe codes this table does not have.
    pub fn extend(&mut self, other: Self) {
        self.locals.extend(other.locals);
        self.functions.extend(other.functions);
    }

    /// Drops the entries of codes `keep` rejects.
    pub fn retain_codes(&mut self, mut keep: impl FnMut(CodeId) -> bool) {
        self.locals.retain(|&(code, _), _| keep(code));
        self.functions.retain(|&code, _| keep(code));
    }
}

/// Tuple keys as a list of entries, which JSON can encode.
mod entries {
    use super::{
        BTreeMap, CodeId, DebugLocal, DebugSite, Deserialize, Deserializer, Serialize, Serializer,
    };

    pub(super) fn serialize<S: Serializer>(
        locals: &BTreeMap<(CodeId, DebugSite), DebugLocal>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        let entries: Vec<_> = locals.iter().collect();
        entries.serialize(serializer)
    }

    pub(super) fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<BTreeMap<(CodeId, DebugSite), DebugLocal>, D::Error> {
        let entries = Vec::<((CodeId, DebugSite), DebugLocal)>::deserialize(deserializer)?;
        Ok(entries.into_iter().collect())
    }
}
