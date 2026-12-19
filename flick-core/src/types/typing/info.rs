use std::collections::HashSet;

use flick_ir::{Adapter, ForeignMode};
use serde::{Deserialize, Serialize};

use super::{ForeignOwnerPolicy, Range, Typing};
use crate::diagnostics::Diagnostic;
#[cfg(feature = "ide")]
use crate::source::Span;
use crate::types::classes::{self, Dict};
use crate::types::ffi::PendingForeign;
use crate::types::gadt::branch::as_field_given;
use crate::types::gadt::row_facts::Equation;
use crate::types::lang::Lang;
use crate::types::ty::Type;

#[cfg(feature = "ide")]
/// Lexical owner metadata for hover and refactoring on `defer` / `errdefer`.
#[derive(Debug, Clone)]
pub struct DeferInfo {
    /// Span of the selected explicit `scope` keyword.
    pub owner_span: Span,
    /// Full byte range of the selected explicit `scope` expression.
    pub owner_node: Range,
    /// Optional explicit owner name (`scope name { … }`).
    pub owner_name: Option<String>,
    /// Whether the statement is `errdefer` (`true`) or `defer` (`false`).
    pub is_errdefer: bool,
}

/// A conversion selected for known endpoints, with its solved dictionary.
#[derive(Debug, Clone)]
pub struct Coercion {
    pub method: String,
    pub dict: Dict,
}

/// What `===` compares for an `==` (see [`Typing::identity_eq`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Identity {
    Value,
    Tag,
}

/// Shape of a compiler-generated structural `Default` instance for tuples or
/// closed records.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DefaultShape {
    Tuple(usize),
    Record(Vec<String>),
}

/// How a `foreign` is called: its arrows, the dictionaries it takes and
/// what its metadata says.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ForeignInfo {
    /// Scope explicitly declared on each original source arrow.
    #[serde(default)]
    pub scoped_stages: Vec<bool>,
    #[serde(default)]
    pub owner_result: Option<Box<ForeignOwnerPolicy>>,
    pub stages: Vec<bool>,
    pub dicts: usize,
    /// `arity n`, when written.
    pub arity: Option<usize>,
    /// The `catch` mapping expression.
    pub catch: Option<Range>,
    pub adapter: Adapter,
    /// Whether each parameter `0..arity` has head type `List a` (after WHNF
    /// alias expansion). Used by in-process backend adapter validation on
    /// platforms where `Foreign.ty` is not populated.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub list_params: Vec<bool>,
    /// How the host is called: the mode as written, else as the signature tells.
    pub mode: ForeignMode,
}

impl ForeignInfo {
    /// The JS arguments: `arity n`, or the stages up to the first runtime one.
    pub fn js_arity(&self) -> usize {
        self.arity.unwrap_or_else(|| {
            self.stages
                .iter()
                .position(|&runtime| runtime)
                .map_or(self.stages.len(), |i| i + 1)
        })
    }
}

/// Constraints that are solved by the region checker, and the equalities a
/// GADT branch assumes, pass no dictionary.
pub fn passes_dictionary(constraint: &Type) -> bool {
    let class = |item| classes::args_of(constraint, item).is_some();
    !class(Lang::Outlives)
        && classes::overlay_args(constraint).is_none()
        && !class(Lang::Provided)
        && !class(Lang::Detached)
        && !class(Lang::NoControl)
        && !class(Lang::Dup)
        && !class(Lang::Discard)
        && !class(Lang::TypeEq)
        && Equation::from_given(constraint).is_none()
        && as_field_given(constraint).is_none()
}

impl Typing {
    /// Where a dictionary is passed, known once the module is solved and
    /// before `finish_typing` sorts the dictionaries into `dicts`.
    pub(in crate::types) fn dictionary_sites(&self) -> HashSet<Range> {
        self.pending_dicts.iter().map(|(at, _, _)| *at).collect()
    }

    /// The dictionaries passed within `range`, each with where it is.
    pub(in crate::types) fn dictionaries_in(
        &self,
        range: Range,
    ) -> impl Iterator<Item = (Range, &Dict)> {
        let (start, end) = range;
        (self.pending_dicts.iter())
            .filter(move |(at, _, _)| at.0 >= start && at.1 <= end)
            .map(|(at, _, dict)| (*at, dict))
    }

    pub(crate) fn pending_foreign_diagnostics(&self) -> Vec<Diagnostic> {
        self.pending_foreigns
            .iter()
            .map(PendingForeign::diagnostic)
            .collect()
    }
}
