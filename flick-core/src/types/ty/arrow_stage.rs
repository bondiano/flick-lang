//! Calling-convention stage metadata carried on canonical pure [`super::Type::Fun`]
//! arrows (`effects: None`) whose runtime ABI is [`super::Stage::Runtime`] (`#2350`).
//!
//! Transparent to type equality and hashing (like [`super::ParamName`]), so every
//! solved pure arrow holds one canonical form (`effects: None`) and compares
//! structurally equal regardless of its calling convention.

use std::hash::{Hash, Hasher};

use serde::{Deserialize, Serialize};

use super::{Effects, ParamName, Stage, Type};

/// Calling-convention stage of a [`Type::Fun`] arrow when `effects` is `None`.
#[derive(Debug, Clone, Copy, Default, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ArrowStage {
    /// Ordinary pure calling convention (`Stage::Pure`).
    #[default]
    Pure,
    /// Runtime calling convention (`Stage::Runtime`) for an arrow whose rows are
    /// closed and empty (e.g., a service operation or an empty-row instantiation
    /// of a row-polymorphic arrow).
    Runtime,
    /// Widened from a pure arrow (`->`) whose rows solved closed-empty before
    /// `settle_widened` ran; settles to [`Self::Pure`] or [`Self::Runtime`] once
    /// `forced_runtime` and `@pure_impl` dispatch are resolved.
    #[serde(skip)]
    Widened(u32),
}

impl ArrowStage {
    pub fn is_pure(self) -> bool {
        matches!(self, Self::Pure)
    }

    #[allow(clippy::trivially_copy_pass_by_ref)]
    pub(super) fn is_pure_ref(&self) -> bool {
        self.is_pure()
    }

    pub fn is_runtime(self) -> bool {
        matches!(self, Self::Runtime)
    }

    pub fn widened_id(self) -> Option<u32> {
        match self {
            Self::Widened(id) => Some(id),
            Self::Pure | Self::Runtime => None,
        }
    }

    /// Exact variant equality for stage-sensitive checks (`plan_lift`).
    pub fn exact_eq(self, other: Self) -> bool {
        match (self, other) {
            (Self::Pure, Self::Pure) | (Self::Runtime, Self::Runtime) => true,
            (Self::Widened(a), Self::Widened(b)) => a == b,
            _ => false,
        }
    }

    /// Materializes empty runtime `Effects` when a canonical pure arrow still
    /// runs under the runtime calling convention (or carries a pending widening
    /// tag during inference).
    pub(in crate::types) fn empty_runtime_effects(self) -> Option<Box<Effects>> {
        match self {
            Self::Pure => None,
            Self::Runtime => Some(Box::new(Effects::new(Type::empty_row(), Type::empty_row()))),
            Self::Widened(id) => Some(Box::new(Effects {
                widened_from_pure: Some(id),
                ..Effects::new(Type::empty_row(), Type::empty_row())
            })),
        }
    }
}

impl PartialEq for ArrowStage {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for ArrowStage {}

impl Hash for ArrowStage {
    fn hash<H: Hasher>(&self, _state: &mut H) {}
}

/// Calling-convention stage of a [`Type::Fun`] arrow from its `effects` and `stage`.
pub fn fun_stage(effects: Option<&Effects>, stage: ArrowStage) -> Stage {
    match (effects, stage) {
        (Some(e), _) => e.stage(),
        (None, ArrowStage::Pure) => Stage::Pure,
        (None, ArrowStage::Runtime | ArrowStage::Widened(_)) => Stage::Runtime,
    }
}

/// Whether `row` is structurally a closed empty row `{}` (no entries, no tail).
pub(in crate::types) fn is_empty_closed_row(row: &Type) -> bool {
    matches!(row, Type::Row(r) if r.entries.is_empty() && r.tail.is_none())
}

fn row_has_written(row: &Type) -> bool {
    matches!(row, Type::Row(r) if r.written.0.is_some())
}

fn effects_has_written(e: &Effects) -> bool {
    e.written.0.is_some() || row_has_written(&e.services) || row_has_written(&e.errors)
}

/// Canonicalizes a `Type::Fun` arrow whose `effects` are closed-empty, non-sync,
/// non-direct, and carry no `provides` row into `effects: None` with the
/// corresponding [`ArrowStage`], preserving `Some(effects)` while active
/// source-edit `Written` spans are still needed for in-module quick fixes.
pub(in crate::types) fn canonicalize_fun_effects(
    effects: Option<Box<Effects>>,
    stage: ArrowStage,
) -> (Option<Box<Effects>>, ArrowStage) {
    match effects {
        Some(e) if effects_has_written(&e) => (Some(e), stage),
        other => canonicalize_fun_effects_strict(other, stage),
    }
}

/// Like [`canonicalize_fun_effects`], unconditionally canonicalizing closed-empty
/// non-sync, non-direct, `provides: None` effects even if they carry `Written`
/// source-edit provenance (used at declaration/export settlement).
pub(in crate::types) fn canonicalize_fun_effects_strict(
    effects: Option<Box<Effects>>,
    stage: ArrowStage,
) -> (Option<Box<Effects>>, ArrowStage) {
    match effects {
        None => (None, stage),
        Some(e)
            if !e.sync
                && !e.direct
                && e.provides.is_none()
                && is_empty_closed_row(&e.services)
                && is_empty_closed_row(&e.errors) =>
        {
            let settled = match e.widened_from_pure {
                Some(id) => ArrowStage::Widened(id),
                None => ArrowStage::Runtime,
            };
            (None, settled)
        }
        Some(e) => (Some(e), ArrowStage::Pure),
    }
}

impl Type {
    pub fn pure_fun(param: Type, result: Type) -> Type {
        Type::Fun {
            param_name: ParamName::none(),
            param: Box::new(param),
            effects: None,
            stage: ArrowStage::Pure,
            result: Box::new(result),
        }
    }

    pub fn fun(param: Type, effects: Option<Box<Effects>>, result: Type) -> Type {
        let (effects, stage) = canonicalize_fun_effects(effects, ArrowStage::Pure);
        Type::Fun {
            param_name: ParamName::none(),
            param: Box::new(param),
            effects,
            stage,
            result: Box::new(result),
        }
    }
}
