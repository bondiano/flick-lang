//! Sealed built-in impurity hierarchy `Alloc ⊆ State ⊆ IO` (`#2275`, `#2279`).
//!
//! `Alloc`, `State`, and `IO` are sealed services in `Prelude` that cannot be
//! user-`provide`d or masked out via `{-S | r}`. Row normalization absorbs
//! redundant lower levels (`{Alloc, State} ≡ {State}`, `{State, IO} ≡ {IO}`,
//! `{Alloc, IO} ≡ {IO}`), and row solving satisfies any level covered by a
//! higher level in the bound.

use crate::types::Elem;
use crate::types::lang::{self, Lang};
use crate::types::ty::{Norm, Row, Type};
use crate::types::unify::Store;

/// Sealed built-in impurity level forming the linear chain `Alloc ⊆ State ⊆ IO`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SealedEffect {
    Alloc,
    State,
    Io,
}

impl SealedEffect {
    /// Language item corresponding to this sealed service.
    pub const fn lang(self) -> Lang {
        match self {
            Self::Alloc => Lang::AllocEffect,
            Self::State => Lang::StateEffect,
            Self::Io => Lang::IoEffect,
        }
    }

    /// Canonical `Module.Name` service-row label, if the built-in module defines it.
    pub fn label(self) -> Option<&'static str> {
        lang::label(self.lang())
    }

    /// Singleton closed service row `{Prelude.Alloc}` / `{Prelude.State}` / `{Prelude.IO}`.
    pub fn row(self) -> Type {
        let item = lang::item(self.lang());
        let ty = Type::con(&item.module, &item.name);
        Type::Row(Row::closed(vec![(Elem::named(&item.label), ty)]))
    }

    /// Recognize a sealed service label from a row element.
    pub fn of_label(label: &Elem) -> Option<Self> {
        Self::of_name(label.name()?)
    }

    /// Recognize a sealed service from a canonical `Module.Name` label.
    pub fn of_name(name: &str) -> Option<Self> {
        [Self::Alloc, Self::State, Self::Io]
            .into_iter()
            .find(|&level| level.label() == Some(name))
    }

    /// Whether `module.name` is one of the sealed built-in services `Alloc`,
    /// `State`, or `IO`.
    pub fn is_sealed_service(module: &str, name: &str) -> bool {
        [Self::Alloc, Self::State, Self::Io]
            .into_iter()
            .any(|level| lang::is(level.lang(), module, name))
    }
}

/// Whether `label` names a sealed built-in effect (`Alloc`, `State`, or `IO`).
pub fn is_sealed_label(label: &Elem) -> bool {
    SealedEffect::of_label(label).is_some()
}

/// Whether `label` names a built-in runner-provided service (`Alloc`, `State`,
/// `IO`, `Async`, or one of `Host.Live`).
pub fn is_runner_service(label: &Elem) -> bool {
    is_sealed_label(label)
        || lang::label(Lang::Async) == label.name()
        || label.name().is_some_and(lang::is_host_service)
}

/// Highest sealed impurity level present directly in `norm`, if any.
pub fn max_sealed(norm: &Norm) -> Option<SealedEffect> {
    norm.entries
        .iter()
        .filter_map(|(label, _)| SealedEffect::of_label(label))
        .max()
}

/// Absorbs redundant lower sealed levels in a sorted row entry list:
/// `{Alloc, State} -> {State}`, `{State, IO} -> {IO}`, `{Alloc, IO} -> {IO}`.
pub fn absorb_sealed(entries: &mut Vec<(Elem, Type)>) {
    let Some(highest) = entries
        .iter()
        .filter_map(|(label, _)| SealedEffect::of_label(label))
        .max()
    else {
        return;
    };
    entries.retain(|(label, _)| SealedEffect::of_label(label).is_none_or(|lvl| lvl == highest));
}

/// Filters sealed built-in labels out of a `{-S | r}` omission list: sealed
/// effects cannot be masked away.
pub fn strip_sealed(gone: &[Elem]) -> Vec<Elem> {
    gone.iter()
        .filter(|label| !is_sealed_label(label))
        .cloned()
        .collect()
}

/// Whether `row` is statically closed and empty (ignoring internal `Elem::Live`).
pub fn is_empty_effect_row(store: &Store, row: &Type) -> bool {
    if matches!(store.resolve(row), Type::Error) {
        return false;
    }
    let norm = store.normalize(row);
    norm.tails.is_empty()
        && norm
            .entries
            .iter()
            .all(|(label, _)| matches!(label, Elem::Live))
}

/// Whether `row` definitely contains at least one non-`Live` effect entry or
/// rigid (non-meta) row variable, so it cannot instantiate to `none`.
pub fn definitely_non_empty(store: &Store, row: &Type) -> bool {
    let norm = store.normalize(row);
    if norm
        .entries
        .iter()
        .any(|(label, _)| !matches!(label, Elem::Live))
    {
        return true;
    }
    norm.tails
        .iter()
        .any(|tail| !matches!(tail, Type::Error) && super::solve::unknown_tail(tail).is_none())
}
