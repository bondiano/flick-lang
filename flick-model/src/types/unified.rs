//! Unified pure/empty-row stage and sealed `Alloc ⊆ State ⊆ IO` hierarchy
//! (`docs/formal/core.md` §6, `#2275` / ERGO-05).
//!
//! Mirrors `formal/Formal/UnifiedEffects/Rows.lean` so `flick-model` and Lean
//! share the exact same sub-effect, normalization, and non-maskability laws
//! before `#2279` transitions the compiler and default checker mode together.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::syntax::Path;
use crate::types::{Row, Stage};

/// Module where the sealed built-in impurity services live (`Prelude`).
pub const PRELUDE_MODULE: &str = "Prelude";

/// Sealed built-in impurity level forming the chain `Alloc ⊆ State ⊆ IO`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SealedEffect {
    Alloc,
    State,
    Io,
}

impl SealedEffect {
    /// Canonical `Path` of the sealed service in `Prelude`.
    #[must_use]
    pub fn path(self) -> Path {
        match self {
            Self::Alloc => Path::new(PRELUDE_MODULE, "Alloc"),
            Self::State => Path::new(PRELUDE_MODULE, "State"),
            Self::Io => Path::new(PRELUDE_MODULE, "IO"),
        }
    }

    /// Recognize a sealed impurity service path.
    #[must_use]
    pub fn from_path(path: &Path) -> Option<Self> {
        if &*path.module != PRELUDE_MODULE {
            return None;
        }
        match &*path.name {
            "Alloc" => Some(Self::Alloc),
            "State" => Some(Self::State),
            "IO" => Some(Self::Io),
            _ => None,
        }
    }

    /// Every sealed impurity level is `Detached` and `NoControl`.
    #[must_use]
    pub const fn is_detached_and_no_control(self) -> bool {
        true
    }
}

impl Row {
    /// Singleton `{Prelude.Alloc}` row.
    #[must_use]
    pub fn alloc() -> Row {
        Row::one(SealedEffect::Alloc.path())
    }

    /// Singleton `{Prelude.State}` row.
    #[must_use]
    pub fn state() -> Row {
        Row::one(SealedEffect::State.path())
    }

    /// Singleton `{Prelude.IO}` row.
    #[must_use]
    pub fn io() -> Row {
        Row::one(SealedEffect::Io.path())
    }

    /// Highest sealed impurity level present directly in this row, if any.
    #[must_use]
    pub fn sealed_level(&self) -> Option<SealedEffect> {
        self.elems.keys().filter_map(SealedEffect::from_path).max()
    }

    /// Normalize a service row under `Alloc ⊆ State ⊆ IO`:
    /// `{Alloc, State} -> {State}`, `{State, IO} -> {IO}`, `{Alloc, IO} -> {IO}`,
    /// and sealed names cannot be removed by `{-S | r}` masks.
    #[must_use]
    pub fn normalize_unified(&self) -> Row {
        let max_sealed = self.sealed_level();
        let mut out = Row::none();
        for (name, args) in &self.elems {
            if let Some(level) = SealedEffect::from_path(name) {
                if Some(level) == max_sealed {
                    out.elems.insert(name.clone(), Rc::from([]));
                }
            } else {
                out.elems.insert(name.clone(), args.clone());
            }
        }
        for v in &self.vars {
            let gone: BTreeSet<Path> = self
                .less_of(v)
                .filter(|p| SealedEffect::from_path(p).is_none())
                .cloned()
                .collect();
            out.add_var(v, &gone);
        }
        out
    }

    /// Row inclusion `self ⊆ other` under the unified `Alloc ⊆ State ⊆ IO` hierarchy.
    #[must_use]
    pub fn within_unified(&self, other: &Row) -> bool {
        let other_level = other.sealed_level();
        let elems_ok = self.elems.iter().all(|(name, args)| {
            if let Some(level) = SealedEffect::from_path(name) {
                other_level.is_some_and(|hi| level <= hi)
            } else {
                other.elems.get(name) == Some(args)
            }
        });
        let vars_ok = self.vars.iter().all(|v| {
            other.vars.contains(v)
                && self
                    .owed(v, other)
                    .all(|n| SealedEffect::from_path(n).is_some())
        });
        elems_ok && vars_ok
    }

    /// Remove a user-provided service `name` from a row. Sealed effects
    /// (`Alloc`, `State`, `IO`) cannot be removed by `provide` or `{-S | r}`.
    #[must_use]
    pub fn remove_unified(&self, name: &Path) -> Row {
        if SealedEffect::from_path(name).is_some() {
            return self.normalize_unified();
        }
        let mut out = self.normalize_unified();
        out.elems.remove(name);
        for v in &self.vars {
            out.less.insert((v.clone(), name.clone()));
        }
        out
    }
}

impl Stage {
    /// Unified rows `(r, e)` of a stage where `Stage::Pure` is identical to
    /// `Stage::Runtime(none, none)`.
    #[must_use]
    pub fn unified_rows(&self) -> (Row, Row) {
        match self {
            Stage::Pure => (Row::none(), Row::none()),
            Stage::Runtime(r, e) => (r.normalize_unified(), e.clone()),
        }
    }

    /// Whether a stage is pure under `#2275`: `Stage::Pure` OR
    /// `Stage::Runtime(none, none)`.
    #[must_use]
    pub fn is_pure_unified(&self) -> bool {
        let (r, e) = self.unified_rows();
        r.is_none() && e.is_none()
    }

    /// Stage subsumption `self ⊑ other` under `#2275` (`a ->{} b ≡ a -> b` and
    /// `Alloc ⊆ State ⊆ IO`).
    #[must_use]
    pub fn within_unified(&self, other: &Stage) -> bool {
        let (r1, e1) = self.unified_rows();
        let (r2, e2) = other.unified_rows();
        r1.within_unified(&r2) && e1.within(&e2)
    }

    /// Unified stage equivalence: `Stage::Pure` and `Stage::Runtime(none, none)`
    /// are equivalent, as are `{Alloc, State}` and `{State}`.
    #[must_use]
    pub fn equiv_unified(&self, other: &Stage) -> bool {
        self.within_unified(other) && other.within_unified(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::Var;

    #[test]
    fn empty_runtime_stage_equals_pure() {
        let empty_rt = Stage::Runtime(Row::none(), Row::none());
        assert!(Stage::Pure.is_pure_unified());
        assert!(empty_rt.is_pure_unified());
        assert!(Stage::Pure.equiv_unified(&empty_rt));
        assert!(empty_rt.within_unified(&Stage::Pure));
        assert!(Stage::Pure.within_unified(&empty_rt));
    }

    #[test]
    fn alloc_state_io_hierarchy_and_strictness() {
        let alloc = Row::alloc();
        let state = Row::state();
        let io = Row::io();

        assert!(alloc.within_unified(&state));
        assert!(state.within_unified(&io));
        assert!(alloc.within_unified(&io));

        assert!(!state.within_unified(&alloc));
        assert!(!io.within_unified(&state));
        assert!(!alloc.within_unified(&Row::none()));
        assert!(!state.within_unified(&Row::none()));
        assert!(!io.within_unified(&Row::none()));
    }

    #[test]
    fn sealed_union_normalization() {
        let alloc_state = Row::alloc().sum(&Row::state()).expect("sum");
        assert_eq!(alloc_state.normalize_unified(), Row::state());

        let state_io = Row::state().sum(&Row::io()).expect("sum");
        assert_eq!(state_io.normalize_unified(), Row::io());

        let all_three = alloc_state.sum(&Row::io()).expect("sum");
        assert_eq!(all_three.normalize_unified(), Row::io());
    }

    #[test]
    fn sealed_effects_cannot_be_removed_or_masked() {
        let log = Path::new("App", "Log");
        let combined = Row::state().sum(&Row::one(log.clone())).expect("sum");

        // User service can be provided/removed; sealed effects remain.
        assert_eq!(combined.remove_unified(&log), Row::state());
        assert_eq!(
            combined.remove_unified(&SealedEffect::State.path()),
            combined
        );
        assert_eq!(
            combined.remove_unified(&SealedEffect::Alloc.path()),
            combined
        );

        // Masks naming sealed effects are ignored by normalization.
        let mut masked = Row::none();
        masked.add_var(
            &Var::Named("r".into()),
            &BTreeSet::from([SealedEffect::Io.path(), log.clone()]),
        );
        let norm = masked.normalize_unified();
        assert_eq!(norm.less_of(&Var::Named("r".into())).count(), 1);
        assert!(norm.less.contains(&(Var::Named("r".into()), log)));
    }

    #[test]
    fn layer_succeed_ambient_row_preserves_purity_boundary() {
        let pure_layer_ri = Row::none();
        let state_layer_ri = Row::state();
        let io_layer_ri = Row::io();

        // All three satisfy Layer.succeed's `ri ⊆ IO` bound.
        assert!(pure_layer_ri.within_unified(&Row::io()));
        assert!(state_layer_ri.within_unified(&Row::io()));
        assert!(io_layer_ri.within_unified(&Row::io()));

        // Only pure layers can be provided in a pure stage; IO layers cannot enter State.
        assert!(pure_layer_ri.within_unified(&Row::none()));
        assert!(!state_layer_ri.within_unified(&Row::none()));
        assert!(!io_layer_ri.within_unified(&Row::none()));
        assert!(!io_layer_ri.within_unified(&Row::state()));
    }
}
