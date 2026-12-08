//! Per-module cache of zero-argument nominal types already proven
//! unconditionally `Dup` or `Discard`.

use std::collections::HashSet;

use super::super::Dict;
use super::super::solve::Outcome;
use crate::types::Checker;
use crate::types::lang::{self, Lang};
use crate::types::ty::Type;

impl Checker<'_> {
    pub(super) fn has_cached_unconditional(&self, class: Lang, module: &str, name: &str) -> bool {
        let cache = if class == Lang::Dup {
            &self.classes.unconditional_dup
        } else {
            &self.classes.unconditional_discard
        };
        cache.get(module).is_some_and(|names| names.contains(name))
    }

    pub(super) fn insert_cached_unconditional(&mut self, class: Lang, module: &str, name: &str) {
        let cache = if class == Lang::Dup {
            &mut self.classes.unconditional_dup
        } else {
            &mut self.classes.unconditional_discard
        };
        if let Some(names) = cache.get_mut(module) {
            names.insert(name.to_owned());
        } else {
            let mut names = HashSet::new();
            names.insert(name.to_owned());
            cache.insert(module.to_owned(), names);
        }
    }

    /// True when `ty` is already cached as unconditionally having `class`
    /// (`Dup` or `Discard`) with empty givens, without allocating or cloning.
    pub(in crate::types) fn is_cached_unconditional_ownership(
        &self,
        ty: &Type,
        class: Lang,
    ) -> bool {
        if lang::module_of(class).is_none() {
            return true;
        }
        match ty {
            Type::Con { module, name } => self.has_cached_unconditional(class, module, name),
            Type::Fun { .. }
            | Type::Symbol(_)
            | Type::Index(_)
            | Type::Union(..)
            | Type::Without { .. } => true,
            _ => false,
        }
    }

    /// True when `ty` unconditionally has `class` (`Dup` or `Discard`) under
    /// empty givens and no unresolved metas, populating the nominal cache on
    /// first check so repeated projections and uses stay O(1).
    pub(in crate::types) fn is_unconditionally_permitted(
        &mut self,
        ty: &Type,
        class: Lang,
    ) -> bool {
        if self.is_cached_unconditional_ownership(ty, class) {
            return true;
        }
        let resolved = self.resolve_no_alias(ty, 0);
        match &resolved {
            Type::Con { module, name } => {
                if self.has_cached_unconditional(class, module, name) {
                    return true;
                }
                matches!(
                    self.check_ownership(&resolved, &[], class, &mut Vec::new(), 0),
                    Outcome::Solved(Dict::Primitive { .. })
                )
            }
            Type::Fun { .. }
            | Type::Symbol(_)
            | Type::Index(_)
            | Type::Union(..)
            | Type::Without { .. } => true,
            _ => false,
        }
    }
}
