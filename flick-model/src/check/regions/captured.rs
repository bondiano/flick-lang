//! The private storage a value holds and its type does not show: the region of
//! a handle that a closure names, or that data keeps in a field.

use super::super::Checker;
use crate::subst::free_vars;
use crate::syntax::{Path, Term};
use crate::types::{Caps, Type, Var};

impl Checker<'_> {
    /// The regions whose private storage the code here can reach: of the
    /// blocks around it, and of each handle that a parameter gave it.
    fn storage_in_scope(&self) -> Vec<Type> {
        let local = Type::Con(Path::new("Prelude", "Local"));
        let mut regions: Vec<Type> = (self.local_blocks.iter())
            .map(|(region, _, _)| region.clone())
            .collect();
        for (_, scheme) in &self.locals {
            if let Type::App(head, _) = self.resolve(&scheme.body)
                && let Type::App(handle, region) = self.resolve(&head)
                && *handle == local
                && !regions.contains(&region)
            {
                regions.push((*region).clone());
            }
        }
        regions
    }

    /// The regions of the storage that `term` names.
    pub(in crate::check) fn captured_storage(&self, term: &Term) -> Caps {
        let mut captured = Caps::default();
        let scope = self.storage_in_scope();
        if scope.is_empty() {
            return captured;
        }
        for name in free_vars(term) {
            if let Some((_, scheme)) = self.locals.iter().rev().find(|(n, _)| *n == name) {
                let regions = self.free_regions(&scheme.body);
                for region in &scope {
                    if let Type::Var(v @ Var::Named(s)) = region
                        && regions.contains(s)
                    {
                        captured.atoms.insert(v.clone());
                    }
                }
            }
        }
        captured
    }

    /// `result`, made of `contents`, with the regions that these hold and it
    /// does not show.
    pub(in crate::check) fn retain_storage(&self, result: Type, contents: &[Type]) -> Type {
        let scope = self.storage_in_scope();
        if scope.is_empty() || !self.can_hide_storage(&result) {
            return result;
        }
        let visible = self.free_regions(&result);
        let mut captured = Caps::default();
        for t in contents {
            let reaches = self.free_regions(t);
            for region in &scope {
                if let Type::Var(v @ Var::Named(name)) = region
                    && reaches.contains(name)
                    && !visible.contains(name)
                {
                    captured.atoms.insert(v.clone());
                }
            }
        }
        Self::qualify_hidden(result, &[captured])
    }
}
