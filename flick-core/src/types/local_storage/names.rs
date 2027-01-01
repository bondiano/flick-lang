//! The region names of local state in the typing tables and in local schemes.
//!
//! A typing table names a region once the declaration's constraints settle:
//! the region of a local helper without a signature is still unknown where
//! the helper ends, and only its later calls solve it. A helper whose region
//! is quantified supplies it under the name of its scheme's variable, so a
//! local scheme names a region of local state as no other local scheme of
//! the declaration has: a helper inside another binds its region inside the
//! other's, and the IR tells the two apart by name.

use std::cmp::Reverse;
use std::mem;

use flick_ir::StorageOwner;

use super::state_region;
use crate::types::lang::Lang;
use crate::types::ty::Type;
use crate::types::typing::Range;
use crate::types::{Checker, ItemCx};

/// A typing table entry that names a local-state region.
pub(in crate::types) enum RegionName {
    /// The owner of the storage access or spread at the range.
    Owner(Type),
    /// The function at the range supplies the first of `regions` that is
    /// neither a borrow's, one of the `enclosing` blocks' nor that of a
    /// helper around it.
    Helper {
        regions: Vec<Type>,
        enclosing: Vec<Type>,
    },
}

/// Calls `f` on each region of local state in `ty`: that of a `Local s R`
/// and that of a `mut s` element.
pub(super) fn each_storage_region(ty: &Type, f: &mut dyn FnMut(&Type)) {
    ty.visit(&mut |t| {
        if let Type::App { head, .. } = t
            && let Type::App {
                head: local,
                arg: region,
            } = head.as_ref()
            && local.is_lang(Lang::LocalStorage)
        {
            f(region);
        } else if let Some(region) = state_region(t) {
            f(region);
        }
    });
}

impl Checker<'_> {
    /// Ends a fresh context: names the regions its declaration left to
    /// name, then restores `outer`.
    pub(in crate::types) fn leave_cx(&mut self, outer: ItemCx) {
        self.settle_region_names();
        self.cx = outer;
    }

    pub(in crate::types) fn settle_region_names(&mut self) {
        let mut helpers = Vec::new();
        for (at, entry) in mem::take(&mut self.cx.region_names) {
            match entry {
                RegionName::Owner(region) => {
                    let owner = StorageOwner::Local(self.storage_region_name(&region));
                    if let Some(spread) = self.typing.storage_spreads.get_mut(&at) {
                        spread.owner = owner;
                    } else {
                        self.typing.storage_accesses.insert(at, owner);
                    }
                }
                RegionName::Helper { regions, enclosing } => {
                    helpers.push((at, regions, enclosing));
                }
            }
        }
        // the outer helper first, as a helper inside it that uses its
        // region is no helper of its own
        helpers.sort_by_key(|&((start, end), ..)| (start, Reverse(end)));
        let mut supplied: Vec<(Range, Type)> = Vec::new();
        for (at, regions, enclosing) in helpers {
            let around = (supplied.iter())
                .filter(|((start, end), _)| *start <= at.0 && at.1 <= *end)
                .map(|(_, region)| region.clone());
            let enclosing: Vec<Type> = (enclosing.iter())
                .map(|b| self.store.resolve(b))
                .chain(around)
                .collect();
            let region = regions.iter().map(|r| self.store.resolve(r)).find(|r| {
                !matches!(r, Type::Skolem(id) if self.typing.borrow_regions.contains_key(id))
                    && !enclosing.contains(r)
            });
            if let Some(region) = region {
                let name = self.storage_region_name(&region);
                self.typing.storage_helpers.insert(at, name);
                supplied.push((at, region));
            }
        }
    }

    /// Names for the variables `metas` of `ty` that a binding quantifies, in
    /// order. A region of local state takes a name that no local scheme of
    /// the declaration has given a region yet.
    pub(in crate::types) fn binder_names(&mut self, ty: &Type, metas: &[u32]) -> Vec<String> {
        let mut regions = Vec::new();
        each_storage_region(ty, &mut |r| regions.extend(r.inference_meta_root()));
        let mut names = self.free_names(ty);
        let mut out = Vec::with_capacity(metas.len());
        for m in metas {
            let region = regions.contains(m);
            let taken = &self.cx.region_binders;
            let name = (names.by_ref())
                .find(|n| !region || !taken.contains(n))
                .expect("names are endless");
            if region {
                self.cx.region_binders.push(name.clone());
            }
            out.push(name);
        }
        out
    }

    /// Takes the names of the regions of local state a written local scheme
    /// quantifies, so that no scheme inferred later gives a region one.
    pub(in crate::types) fn note_region_binders(&mut self, scheme: &Type) {
        if let Type::Forall { vars, .. } = scheme {
            let binders = &mut self.cx.region_binders;
            each_storage_region(scheme, &mut |r| {
                if let Type::Var(name) = r
                    && vars.iter().any(|v| v.name == *name)
                    && !binders.contains(name)
                {
                    binders.push(name.clone());
                }
            });
        }
    }
}
