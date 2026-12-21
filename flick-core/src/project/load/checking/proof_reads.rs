//! Dependencies of a proof checked against run-local executable definitions.
//! Positive lemma/bundle reads also consume certificates that the in-memory
//! comparator cannot validate, so those proofs keep their fresh-check path.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::sync::Arc;

use super::{CachedIr, Checking, K, Loaded, builtin_modules_of, ir};

#[derive(Default)]
pub(super) struct ProofReads {
    items: BTreeMap<(ir::ProofLookup, String, String), Option<ir::Item>>,
    lemma_modules: BTreeMap<String, bool>,
    stages_by_class: bool,
    unsupported: bool,
}

impl ProofReads {
    pub(super) fn record(
        &mut self,
        kind: ir::ProofLookup,
        module: &str,
        name: &str,
        item: Option<&ir::Item>,
    ) {
        self.items
            .entry((kind, module.to_owned(), name.to_owned()))
            .or_insert_with(|| item.cloned());
    }

    pub(super) fn lemmas(&mut self, module: &str, proofs: Option<&[ir::Proven]>) {
        self.unsupported |= proofs.is_some_and(|certificates| !certificates.is_empty());
        self.lemma_modules
            .insert(module.to_owned(), proofs.is_some());
    }

    pub(super) fn valid(&self, checking: &Checking<'_>) -> bool {
        if self.unsupported || self.stages_by_class != checking.stages_by_class {
            return false;
        }
        let lowered = |name: &str| checking.lowered.get(*checking.by_name.get(name)?)?.as_ref();
        self.lemma_modules.iter().all(|(name, present)| {
            let current = lowered(name);
            current.is_some() == *present
                && current.is_none_or(|(_, _, proofs, _)| proofs.is_empty())
        }) && self.items.iter().all(|((kind, module, name), expected)| {
            let source = lowered(module)
                .map(|(ir, _, _, _)| ir.as_ref())
                .or_else(|| checking.precompiled.ir(module))
                .or_else(|| {
                    builtin_modules_of(checking.stages_by_class)
                        .iter()
                        .find(|ir| ir.name == *module)
                });
            source.and_then(|ir| kind.find(ir, module, name)) == expected.as_ref()
        })
    }

    pub(super) fn finish(self) -> Option<Arc<Self>> {
        (!self.unsupported).then(|| Arc::new(self))
    }
}

impl Checking<'_> {
    pub(super) fn proof_recorder(&self, loaded: &Loaded) -> Option<RefCell<ProofReads>> {
        self.can_reuse_proof(loaded).then(|| {
            RefCell::new(ProofReads {
                stages_by_class: self.stages_by_class,
                ..ProofReads::default()
            })
        })
    }

    pub(super) fn can_reuse_proof(&self, loaded: &Loaded) -> bool {
        if !self.proving {
            return false;
        }
        let Some(cache) = self.cache else {
            return false;
        };
        #[cfg(not(target_arch = "wasm32"))]
        if cache.proof_search.is_some() {
            return false;
        }
        #[cfg(feature = "native-project")]
        if cache.store.is_some() {
            return false;
        }
        #[cfg(all(target_arch = "wasm32", not(feature = "native-project")))]
        let _ = cache;
        self.cached_ir == CachedIr::Kept
            && self.lowers(loaded)
            && loaded.has_proofs()
            && loaded.expansion.is_none()
            && loaded.scope_of.is_none()
            && loaded.virtual_of.is_none()
            && !loaded
                .parse
                .tree
                .nodes()
                .any(|n| n.kind == K::InlineModuleDecl)
    }
}
