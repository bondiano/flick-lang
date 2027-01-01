//! Specialization of one module by itself: what other modules define is asked
//! for by name, and the generic code it uses becomes instances of its own.

use std::collections::BTreeSet;

use flick_ir::{Item, Module, TypeDecl};

use super::classify::{ItemEntry, ProgramIndex, classify_program, entry, reason_of_type};
use super::engine::{Specializer, run_with};
use super::types::{DefKey, DefStreamSink, DictSpec, FallbackReason};
use super::work::WorkItem;
use super::{SpecializeConfig, SpecializeError, SpecializeStats};
use crate::reach;

/// What the modules beside the one that is specialized define.
pub trait Definitions {
    /// The item `name` of `module`. That of a function without type parameters
    /// and dictionaries may lack its code, which nobody copies.
    fn item(&self, module: &str, name: &str) -> Option<&Item>;
    fn type_decl(&self, module: &str, name: &str) -> Option<&TypeDecl>;
    /// Whether [`growing`] has the name.
    fn grows(&self, module: &str, name: &str) -> bool;
}

/// The functions of `module` that call themselves for ever larger types. Modules
/// do not import each other in a circle, so no other one takes part in it.
pub fn growing(module: &Module) -> BTreeSet<String> {
    let names = module.items.iter().flat_map(reach::defined);
    let names: Vec<DefKey> = names.map(|name| (module.name.clone(), name)).collect();
    let index = ProgramIndex::build_refs(&[module], &names);
    let fallbacks = classify_program(&index).fallbacks.into_iter();
    fallbacks
        .filter(|(_, reason)| *reason == FallbackReason::PolymorphicRecursion)
        .map(|((_, name), _)| name)
        .collect()
}

/// Specializes what `roots` reach in `module` among the definitions of
/// `outside` and gives `sink` its functions and the instances their code needs,
/// which belong to it whatever module defines the generic code. Byte layouts,
/// which need the whole program, are not computed.
pub fn specialize_module(
    module: &Module,
    roots: &[DefKey],
    outside: &dyn Definitions,
    config: &SpecializeConfig,
    sink: &mut DefStreamSink<'_>,
) -> Result<SpecializeStats, SpecializeError> {
    let mut index = ProgramIndex::build_refs(&[module], roots);
    index.outside = Some(outside);
    let config = SpecializeConfig {
        compute_layouts: false,
        ..config.clone()
    };
    run_with(index, None, roots, &config, Some(sink), None, None).map(|done| done.stats)
}

impl<'p> ProgramIndex<'p> {
    pub(crate) fn item(&self, def: &DefKey) -> Option<ItemEntry<'p>> {
        (self.items.get(def).copied()).or_else(|| Some(entry(self.outside?.item(&def.0, &def.1)?)))
    }

    pub(crate) fn type_decl(&self, name: &DefKey) -> Option<&'p TypeDecl> {
        (self.type_decls.get(name).copied()).or_else(|| self.outside?.type_decl(&name.0, &name.1))
    }

    /// Whether `def` belongs to another module than the one that is specialized.
    pub(crate) fn is_outside(&self, def: &DefKey) -> bool {
        self.outside.is_some() && !self.items.contains_key(def)
    }
}

impl Specializer<'_> {
    /// Whether the code of `item` is not of the module that is specialized, or
    /// stays as it is: generic code does.
    pub(crate) fn belongs_elsewhere(&self, item: &WorkItem) -> bool {
        match item {
            WorkItem::SpecializedValue {
                def,
                type_args,
                dict_specs,
                ..
            } => {
                self.index.is_outside(def)
                    && type_args.is_empty()
                    && dict_specs.iter().all(|d| matches!(d, DictSpec::Runtime))
            }
            WorkItem::DirectMethod { .. } => false,
            WorkItem::FallbackValue { .. } | WorkItem::RuntimeInstance { .. } => {
                self.index.outside.is_some()
            }
        }
    }

    /// Why `def` is compiled once for all types.
    pub(crate) fn fallback_reason(&self, def: &DefKey) -> Option<FallbackReason> {
        if !self.index.is_outside(def) {
            return self.classification.fallback_reason(def);
        }
        let reason = reason_of_type(self.index.item(def)?, &self.index);
        reason.or_else(|| {
            let grows = self.index.outside?.grows(&def.0, &def.1);
            grows.then_some(FallbackReason::PolymorphicRecursion)
        })
    }
}
