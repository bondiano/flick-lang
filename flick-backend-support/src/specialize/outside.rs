//! Specialization of one module by itself: what other modules define is asked
//! for by name, and the generic code it uses becomes instances of its own.

use std::collections::BTreeSet;

use flick_ir::{Item, Module, TypeDecl};

use super::classify::Classification;
use super::engine::{Specializer, run_with};
use super::index::{ProgramIndex, Tables};
use super::types::{DefKey, DefStreamSink, DictSpec, FallbackReason};
use super::work::WorkItem;
use super::{SpecializeConfig, SpecializeError, SpecializeStats};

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
    let fallbacks = Classification::of(&Tables::of(module))
        .fallbacks
        .into_iter();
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
    let index = ProgramIndex::beside(module, roots, outside);
    let config = SpecializeConfig {
        compute_layouts: false,
        ..config.clone()
    };
    run_with(index, None, roots, &config, Some(sink), None, None).map(|done| done.stats)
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
                self.index.outside().is_some()
            }
        }
    }
}
