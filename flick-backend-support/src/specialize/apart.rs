//! Definitions specialized each on its own, with a note of what each asked of
//! the modules of its program. So a build can keep those for which the
//! answers stay the same.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

pub use super::index::{Asked, Head, ModuleIndex, Modules};

use super::engine::Specializer;
use super::index::{ItemEntry, ProgramIndex};
use super::types::{
    DefKey, DictSpec, InstanceKey, METHOD_MARK, SpecializedDef, StreamSymbolIndex, SymbolId,
    mangle_key,
};
use super::work::WorkItem;
use super::{SpecializeConfig, SpecializeError};
use crate::ownership::COPY_MARK;

/// Whether `name` is that of a copy for certain types or instances.
pub fn is_copy(name: &str) -> bool {
    name.contains(COPY_MARK) || name.contains(METHOD_MARK)
}

/// A definition to specialize, for certain types and instances.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Work(WorkItem);

/// What [`Work::specialize`] makes.
pub struct Specialized {
    /// `None` when the program has no such definition.
    pub definition: Option<SpecializedDef>,
    /// The copies that its code names.
    pub copies: Vec<Work>,
    pub symbols: StreamSymbolIndex,
    pub asked: BTreeSet<Asked>,
}

impl Work {
    /// The work that gives the definition `name` of `module` itself, or `None`
    /// when a program has that as its source does.
    pub fn plain<'p>(modules: &'p Modules<'p>, module: &str, name: &str) -> Option<Self> {
        let index = ProgramIndex::by_module(modules);
        let def = (module.to_owned(), name.to_owned());
        let Some(ItemEntry::Value {
            type_params, dicts, ..
        }) = index.item(&def)
        else {
            return None;
        };
        if !type_params.is_empty() || index.fallback_reason(&def).is_some() {
            return None;
        }
        let dict_specs = vec![DictSpec::Runtime; dicts.len()];
        let key = InstanceKey::Value {
            def: def.clone(),
            type_args: Vec::new(),
            dict_specs: dict_specs.clone(),
        };
        Some(Self(WorkItem::SpecializedValue {
            symbol: mangle_key(&key),
            def,
            type_args: Vec::new(),
            dict_specs,
        }))
    }

    /// The module of the definition, and its name there.
    pub fn name(&self) -> DefKey {
        let (symbol, module) = self.symbol();
        let name = symbol.0.strip_prefix(module);
        let name = name.and_then(|name| name.strip_prefix('.'));
        (module.to_owned(), name.unwrap_or(&symbol.0).to_owned())
    }

    fn symbol(&self) -> (&SymbolId, &str) {
        match &self.0 {
            WorkItem::SpecializedValue { symbol, def, .. }
            | WorkItem::FallbackValue { symbol, def, .. }
            | WorkItem::RuntimeInstance { symbol, def } => (symbol, &def.0),
            WorkItem::DirectMethod { symbol, req } => (symbol, &req.instance.0),
        }
    }

    /// Whether the definition is another one than that of its source.
    fn is_copy(&self) -> bool {
        match &self.0 {
            WorkItem::SpecializedValue {
                type_args,
                dict_specs,
                ..
            } => {
                let known = |spec: &DictSpec| matches!(spec, DictSpec::Known(_));
                !type_args.is_empty() || dict_specs.iter().any(known)
            }
            WorkItem::DirectMethod { .. } => true,
            WorkItem::FallbackValue { .. } | WorkItem::RuntimeInstance { .. } => false,
        }
    }

    /// Specializes the definition with what `modules` tell.
    ///
    /// # Errors
    ///
    /// Returns why the program cannot have it, as when it asks for too many copies.
    pub fn specialize<'p>(
        self,
        modules: &'p Modules<'p>,
        config: &SpecializeConfig,
    ) -> Result<Specialized, SpecializeError> {
        let mut specializer = Specializer::new(ProgramIndex::by_module(modules), config);
        let definition = specializer.process(self.0)?;
        let mut copies = Vec::new();
        while let Some(item) = specializer.pending.pop() {
            copies.extend(Some(Self(item)).filter(Self::is_copy));
        }
        Ok(Specialized {
            definition,
            copies,
            symbols: specializer.stream_index,
            asked: specializer.index.into_asked(),
        })
    }
}
