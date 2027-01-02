//! Definitions specialized for the types and instances they are used with,
//! one at a time.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Mutex, PoisonError};

use flick_backend_support::specialize::SpecializeConfig;
use flick_backend_support::specialize::apart::{Modules, Work};
use flick_ir::{FileId, Item, Span};

use super::{Part, Read};
use crate::ir::memory::Name;
use crate::opt::perceus::source::lower_error::unsupported;
use crate::opt::perceus::source::{LowerError, specialize_bridge, vm_specialize_config};

pub(super) struct Copies<'a> {
    modules: &'a Modules<'a>,
    config: SpecializeConfig,
    /// The work that gives each copy that was asked for.
    expected: Mutex<HashMap<Name, Work>>,
}

/// What a definition is lowered from in place of its source.
pub(super) struct Own {
    /// `None` when the source is taken as it is.
    pub item: Option<Item>,
    /// The definition of the source.
    pub source: Name,
    /// The work that gives the copies it may ask for.
    pub copies: BTreeMap<Name, Work>,
    pub reads: BTreeSet<Read>,
}

impl Own {
    /// `name` as its source has it.
    pub(super) fn of_source(name: &Name) -> Self {
        Self {
            item: None,
            source: name.clone(),
            copies: BTreeMap::new(),
            reads: BTreeSet::new(),
        }
    }
}

impl<'a> Copies<'a> {
    pub(super) fn new(modules: &'a Modules<'a>) -> Self {
        Self {
            modules,
            config: vm_specialize_config(),
            expected: Mutex::default(),
        }
    }

    pub(super) fn expect(&self, name: &Name, work: Work) {
        let mut expected = (self.expected.lock()).unwrap_or_else(PoisonError::into_inner);
        expected.insert(name.clone(), work);
    }

    /// What `name` is lowered from.
    pub(super) fn own(&self, name: &Name) -> Result<Own, LowerError> {
        let (work, made) = {
            let expected = (self.expected.lock()).unwrap_or_else(PoisonError::into_inner);
            (expected.get(name).cloned(), expected.len())
        };
        let too_many = |why: String| {
            let nowhere = Span::new(FileId::new(0), 0, 0);
            unsupported(why, nowhere)
        };
        if made > self.config.max_instances {
            return Err(too_many(format!("more than {made} copies of functions")));
        }
        let plain = || Work::plain(self.modules, &name.module, &name.name);
        let Some(work) = work.or_else(plain) else {
            return Ok(Own::of_source(name));
        };
        let made = (work.specialize(self.modules, &self.config))
            .map_err(|error| too_many(error.to_string()))?;
        let Some(definition) = made.definition else {
            return Ok(Own::of_source(name));
        };
        let source = if definition.direct_method.is_some() {
            format!("instance {}", definition.source.1)
        } else {
            definition.source.1.clone()
        };
        let copies = made.copies.into_iter().map(|work| {
            let (module, name) = work.name();
            (Name::new(&module, &name), work)
        });
        let reads = made.asked.into_iter().map(|asked| Read {
            module: asked.module,
            name: asked.name,
            of: if asked.code { Part::Code } else { Part::Head },
        });
        Ok(Own {
            item: Some(specialize_bridge::item_of(
                &definition,
                &name.name,
                made.symbols,
            )),
            source: Name::new(&name.module, &source),
            copies: copies.collect(),
            reads: reads.collect(),
        })
    }
}
