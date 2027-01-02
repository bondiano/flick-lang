//! The image made of the definitions that the program uses.

use std::borrow::Cow;
use std::collections::{BTreeSet, HashSet};

use flick_core::iface::Interface;
use flick_core::ir::memory::{Name, Program};
use flick_core::parallel::parallel;
use flick_vm::image::{ImageError, ImageParts, interface_part, program_part};

use super::kept::interface_text;
use super::{Build, Reached, Request};
use crate::static_areas;

impl Build<'_, '_> {
    pub(super) fn link(
        &self,
        request: Request<'_>,
        reached: &Reached,
    ) -> Result<Vec<u8>, ImageError> {
        let mut globals = HashSet::new();
        let mut modules: BTreeSet<&str> = self.own.keys().copied().collect();
        let mut constructs = BTreeSet::new();
        for (module, part, i) in self.reached(reached) {
            let definition = &part.kept.definitions[i];
            globals.extend(definition.names.iter().map(|name| (module, name.as_str())));
            modules.insert(module);
            constructs.insert(module);
            constructs.extend(definition.constructs.iter().map(String::as_str));
        }
        let mut sole_tags: Vec<String> = (constructs.iter())
            .filter_map(|module| self.parts.get(*module))
            .flat_map(|part| part.kept.sole_tags.iter().cloned())
            .collect();
        sole_tags.sort_unstable();
        let first = Program {
            sole_tags,
            ..Program::default()
        };
        let mut program = program_part(&first)?;
        for (_, part, i) in self.reached(reached) {
            program.extend_from_slice(part.program(i));
        }
        let areas = static_areas::declared(&self.compilation.modules);
        let static_areas = areas
            .filter(|((module, name), _)| globals.contains(&(module.as_str(), name.as_str())))
            .map(|((module, name), bytes)| (Name::new(&module, &name), bytes))
            .collect();
        ImageParts {
            entry: request.entry,
            root_layer: self.root.clone(),
            modules: modules.iter().map(|&name| name.to_owned()).collect(),
            interfaces: self.interfaces(&modules)?,
            program,
            static_areas,
            vm_plugins: request.vm_plugins,
        }
        .encode()
    }

    /// The records of `modules`, one after another; those of the library are
    /// empty.
    fn interfaces(&self, modules: &BTreeSet<&str>) -> Result<Vec<u8>, ImageError> {
        let modules: Vec<&str> = modules.iter().copied().collect();
        let all: Vec<usize> = (0..modules.len()).collect();
        let records = parallel(&all, |i| {
            let Some(&own) = self.own.get(modules[i]) else {
                let empty = Interface {
                    module: modules[i].to_owned(),
                    ..Interface::default()
                };
                return interface_part(&empty).map(Cow::Owned);
            };
            let interface = &self.compilation.modules[own].interface;
            let text = interface_text(&self.compilation.modules[own]);
            let Some((packs, text)) = self.packs.zip(text) else {
                return interface_part(interface).map(Cow::Owned);
            };
            let key = self.keys.of("interface", text);
            if let Some(kept) = packs.loaded(modules[i], &key) {
                packs.keep_for(modules[i], &key, None);
                return Ok(Cow::Borrowed(kept));
            }
            let made = interface_part(interface)?;
            packs.keep_for(modules[i], &key, Some(made.clone()));
            Ok(Cow::Owned(made))
        });
        records.into_iter().try_fold(Vec::new(), |mut all, record| {
            all.extend_from_slice(&record?);
            Ok(all)
        })
    }
}
