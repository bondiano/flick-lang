//! Plain frontend facts that the JS component cannot derive by typechecking.

use std::collections::{HashMap, HashSet};

use flick_backend::{
    Abi, InputKind, JAVASCRIPT_SOURCE_PATHS, JavascriptEntry, JavascriptFile, JavascriptProjection,
    JavascriptSource, JavascriptSourcePaths, Projection,
};
use flick_core::build::{self, Backend, EntryFacts, Published, Settings};
use flick_core::iface::Interface;
use flick_core::project::Compilation;
use flick_core::{codegen, types};

use super::Prepared;

impl Prepared {
    pub(super) fn javascript_facts(
        &mut self,
        compilation: &Compilation,
        settings: &Settings<'_>,
        interfaces: &Published<'_>,
        entries: &[EntryFacts],
    ) {
        let builtin: HashSet<&str> = types::builtin_sources().iter().map(|(n, _)| *n).collect();
        let path = build::javascript_module_paths(compilation, settings.typescript);
        let rt = settings.backend == Backend::Rt;
        let own: HashMap<&str, _> = (compilation.modules.iter())
            .map(|module| (module.name.as_str(), module))
            .collect();
        let builtin_interfaces: HashMap<&str, &Interface> = (types::builtins_of(rt).iter())
            .map(|interface| (interface.module.as_str(), interface))
            .collect();
        for meta in self.request.modules.clone() {
            let of_builtin = || {
                builtin_interfaces
                    .get(&*meta.name)
                    .map(|i| i.runtime_values())
            };
            let Some(exports) = interfaces.runtime_values(&meta.name).or_else(of_builtin) else {
                continue;
            };
            let mut physical = vec![meta.name.clone()];
            if let Some(module) = own.get(meta.name.as_str()) {
                physical.extend(
                    module
                        .ir
                        .facts()
                        .initialization
                        .prefixes
                        .iter()
                        .map(|p| codegen::prefix_key(&meta.name, p.before)),
                );
            }
            let facts = JavascriptProjection {
                builtin: builtin.contains(meta.name.as_str()),
                exports,
                entries: entries
                    .iter()
                    .filter(|entry| {
                        self.request
                            .entries
                            .iter()
                            .any(|e| e.name == entry.name && e.symbol.module == meta.name)
                    })
                    .map(|e| JavascriptEntry {
                        name: e.name.clone(),
                        module: e.defining.clone(),
                        pure: e.pure,
                        host: e.host.clone(),
                    })
                    .collect(),
                files: physical
                    .into_iter()
                    .map(|module| JavascriptFile {
                        output: path(&module),
                        module,
                    })
                    .collect(),
            };
            let mut bytes = Vec::new();
            ciborium::into_writer(&facts, &mut bytes).expect("plain JS facts");
            let input = self.input(
                format!("javascript/{}", meta.name),
                InputKind::TargetFacts,
                bytes,
            );
            self.request.projections.push(Projection {
                module: meta.name,
                schema: Abi {
                    name: "flick.javascript".into(),
                    version: "0.2.0".into(),
                },
                input,
            });
        }
        let source = |&file| match build::javascript_source_from_output(settings, file) {
            Ok(path) => JavascriptSource::FromOutput(path),
            Err(name) => JavascriptSource::Named(name),
        };
        let paths = JavascriptSourcePaths {
            paths: self.files.iter().map(source).collect(),
        };
        let mut bytes = Vec::new();
        ciborium::into_writer(&paths, &mut bytes).expect("plain JS source paths");
        self.input(
            JAVASCRIPT_SOURCE_PATHS.to_owned(),
            InputKind::TargetFacts,
            bytes,
        );
    }
}
