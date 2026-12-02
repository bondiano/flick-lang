//! Plain frontend facts that the JS component cannot derive by typechecking.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::PathBuf;

use flick_backend::{
    Abi, InputKind, JAVASCRIPT_SOURCE_PATHS, JavascriptEntry, JavascriptFile, JavascriptProjection,
    JavascriptSourcePaths, Projection,
};
use flick_core::build::{self, Backend, EntryFacts, Settings};
use flick_core::iface::{Interface, Namespace};
use flick_core::project::Compilation;
use flick_core::source::FileId;
use flick_core::{codegen, types};

use super::Prepared;

/// The source paths of the program's files, one table for each directory a
/// source map is written to: a path depends only on that directory, so the
/// files written to one directory share their table.
#[derive(Default)]
struct SourcePaths {
    tables: Vec<Vec<String>>,
    of_dir: HashMap<PathBuf, u32>,
}

impl SourcePaths {
    /// The index of the table of the source map of `output`.
    fn table(&mut self, settings: &Settings<'_>, files: &[FileId], output: &str) -> u32 {
        let dir = build::javascript_map_dir(settings, output);
        if let Some(&index) = self.of_dir.get(&dir) {
            return index;
        }
        let index = u32::try_from(self.tables.len()).expect("source map directories fit u32");
        (self.tables).push(
            (files.iter())
                .map(|&file| build::javascript_source_path_in(settings, &dir, file))
                .collect(),
        );
        self.of_dir.insert(dir, index);
        index
    }
}

impl Prepared {
    pub(super) fn javascript_facts(
        &mut self,
        compilation: &Compilation,
        settings: &Settings<'_>,
        interfaces: &BTreeMap<&str, Interface>,
        entries: &[EntryFacts],
    ) {
        let builtin_names: Vec<_> = types::builtin_sources()
            .iter()
            .map(|(name, _)| *name)
            .collect();
        let builtin: HashSet<&str> = builtin_names.iter().copied().collect();
        let rt = settings.backend == Backend::Rt;
        let own: HashMap<&str, _> = (compilation.modules.iter())
            .map(|module| (module.name.as_str(), module))
            .collect();
        let builtin_interfaces: HashMap<&str, &Interface> = (types::builtins_of(rt).iter())
            .map(|interface| (interface.module.as_str(), interface))
            .collect();
        let files = self.files.clone();
        let mut paths = SourcePaths::default();
        for meta in self.request.modules.clone() {
            let interface = interfaces
                .get(meta.name.as_str())
                .or_else(|| builtin_interfaces.get(meta.name.as_str()).copied());
            let Some(interface) = interface else {
                continue;
            };
            let mut physical = vec![meta.name.clone()];
            if let Some(module) = own.get(meta.name.as_str()) {
                physical.extend(
                    module
                        .ir
                        .initialization
                        .prefixes
                        .iter()
                        .map(|p| codegen::prefix_key(&meta.name, p.before)),
                );
            }
            let facts = JavascriptProjection {
                builtin: builtin.contains(meta.name.as_str()),
                exports: interface
                    .exports
                    .iter()
                    .filter(|e| {
                        e.entity.namespace == Namespace::Value && e.entity.module == meta.name
                    })
                    .map(|e| e.entity.name.clone())
                    .collect(),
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
                    .map(|module| {
                        let output =
                            codegen::module_path(&builtin_names, settings.typescript, &module);
                        let source_paths = paths.table(settings, &files, &output);
                        JavascriptFile {
                            module,
                            output,
                            source_paths,
                        }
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
        let tables = JavascriptSourcePaths {
            tables: paths.tables,
        };
        let mut bytes = Vec::new();
        ciborium::into_writer(&tables, &mut bytes).expect("plain JS source paths");
        self.input(
            JAVASCRIPT_SOURCE_PATHS.to_owned(),
            InputKind::TargetFacts,
            bytes,
        );
    }
}
