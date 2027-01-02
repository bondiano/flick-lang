//! The files of the host that the bindings of a project name, as one analysis
//! found them beside its modules. What such a file imports is not followed.

use std::collections::BTreeMap;
use std::env::consts::DLL_EXTENSION;
use std::io::ErrorKind;
use std::path::Path;

use flick_ir::ItemKind;

use super::Compilation;
use crate::project::{Host, normalize};

/// By the module and the path as the binding has it: the bytes of each file
/// that some target takes for it, or `None` when one cannot be read.
#[derive(Default)]
pub(in crate::project) struct HostFiles(BTreeMap<(String, String), Option<Beside>>);

/// The named file, then those that Flick's own runtime, Go and a system
/// loader take in its place. A file that is not there is `None`.
type Beside = [Option<Vec<u8>>; 4];

impl HostFiles {
    pub(super) fn read(host: &dyn Host, compilation: &Compilation) -> Self {
        let mut files = BTreeMap::new();
        for module in &compilation.modules {
            let Some(dir) = module.path.parent() else {
                continue;
            };
            let bound = module.ir.items.iter().filter_map(|item| match &item.kind {
                ItemKind::Foreign(foreign) => foreign.binding.from(),
                _ => None,
            });
            let template = module.interface.outline().template.as_ref();
            for path in bound.chain(template.into_iter().flat_map(|t| paths_in(&t.source))) {
                if relative(path) {
                    files
                        .entry((module.name.clone(), path.to_owned()))
                        .or_insert_with(|| beside(host, &normalize(&dir.join(path))));
                }
            }
        }
        Self(files)
    }

    /// Whether `other` found the same for `path` in `module`. A name that is
    /// no relative path is of a package, or of the host itself.
    pub(in crate::project) fn same(&self, other: &Self, module: &str, path: &str) -> bool {
        if !relative(path) {
            return true;
        }
        let key = (module.to_owned(), path.to_owned());
        let old = self.0.get(&key).and_then(Option::as_ref);
        let new = other.0.get(&key).and_then(Option::as_ref);
        old.is_some() && old == new
    }

    /// The same for all that `source` names, of a module that has no IR.
    pub(in crate::project) fn same_in(&self, other: &Self, module: &str, source: &str) -> bool {
        paths_in(source).all(|path| self.same(other, module, path))
    }
}

/// Each string of `source` that may be the path of a file.
fn paths_in(source: &str) -> impl Iterator<Item = &str> {
    source.split('"').filter(|text| relative(text))
}

fn relative(path: &str) -> bool {
    path.starts_with("./") || path.starts_with("../")
}

fn beside(host: &dyn Host, path: &Path) -> Option<Beside> {
    let read = |path: &Path| match host.read(path) {
        Ok(bytes) => Some(Some(bytes)),
        Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::IsADirectory) => Some(None),
        Err(_) => None,
    };
    Some([
        read(path)?,
        read(&path.with_extension("rt.mjs"))?,
        read(&path.with_extension("go"))?,
        read(&path.with_extension(DLL_EXTENSION))?,
    ])
}
