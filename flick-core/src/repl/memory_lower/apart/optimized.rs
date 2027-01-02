//! The modules of a project as a release build optimizes them, one at a time,
//! with what that read of the others.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

use flick_backend_support::specialize::apart::ModuleIndex;

use super::Digests;
use crate::build::optimizer_noting;
use crate::opt::perceus::apart::{Part, Read};
use crate::project::{Compiled, ModuleIr, decode_all, encode_all};
use crate::source::FileId;

/// A module as a release build optimizes it.
pub struct Optimized {
    pub ir: ModuleIr,
    /// What [`read_optimized`] makes the module of again, with the files of
    /// its spans.
    pub bytes: Vec<u8>,
    pub files: Vec<FileId>,
    pub digests: Digests,
    /// What the optimizer looked at in other modules of the project.
    pub reads: BTreeSet<Read>,
}

/// What optimizes each of `modules`; it gives `None` for one that is nested
/// too deep to be kept.
pub fn optimizer(modules: &[Compiled]) -> impl Fn(&Compiled) -> Option<Optimized> + Sync + '_ {
    let optimized = optimizer_noting(modules, false);
    let places = modules.iter().map(|m| (m.name.as_str(), m.file));
    let places: HashMap<&str, FileId> = places.collect();
    move |module| {
        let asked = RefCell::new(BTreeSet::new());
        let ir = optimized(module, &|other, name| {
            if other != module.name {
                let (other, name) = (other.to_owned(), name.to_owned());
                asked.borrow_mut().insert((other, name));
            }
        });
        let ir = ModuleIr::from(ir);
        let (bytes, files) = encode_all(&ir)?;
        let digests = Digests::of_optimized(&ir, &ModuleIndex::new(&ir));
        let mut reads = BTreeSet::new();
        for (other, name) in asked.into_inner() {
            let Some(file) = places.get(other.as_str()) else {
                continue;
            };
            // places only matter in code that was copied
            let of = if files.contains(file) {
                Part::Code
            } else {
                Part::Head
            };
            // the method or the superclass of an instance is a part of it
            if let Some((instance, _)) = name.split_once(['#', '^']) {
                reads.insert(Read {
                    module: other.clone(),
                    name: instance.to_owned(),
                    of,
                });
            }
            reads.insert(Read {
                module: other,
                name,
                of,
            });
        }
        Some(Optimized {
            ir,
            bytes,
            files,
            digests,
            reads,
        })
    }
}

/// The module that [`Optimized::bytes`] are of, with its `files`.
pub fn read_optimized(bytes: &[u8], files: Vec<FileId>) -> Option<ModuleIr> {
    decode_all(Arc::new(bytes.to_vec()), 0..bytes.len(), files)
}
