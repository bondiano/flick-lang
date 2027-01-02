//! The modules of a project as definitions are lowered from them. A release
//! build optimizes them first, and keeps what that makes for the next build.

use std::collections::HashMap;
use std::sync::LazyLock;

use flick_core::parallel::parallel;
use flick_core::project::Compilation;
use flick_core::repl::memory_lower::apart::{
    Digests, Modules, Optimized, optimizer, read_optimized, short,
};
use flick_core::source::FileId;
use serde::{Deserialize, Serialize};

use super::count;
use super::kept::{Keys, interface_text};
use super::reads::{Known, Seen, Tells, Told, put, take};
use crate::cache::packs::Packs;

/// The modules of a project.
pub(super) struct Project<'a> {
    /// The keys of what is kept of their definitions, by their places.
    pub keys: Vec<String>,
    pub modules: Modules<'a>,
    pub tells: Tells<'a>,
}

impl<'a> Project<'a> {
    /// The modules of `compilation` as they are.
    pub(super) fn of_debug(compilation: &'a Compilation, keys: &Keys) -> Self {
        let mut all = Self {
            keys: Vec::with_capacity(compilation.modules.len()),
            modules: Modules::default(),
            tells: Tells::default(),
        };
        for module in &compilation.modules {
            let id = module.ir.id();
            let key = [module.name.as_bytes(), id].concat();
            all.keys.push(keys.of("module", key));
            let told = Told {
                all: [short(id); 2],
                digests: LazyLock::new(Box::new(|| Digests::of_exports(module.ir.exports()))),
            };
            all.tells.insert(&module.name, told);
            let code = LazyLock::new(Box::new(|| module.ir.clone()) as Box<_>);
            all.modules.0.insert(&module.name, code);
        }
        all
    }

    /// The modules of `compilation` as a release build optimizes them, or
    /// `None` when one is nested too deep to be kept.
    pub(super) fn of_release(
        compilation: &'a Compilation,
        keys: &Keys,
        packs: Option<&'a Packs>,
    ) -> Option<Self> {
        let modules = &compilation.modules;
        let files = modules.iter().map(|m| (m.name.as_str(), m.file)).collect();
        let all: Vec<usize> = (0..modules.len()).collect();
        let kept = parallel(&all, |i| {
            let module = &modules[i];
            let text = interface_text(module)?;
            let of = [module.name.as_bytes(), module.ir.id(), &text].concat();
            let key = keys.of("optimized", of);
            let record = packs.and_then(|packs| packs.loaded(&module.name, &key));
            let record = record.and_then(|bytes| Record::read(bytes, &files));
            let source = match &record {
                Some(record) => record.source(),
                None => told(Digests::of_source(module)),
            };
            Some((key, record, source))
        });
        let (mut records, mut sources) = (Vec::new(), Tells::default());
        for (module, kept) in modules.iter().zip(kept) {
            let (key, record, source) = kept?;
            records.push((key, record));
            sources.insert(&module.name, source);
        }
        let holds = parallel(&all, |i| {
            let record = records[i].1.as_ref();
            record.is_some_and(|record| record.holds(&sources))
        });
        let stale = all.iter().copied().filter(|&i| !holds[i]);
        let stale: Vec<usize> = stale.collect();
        count("emission modules optimized", stale.len());
        let optimize = LazyLock::new(|| optimizer(modules));
        let made = parallel(&stale, |i| optimize(&modules[i]));
        let mut made: HashMap<usize, Optimized> = (stale.iter().zip(made))
            .map(|(&i, made)| Some((i, made?)))
            .collect::<Option<_>>()?;
        let names: HashMap<FileId, &str> = (modules.iter().rev())
            .map(|m| (m.file, m.name.as_str()))
            .collect();
        let mut project = Self {
            keys: Vec::with_capacity(modules.len()),
            modules: Modules::default(),
            tells: Tells::default(),
        };
        for (i, (key, record)) in records.into_iter().enumerate() {
            let name = modules[i].name.as_str();
            let (of_definitions, code, told) = match (made.remove(&i), record) {
                (Some(made), _) => {
                    let (head, bytes) = write(&made, name, &sources, &names, keys);
                    if let (Some(packs), Some(bytes)) = (packs, bytes) {
                        packs.keep_for(name, &key, Some(bytes));
                    }
                    let ir = made.ir;
                    let code = LazyLock::new(Box::new(|| ir) as Box<_>);
                    (head.key, code, told(made.digests))
                }
                (None, record) => {
                    let record = record?;
                    if let Some(packs) = packs {
                        packs.keep_for(name, &key, None);
                    }
                    let digests = record.digests;
                    let told = Told {
                        all: record.head.told,
                        digests: LazyLock::new(Box::new(|| read(digests))),
                    };
                    let (ir, files) = (record.ir, record.files);
                    let code =
                        move || read_optimized(ir, files).expect("the code this compiler kept");
                    (
                        record.head.key,
                        LazyLock::new(Box::new(code) as Box<_>),
                        told,
                    )
                }
            };
            project.keys.push(of_definitions);
            project.modules.0.insert(name, code);
            project.tells.insert(name, told);
        }
        Some(project)
    }
}

fn told<'a>(digests: Digests) -> Told<'a> {
    Told {
        all: [false, true].map(|code| digests.all(code)),
        digests: LazyLock::new(Box::new(|| digests)),
    }
}

/// The digests that this compiler kept as `json`.
fn read(json: &[u8]) -> Digests {
    serde_json::from_slice(json).expect("the digests this compiler kept")
}

/// What is known at once of a module that an earlier build optimized.
#[derive(Serialize, Deserialize)]
struct Head {
    /// The key of what is kept of its definitions.
    key: String,
    /// The modules whose files its spans are in; `None` for the library.
    files: Vec<Option<String>>,
    /// One digest of all that its source tells the optimizer.
    source: [u64; 2],
    told: [u64; 2],
    seen: Seen,
}

/// A module that an earlier build optimized.
struct Record<'a> {
    head: Head,
    files: Vec<FileId>,
    reads: &'a [u8],
    source: &'a [u8],
    digests: &'a [u8],
    ir: &'a [u8],
}

impl<'a> Record<'a> {
    fn read(mut bytes: &'a [u8], files: &HashMap<&str, FileId>) -> Option<Self> {
        let head: Head = serde_json::from_slice(take(&mut bytes)?).ok()?;
        let files = head.files.iter().map(|module| match module {
            Some(module) => files.get(module.as_str()).copied(),
            None => Some(FileId::new(0)),
        });
        Some(Self {
            files: files.collect::<Option<_>>()?,
            head,
            reads: take(&mut bytes)?,
            source: take(&mut bytes)?,
            digests: take(&mut bytes)?,
            ir: bytes,
        })
    }

    fn source(&self) -> Told<'a> {
        let source = self.source;
        Told {
            all: self.head.source,
            digests: LazyLock::new(Box::new(|| read(source))),
        }
    }

    /// Whether the optimizer would read the same of the other modules.
    fn holds(&self, sources: &Tells<'_>) -> bool {
        self.head.seen.holds(sources)
            || serde_json::from_slice::<Vec<Known>>(self.reads)
                .is_ok_and(|reads| reads.iter().all(|read| read.holds(sources)))
    }
}

/// The record of `made`, which is the module `name`; no bytes when it has a
/// span in a file of neither the project nor the library.
fn write(
    made: &Optimized,
    name: &str,
    sources: &Tells<'_>,
    names: &HashMap<FileId, &str>,
    keys: &Keys,
) -> (Head, Option<Vec<u8>>) {
    let library = FileId::new(0);
    let files = made.files.iter().map(|file| names.get(file));
    let files: Vec<Option<String>> = files.map(|name| Some((*name?).to_owned())).collect();
    let are_known =
        (made.files.iter().zip(&files)).all(|(file, name)| name.is_some() || *file == library);
    let mut seen = Seen::default();
    for read in &made.reads {
        seen.add(read);
    }
    let of = (name, made.ir.id(), &files);
    let source = &sources[name];
    let head = Head {
        key: keys.of("module", serde_json::to_vec(&of).expect("names as JSON")),
        files,
        source: source.all,
        told: [false, true].map(|code| made.digests.all(code)),
        seen: seen.now(sources),
    };
    if !are_known {
        return (head, None);
    }
    let reads: Vec<Known> = (made.reads.iter())
        .map(|read| Known::new(read, sources))
        .collect();
    let mut out = Vec::new();
    let json = [
        serde_json::to_vec(&head),
        serde_json::to_vec(&reads),
        serde_json::to_vec(&*source.digests),
        serde_json::to_vec(&made.digests),
    ];
    for part in json {
        put(&mut out, &part.expect("digests as JSON"));
    }
    out.extend(&made.bytes);
    (head, Some(out))
}
