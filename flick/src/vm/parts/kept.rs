//! What a build keeps of each module for the next: its definitions, lowered,
//! with what tells whether they are still right.

use std::borrow::Cow;

use flick_core::project::cache::Key;
use flick_core::project::{Compilation, Compiled};
use flick_core::repl::memory_lower::apart::{Definition, Work, read_json};
use flick_vm::image::IMAGE_FORMAT_VERSION;
use flick_vm::runtime::Service;
use serde::{Deserialize, Serialize};

use super::reads::{Known, Seen, Tells, put, take};
use crate::builtins::implicit_hash;
use crate::toolchain;

/// What a build keeps of a module of the project or the library.
#[derive(Default, Serialize, Deserialize)]
pub(super) struct Kept {
    /// The modules of the library that it names.
    pub library: Vec<String>,
    /// Its constructors with fields that are the only one of their type.
    pub sole_tags: Vec<String>,
    /// The other modules that its definitions rest on.
    pub seen: Seen,
    /// The definitions that some build asked for, in the order of their names.
    pub definitions: Vec<KeptDefinition>,
}

#[derive(Serialize, Deserialize)]
pub(super) struct KeptDefinition {
    /// More than one when a pattern defines them together.
    pub names: Vec<String>,
    pub asks: Vec<(String, String)>,
    /// The modules of the constructors it applies.
    pub constructs: Vec<String>,
    pub services: Vec<Service>,
    /// How long its program and its [`Aside`] are, which lie one after the
    /// other behind those of the definitions before it.
    lengths: (usize, usize),
}

/// What few builds ask about a definition.
#[derive(Default, Serialize, Deserialize)]
struct Aside {
    /// What it read of other modules.
    reads: Vec<Known>,
    /// The work that gives those of its asks that are copies of functions, by
    /// their places.
    works: Vec<(usize, Work)>,
}

/// The program of a definition and its [`Aside`] as JSON.
type Code<'a> = (Cow<'a, [u8]>, Cow<'a, [u8]>);

pub(super) struct Part<'a> {
    pub kept: Kept,
    /// The code of each definition.
    code: Vec<Code<'a>>,
    /// Where an earlier build kept it as it is now.
    pub key: String,
    pub changed: bool,
}

fn aside((_, aside): &Code<'_>) -> Aside {
    if aside.is_empty() {
        return Aside::default();
    }
    // the types of a work nest as deep as the program writes them
    read_json(aside).expect("what this compiler kept")
}

impl<'a> Part<'a> {
    pub(super) fn new(key: String, kept: Kept) -> Self {
        let (code, changed) = (Vec::new(), true);
        Self {
            kept,
            code,
            key,
            changed,
        }
    }

    /// The part that an earlier build wrote as `bytes`, without the definitions
    /// that read something else of the other modules than what those now tell.
    pub(super) fn read(key: String, mut bytes: &'a [u8], tells: &Tells<'_>) -> Option<Self> {
        let mut kept: Kept = serde_json::from_slice(take(&mut bytes)?).ok()?;
        let mut code = Vec::with_capacity(kept.definitions.len());
        for definition in &kept.definitions {
            let (program, rest) = bytes.split_at_checked(definition.lengths.0)?;
            let (aside, rest) = rest.split_at_checked(definition.lengths.1)?;
            code.push((Cow::Borrowed(program), Cow::Borrowed(aside)));
            bytes = rest;
        }
        let before = code.len();
        if !kept.seen.holds(tells) {
            let both = kept.definitions.into_iter().zip(code);
            (kept.definitions, code) = (both)
                .filter(|(_, code)| aside(code).reads.iter().all(|read| read.holds(tells)))
                .unzip();
        }
        Some(Self {
            changed: code.len() < before,
            kept,
            code,
            key,
        })
    }

    /// The bytes that [`Self::read`] takes. Those of the definitions that the
    /// program does not have in `reached` go once they are the most.
    pub(super) fn write(&self, tells: &Tells<'_>, reached: &[bool]) -> Vec<u8> {
        let used = reached.iter().filter(|used| **used).count();
        let drops = self.code.len() > 2 * used + 64;
        let places = (0..self.code.len()).filter(|&i| !drops || reached[i]);
        let places: Vec<usize> = places.collect();
        let kept = KeptRef {
            library: &self.kept.library,
            sole_tags: &self.kept.sole_tags,
            seen: self.kept.seen.now(tells),
            definitions: places.iter().map(|&i| &self.kept.definitions[i]).collect(),
        };
        let mut out = Vec::new();
        put(&mut out, &serde_json::to_vec(&kept).expect("names as JSON"));
        for &i in &places {
            let (program, aside) = &self.code[i];
            out.extend(&**program);
            out.extend(&**aside);
        }
        out
    }

    pub(super) fn program(&self, i: usize) -> &[u8] {
        &self.code[i].0
    }

    /// The work that gives the copy that the definition `i` asks for as its
    /// ask `ask`, or `None` when that is no copy.
    pub(super) fn work(&self, i: usize, ask: usize) -> Option<Work> {
        let works = aside(&self.code[i]).works;
        let mut works = works.into_iter();
        works.find_map(|(place, work)| (place == ask).then_some(work))
    }

    pub(super) fn add(
        &mut self,
        definition: &Definition,
        program: Vec<u8>,
        services: Vec<Service>,
        tells: &Tells<'_>,
    ) {
        let asks = definition.asks.iter().enumerate();
        let aside = Aside {
            reads: (definition.reads.iter())
                .map(|read| Known::new(read, tells))
                .collect(),
            works: asks
                .filter_map(|(i, (_, work))| Some((i, work.clone()?)))
                .collect(),
        };
        for read in &definition.reads {
            self.kept.seen.add(read);
        }
        let aside = if aside.reads.is_empty() && aside.works.is_empty() {
            Vec::new()
        } else {
            serde_json::to_vec(&aside).expect("works as JSON")
        };
        let kept = KeptDefinition {
            names: definition.names.iter().map(|n| n.name.clone()).collect(),
            asks: (definition.asks.iter())
                .map(|(n, _)| (n.module.clone(), n.name.clone()))
                .collect(),
            constructs: definition.constructs.iter().cloned().collect(),
            services,
            lengths: (program.len(), aside.len()),
        };
        let at = (self.kept.definitions).partition_point(|other| other.names < kept.names);
        self.kept.definitions.insert(at, kept);
        let code = (Cow::Owned(program), Cow::Owned(aside));
        self.code.insert(at, code);
        self.changed = true;
    }
}

/// [`Kept`] to write.
#[derive(Serialize)]
struct KeptRef<'a> {
    library: &'a [String],
    sole_tags: &'a [String],
    seen: Seen,
    definitions: Vec<&'a KeptDefinition>,
}

/// The text of the interface of `module`.
pub(super) fn interface_text(module: &Compiled) -> Option<Cow<'_, [u8]>> {
    match module.interface.text() {
        Some(text) => Some(Cow::Borrowed(text.as_bytes())),
        None => serde_json::to_vec(&*module.interface).ok().map(Cow::Owned),
    }
}

/// The keys of what a build keeps.
pub(super) struct Keys {
    /// What everything made here depends on beside the modules.
    context: String,
}

impl Keys {
    pub(super) fn new(compilation: &Compilation, release: bool) -> Option<Self> {
        let mut key = Key::default();
        key.add("compiler", toolchain::fingerprint()?);
        key.add("library", implicit_hash());
        key.add("format", IMAGE_FORMAT_VERSION.to_le_bytes());
        let natives = serde_json::to_vec(&compilation.native_overrides).ok()?;
        key.add("natives", natives);
        key.add("release", [u8::from(release)]);
        let context = key.finish();
        Some(Self { context })
    }

    pub(super) fn of(&self, what: &str, bytes: impl Into<Vec<u8>>) -> String {
        let mut key = Key::default();
        key.add("context", self.context.as_str());
        key.add(what, bytes);
        key.finish()
    }
}
