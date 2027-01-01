//! What a build keeps of each module for the next: its definitions, lowered,
//! with what tells whether they are still right.

use std::borrow::Cow;

use flick_core::opt::perceus::apart::Definition;
use flick_core::project::cache::Key;
use flick_core::project::{Compilation, Compiled};
use flick_vm::image::IMAGE_FORMAT_VERSION;
use flick_vm::runtime::Service;
use serde::{Deserialize, Serialize};

use crate::builtins::implicit_hash;
use crate::toolchain;

/// What a build keeps of a module of the project or the library.
#[derive(Default, Serialize, Deserialize)]
pub(super) struct Kept {
    /// The modules of the library that it names.
    pub library: Vec<String>,
    /// Its constructors with fields that are the only one of their type.
    pub sole_tags: Vec<String>,
    /// The facts of other modules that its definitions rest on: the module,
    /// the item and what was known of its ownership.
    pub reads: Vec<(String, String, String)>,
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
    /// How long its program is, which lies behind those before it.
    length: usize,
}

pub(super) struct Part<'a> {
    pub kept: Kept,
    /// The program of each definition.
    pub programs: Vec<Cow<'a, [u8]>>,
    /// Where an earlier build kept it as it is now.
    pub key: String,
    pub changed: bool,
}

impl<'a> Part<'a> {
    pub(super) fn new(key: String, kept: Kept) -> Self {
        let (programs, changed) = (Vec::new(), true);
        Self {
            kept,
            programs,
            key,
            changed,
        }
    }

    pub(super) fn read(key: String, bytes: &'a [u8]) -> Option<Self> {
        let (length, rest) = bytes.split_first_chunk::<8>()?;
        let length = usize::try_from(u64::from_le_bytes(*length)).ok()?;
        let (kept, mut rest) = rest.split_at_checked(length)?;
        let kept: Kept = serde_json::from_slice(kept).ok()?;
        let mut programs = Vec::with_capacity(kept.definitions.len());
        for definition in &kept.definitions {
            let (program, behind) = rest.split_at_checked(definition.length)?;
            programs.push(Cow::Borrowed(program));
            rest = behind;
        }
        Some(Self {
            kept,
            programs,
            key,
            changed: false,
        })
    }

    pub(super) fn write(&self) -> Vec<u8> {
        let kept = serde_json::to_vec(&self.kept).expect("names as JSON");
        let mut out = (kept.len() as u64).to_le_bytes().to_vec();
        out.extend(kept);
        out.extend(self.programs.iter().flat_map(|program| program.iter()));
        out
    }

    pub(super) fn add(
        &mut self,
        definition: &Definition,
        program: Vec<u8>,
        services: Vec<Service>,
    ) {
        let kept = KeptDefinition {
            names: definition.names.iter().map(|n| n.name.clone()).collect(),
            asks: (definition.asks.iter())
                .map(|n| (n.module.clone(), n.name.clone()))
                .collect(),
            constructs: definition.constructs.iter().cloned().collect(),
            services,
            length: program.len(),
        };
        let at = (self.kept.definitions).partition_point(|other| other.names < kept.names);
        self.kept.definitions.insert(at, kept);
        self.programs.insert(at, Cow::Owned(program));
        self.changed = true;
    }
}

/// The keys of what a build keeps.
pub(super) struct Keys {
    /// What everything made here depends on beside the modules.
    context: String,
}

impl Keys {
    pub(super) fn new(compilation: &Compilation) -> Option<Self> {
        let mut key = Key::default();
        key.add("compiler", toolchain::fingerprint()?);
        key.add("library", implicit_hash());
        key.add("format", IMAGE_FORMAT_VERSION.to_le_bytes());
        let natives = serde_json::to_vec(&compilation.native_overrides).ok()?;
        key.add("natives", natives);
        let context = key.finish();
        Some(Self { context })
    }

    pub(super) fn of(&self, what: &str, bytes: impl Into<Vec<u8>>) -> String {
        let mut key = Key::default();
        key.add("context", self.context.as_str());
        key.add(what, bytes);
        key.finish()
    }

    pub(super) fn module(&self, module: &Compiled) -> String {
        self.of("module", [module.name.as_bytes(), module.ir.id()].concat())
    }
}
