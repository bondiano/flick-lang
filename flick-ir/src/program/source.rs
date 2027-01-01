//! The modules of a [`super::ProgramView`]: at hand, or read when something
//! looks into their code. What each build asks about every module is beside
//! the code, so a build reads that of the modules it works on.

use std::collections::BTreeSet;
use std::fmt::Debug;

use serde::{Deserialize, Serialize};

use super::reached::referred;
use super::reached_items::item_globals;
use crate::{Exports, Initialization, ItemKind, Module};

/// A module whose code is read when first asked for.
pub trait LazyModule: Debug + Sync {
    fn name(&self) -> &str;
    fn package(&self) -> Option<&str>;
    fn exports(&self) -> &Exports;
    fn facts(&self) -> &ModuleFacts;
    fn module(&self) -> &Module;
    /// What tells the module from any other one, if known without reading it.
    fn digest(&self) -> Option<&[u8; 32]>;
}

/// What the walks over a program ask of a module that runs whole.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModuleFacts {
    /// How many items it has.
    pub items: usize,
    /// The modules [`Module::each_referenced_module`] gives.
    pub names: Box<[String]>,
    /// The modules it runs code of.
    pub(super) runs: Box<[String]>,
    /// The top-level names its items stand on, by module and name.
    pub globals: Box<[(String, String)]>,
    /// The methods its instances leave to their classes: the module and the
    /// name of the class, and the method.
    pub defaults: Box<[(String, String, String)]>,
    pub initialization: Initialization,
    /// The kind and the name of each value it labels.
    pub labels: Box<[(String, String)]>,
    /// Whether anything in it has a place in a file.
    pub spans: bool,
    /// Whether it demands any storage capability.
    pub storage: bool,
    /// Whether it binds foreign code or holds some.
    pub foreign: bool,
}

impl ModuleFacts {
    pub fn of(module: &Module) -> Self {
        let mut names = BTreeSet::new();
        module.each_referenced_module(&mut |name| add(&mut names, name));
        let mut runs = BTreeSet::new();
        referred(module, &mut |name| add(&mut runs, name));
        let mut globals = BTreeSet::new();
        let mut defaults = BTreeSet::new();
        for item in &module.items {
            item_globals(item, &mut |module, name| {
                globals.insert((module.to_owned(), name.to_owned()));
            });
            if let ItemKind::Instance { info, .. } = &item.kind {
                let (module, class) = &info.class;
                let left = info.defaults.iter().map(|(method, ..)| method.clone());
                defaults.extend(left.map(|method| (module.clone(), class.clone(), method)));
            }
        }
        let mut spans = false;
        module.each_span(&mut |_| spans = true);
        let mut storage = false;
        module.each_storage_requirement(|_, _| storage = true);
        Self {
            items: module.items.len(),
            names: names.into_iter().collect(),
            runs: runs.into_iter().collect(),
            globals: globals.into_iter().collect(),
            defaults: defaults.into_iter().collect(),
            initialization: module.initialization.clone(),
            labels: (module.labels.iter())
                .map(|(name, label)| (label.kind.clone(), name.clone()))
                .collect(),
            spans,
            storage,
            foreign: !module.preambles.is_empty()
                || (module.items.iter()).any(|item| matches!(item.kind, ItemKind::Foreign(_))),
        }
    }
}

fn add(names: &mut BTreeSet<String>, name: &str) {
    if !names.contains(name) {
        names.insert(name.to_owned());
    }
}

/// A module of a view.
#[derive(Debug, Clone, Copy)]
pub enum ModuleRef<'a> {
    Ready(&'a Module),
    Lazy(&'a dyn LazyModule),
}

impl<'a> From<&'a Module> for ModuleRef<'a> {
    fn from(module: &'a Module) -> Self {
        Self::Ready(module)
    }
}

impl<'a> ModuleRef<'a> {
    pub fn name(self) -> &'a str {
        match self {
            Self::Ready(module) => &module.name,
            Self::Lazy(module) => module.name(),
        }
    }

    pub fn package(self) -> Option<&'a str> {
        match self {
            Self::Ready(module) => module.package.as_deref(),
            Self::Lazy(module) => module.package(),
        }
    }

    pub fn exports(self) -> &'a Exports {
        match self {
            Self::Ready(module) => &module.exports,
            Self::Lazy(module) => module.exports(),
        }
    }

    /// The module with its code, which is read for it.
    pub fn read(self) -> &'a Module {
        match self {
            Self::Ready(module) => module,
            Self::Lazy(module) => module.module(),
        }
    }

    /// What is known of the module without a walk over its code.
    pub fn facts(self) -> Option<&'a ModuleFacts> {
        match self {
            Self::Ready(_) => None,
            Self::Lazy(module) => Some(module.facts()),
        }
    }

    /// See [`LazyModule::digest`].
    pub fn digest(self) -> Option<&'a [u8; 32]> {
        match self {
            Self::Ready(_) => None,
            Self::Lazy(module) => module.digest(),
        }
    }

    /// Whether the module may bind foreign code or hold some.
    pub fn has_foreign(self) -> bool {
        self.facts().is_none_or(|facts| facts.foreign)
    }

    /// Whether the module, all of it, may demand a storage capability.
    pub fn demands_storage(self) -> bool {
        self.facts().is_none_or(|facts| facts.storage)
    }

    pub(super) fn each_run(self, f: &mut dyn FnMut(&str)) {
        match self.facts() {
            Some(facts) => facts.runs.iter().for_each(|name| f(name)),
            None => referred(self.read(), f),
        }
    }
}
