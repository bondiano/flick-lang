//! The IR of a module of a build. What a host kept of a module says beside
//! the code all that a build asks of every module, and the code is read when
//! something looks into it: a build then reads the modules it works on, and
//! not the project.

use std::fmt;
use std::ops::Deref;
use std::sync::{Arc, OnceLock};

use flick_ir::Exports;
#[cfg(not(slim))]
use flick_ir::{LazyModule, ModuleFacts};

#[cfg(not(slim))]
use super::target_preflight::ModuleUses;
#[cfg(feature = "native-project")]
use crate::iface::Print;
#[cfg(not(slim))]
use crate::iface::{Abi, Interface};
use crate::ir::{Foreign, Item, ItemKind, Module};
#[cfg(not(slim))]
use crate::project::abi;
#[cfg(not(slim))]
use crate::source::FileId;

#[cfg(feature = "native-project")]
mod saved;
#[cfg(feature = "native-project")]
pub(crate) use saved::{decode, decode_all, encode, encode_all};

/// A module's IR, shared by all who hold it. Code that looks into it sees
/// the [`Module`] itself.
#[derive(Clone)]
pub struct ModuleIr(Arc<Shared>);

struct Shared {
    code: OnceLock<Module>,
    #[cfg(feature = "native-project")]
    saved: Option<saved::Code>,
    #[cfg(not(slim))]
    facts: Facts,
    #[cfg(not(slim))]
    digest: OnceLock<[u8; 32]>,
}

/// What a build asks of every module, each found when first asked for.
#[cfg(not(slim))]
#[derive(Default)]
struct Facts {
    walked: OnceLock<ModuleFacts>,
    uses: OnceLock<ModuleUses>,
    /// The types of inline modules, by the names their module gives them.
    inline: OnceLock<Box<[String]>>,
    abi: OnceLock<Abi>,
    /// Of its interface with that ABI, as its importers know it.
    #[cfg(feature = "native-project")]
    print: OnceLock<Print>,
}

impl Shared {
    fn ready(module: Module) -> Self {
        Self {
            code: OnceLock::from(module),
            #[cfg(feature = "native-project")]
            saved: None,
            #[cfg(not(slim))]
            facts: Facts::default(),
            #[cfg(not(slim))]
            digest: OnceLock::new(),
        }
    }

    fn code(&self) -> &Module {
        #[cfg(feature = "native-project")]
        if let Some(saved) = &self.saved {
            return self.code.get_or_init(|| saved.read());
        }
        self.code.get().expect("the code of a module at hand")
    }
}

impl From<Module> for ModuleIr {
    fn from(module: Module) -> Self {
        Self(Arc::new(Shared::ready(module)))
    }
}

impl Deref for ModuleIr {
    type Target = Module;

    fn deref(&self) -> &Module {
        self.0.code()
    }
}

impl AsRef<Module> for ModuleIr {
    fn as_ref(&self) -> &Module {
        self
    }
}

impl PartialEq for ModuleIr {
    fn eq(&self, other: &Self) -> bool {
        self.ptr_eq(other) || **self == **other
    }
}

impl fmt::Debug for ModuleIr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        (**self).fmt(f)
    }
}

impl ModuleIr {
    /// The module to change, copied when others hold it too.
    pub fn make_mut(&mut self) -> &mut Module {
        self.0.code();
        let at_hand = match Arc::get_mut(&mut self.0) {
            Some(shared) => shared.code.take().expect("read above"),
            None => (**self).clone(),
        };
        self.0 = Arc::new(Shared::ready(at_hand));
        let shared = Arc::get_mut(&mut self.0).expect("just made");
        shared.code.get_mut().expect("just made")
    }

    pub fn name(&self) -> &str {
        #[cfg(feature = "native-project")]
        if let Some(saved) = &self.0.saved {
            return &saved.name;
        }
        &self.0.code().name
    }

    pub fn package(&self) -> Option<&str> {
        #[cfg(feature = "native-project")]
        if let Some(saved) = &self.0.saved {
            return saved.package.as_deref();
        }
        self.0.code().package.as_deref()
    }

    pub fn exports(&self) -> &Exports {
        #[cfg(feature = "native-project")]
        if let Some(saved) = &self.0.saved {
            return &saved.exports;
        }
        &self.0.code().exports
    }

    /// Whether it is a built-in module the host added.
    pub fn builtin(&self) -> bool {
        #[cfg(feature = "native-project")]
        if let Some(saved) = &self.0.saved {
            return saved.builtin;
        }
        self.0.code().builtin
    }

    /// Its bindings of foreign code. A module without any is not read for
    /// them.
    pub fn foreign_items(&self) -> impl Iterator<Item = (&Item, &Foreign)> {
        #[cfg(not(slim))]
        let bound = self.facts().foreign;
        #[cfg(slim)]
        let bound = true;
        let items = if bound { &*self.items } else { &[] };
        items.iter().filter_map(|item| match &item.kind {
            ItemKind::Foreign(foreign) => Some((item, foreign)),
            _ => None,
        })
    }

    /// Whether the module, all of it, may demand a storage capability.
    pub fn demands_storage(&self) -> bool {
        #[cfg(not(slim))]
        return self.facts().storage;
        #[cfg(slim)]
        true
    }

    pub fn into_module(self) -> Module {
        self.0.code();
        match Arc::try_unwrap(self.0) {
            Ok(shared) => shared.code.into_inner().expect("read above"),
            Err(shared) => shared.code().clone(),
        }
    }

    /// Whether anything read the code or made it.
    pub(crate) fn is_read(&self) -> bool {
        self.0.code.get().is_some()
    }

    /// Whether both are one module in memory.
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

#[cfg(not(slim))]
impl ModuleIr {
    /// What a build asks of every module.
    pub fn facts(&self) -> &ModuleFacts {
        (self.0.facts.walked).get_or_init(|| ModuleFacts::of(self))
    }

    /// The files its spans name, each where it is first met.
    pub fn files(&self) -> Vec<FileId> {
        #[cfg(feature = "native-project")]
        if let Some(saved) = &self.0.saved {
            return if self.facts().spans {
                saved.files.clone()
            } else {
                Vec::new()
            };
        }
        let mut files = Vec::new();
        self.each_span(&mut |span| {
            if files.last() != Some(&span.file) && !files.contains(&span.file) {
                files.push(span.file);
            }
        });
        files
    }

    /// The names and uses of its items, for the preflight of an environment.
    pub(crate) fn uses(&self) -> &ModuleUses {
        (self.0.facts.uses).get_or_init(|| ModuleUses::of(self))
    }

    /// The types it has of inline modules.
    pub(crate) fn inline_types(&self) -> &[String] {
        self.0.facts.inline.get_or_init(|| {
            let names = self.types.iter().map(|decl| &decl.name);
            names.filter(|name| name.contains('$')).cloned().collect()
        })
    }

    /// Whether its code can have `name` in it: the text of kept code tells
    /// without being read.
    #[cfg(feature = "native-project")]
    pub(crate) fn may_mention(&self, name: &str) -> bool {
        self.is_read() || (self.0.saved.as_ref()).is_none_or(|saved| saved.mentions(name))
    }

    /// The same without kept code: only a look at the code tells.
    #[cfg(not(feature = "native-project"))]
    pub(crate) fn may_mention(&self, _name: &str) -> bool {
        self.is_read()
    }

    /// The ABI it gives the `interface` it was checked with, as far as the
    /// ABIs of other modules do not change it.
    pub(crate) fn abi(&self, interface: &impl Deref<Target = Interface>) -> &Abi {
        (self.0.facts.abi).get_or_init(|| abi::of(self, interface, self.package(), &|_| None))
    }

    /// The fingerprint that a build without other ABIs gives the `interface`
    /// it was checked with, but for the targets; an error when it has a type
    /// that only the checker knows.
    #[cfg(feature = "native-project")]
    pub(crate) fn print(
        &self,
        interface: &impl Deref<Target = Interface>,
    ) -> Result<Print, String> {
        if let Some(print) = self.0.facts.print.get() {
            return Ok(*print);
        }
        let print = Print::of(&abi::with_abi(interface, self.abi(interface).clone()))?;
        Ok(*self.0.facts.print.get_or_init(|| print))
    }
}

#[cfg(not(slim))]
impl LazyModule for ModuleIr {
    fn name(&self) -> &str {
        self.name()
    }

    fn package(&self) -> Option<&str> {
        self.package()
    }

    fn exports(&self) -> &Exports {
        self.exports()
    }

    fn facts(&self) -> &ModuleFacts {
        self.facts()
    }

    fn module(&self) -> &Module {
        self
    }

    fn digest(&self) -> Option<&[u8; 32]> {
        self.0.digest.get()
    }
}
