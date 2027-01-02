//! What the check of a module reads that no other check gives: the inputs
//! of the graph. Each is asked anew in every run, so all of them are cheap.

use std::sync::Arc;

use super::super::shared::Shared;
use super::look::Owner;
use super::{
    CachedIr, Checking, Interface, K, LexicalScope, Loaded, ModuleCache, ReplSchemes, Root, Span,
};
use super::{StaticCapture, StaticMember, ir, types};
use crate::query::{Fingerprint, Kind, Query, Reads, Stopped};
use crate::types::named::comparable_copy;

/// Joins the parts of a key; no path and no name of a module has it.
pub(super) const SEP: char = '\0';

type Read<'r, 'a> = Reads<'r, Checking<'a>>;

impl<'a> Checking<'a> {
    /// The module a path key names.
    pub(super) fn at(&self, path: &str) -> &'a Loaded {
        &self.modules[self.known.by_path[path]]
    }

    /// Whether what this run finds goes to other processes, which know the
    /// files by other numbers.
    pub(super) fn stores(&self) -> bool {
        self.cache.is_some_and(ModuleCache::stores)
    }
}

/// The text of a module, with all that finding it says of it: also what the
/// paths it imports stand for, which other files and the manifest decide.
pub(super) struct Source;

pub(super) struct Told {
    all: Fingerprint,
    /// The name of the module, for who reads a saved graph.
    #[cfg(feature = "native-project")]
    name: String,
}

impl<'a> Query<Checking<'a>> for Source {
    type Value = Told;
    const NAME: &'static str = "source";
    const VERSION: u32 = 2;
    const KIND: Kind = Kind::Input;
    const INLINE: bool = true;

    fn run(reads: &Read<'_, 'a>, path: &str) -> Result<Told, Stopped> {
        let checking = reads.context;
        let loaded = checking.at(path);
        let packages = (loaded.syntax.packages.iter().flatten())
            .fold(String::new(), |all, name| all + name + " ");
        let root = match &loaded.root {
            Root::Source => "source",
            Root::Test => "test",
            Root::Proof => "proof",
            Root::Other(_) => "other",
            Root::Package(package) => package,
        };
        let syntax = &loaded.syntax;
        let imports = (syntax.imports.iter())
            .chain(&syntax.inline_imports)
            .chain(&syntax.implicit)
            .fold(String::new(), |all, import| {
                all + &import.module + " " + import.qualifier() + "\n"
            });
        let lengths = [syntax.imports.len(), syntax.inline_imports.len()].map(usize::to_le_bytes);
        let ids = (syntax.ids.iter()).fold(String::new(), |all, (path, id)| {
            all + path + " " + id + "\n"
        });
        let focus = checking.repl_private_access.get(&loaded.name);
        let flags = [
            u8::from(loaded.syntax.packages.is_some()),
            u8::from(matches!(loaded.root, Root::Package(_))),
            u8::from(checking.known.unloaded.contains(&loaded.file)),
            u8::from(checking.is_plain(loaded)),
            u8::from(checking.proves_contracts(loaded)),
        ];
        let text = Fingerprint::of_source(checking.sources.get(loaded.file));
        let all = Fingerprint::of_parts([
            text.0.as_slice(),
            loaded.name.as_bytes(),
            root.as_bytes(),
            packages.as_bytes(),
            checking.condition(loaded).as_bytes(),
            imports.as_bytes(),
            lengths.as_flattened(),
            ids.as_bytes(),
            focus.map_or(&[], String::as_bytes),
            &flags,
        ]);
        Ok(Told {
            all,
            #[cfg(feature = "native-project")]
            name: loaded.name.clone(),
        })
    }

    fn fingerprint(value: &Told) -> Option<Fingerprint> {
        Some(value.all)
    }

    #[cfg(feature = "native-project")]
    fn encode(value: &Told) -> Option<Vec<u8>> {
        Some(value.name.as_bytes().to_vec())
    }
}

/// The number of a module's file, which its spans hold.
pub(super) struct File;

impl<'a> Query<Checking<'a>> for File {
    type Value = u32;
    const NAME: &'static str = "file";
    const VERSION: u32 = 1;
    const KIND: Kind = Kind::Input;

    fn run(reads: &Read<'_, 'a>, path: &str) -> Result<u32, Stopped> {
        Ok(reads.context.at(path).file.index())
    }

    fn fingerprint(value: &u32) -> Option<Fingerprint> {
        Some(Fingerprint::of(&value.to_le_bytes()))
    }
}

/// What the loader made of a module beside its text.
#[derive(PartialEq)]
pub(super) struct Made {
    code: Fingerprint,
    capture: Option<StaticCapture>,
    /// The place of the application that made it, where its errors are.
    at: Option<Span>,
    member: Option<StaticMember>,
    scope: Option<LexicalScope>,
    /// The scopes that belong to it.
    scopes: Vec<LexicalScope>,
    repl: Option<ReplSchemes>,
}

impl<'a> Checking<'a> {
    /// Whether a module is what its text says.
    fn is_plain(&self, loaded: &Loaded) -> bool {
        loaded.expansion.is_none()
            && loaded.editing.is_empty()
            && loaded.virtual_of.is_none()
            && loaded.member_of.is_none()
            && loaded.scope_of.is_none()
            && self.scopes_of(loaded).next().is_none()
            && self.repl_imports(loaded).is_none()
    }

    /// The lexical scopes that belong to a module.
    pub(super) fn scopes_of(&self, loaded: &Loaded) -> impl Iterator<Item = &'a LexicalScope> {
        (self.known.scopes.iter())
            .filter_map(|&i| self.modules[i].scope_of.as_ref())
            .filter(|scope| scope.module == loaded.name)
    }

    fn made(&self, loaded: &Loaded) -> Option<Made> {
        let late = self.late(loaded);
        (!late.is_empty() || !self.is_plain(loaded)).then(|| Made {
            code: code(loaded, &late),
            capture: loaded.virtual_of.as_ref().map(|made| made.capture.clone()),
            at: loaded.virtual_of.as_ref().map(|made| made.at),
            member: loaded.member_of.clone(),
            scope: loaded.scope_of.clone(),
            scopes: self.scopes_of(loaded).cloned().collect(),
            repl: self.repl_imports(loaded).cloned(),
        })
    }
}

/// The code of the plugin blocks of a module and what their plugins said,
/// with its imports that are checked too `late`.
fn code(loaded: &Loaded, late: &[&str]) -> Fingerprint {
    let mut parts = vec![late.join(" ").into_bytes()];
    if let Some(expansion) = &loaded.expansion {
        parts.push(expansion.text.as_bytes().to_vec());
        parts.extend(expansion.plugins.iter().map(|id| id.as_bytes().to_vec()));
        #[cfg(feature = "native-project")]
        parts.push(serde_json::to_vec(&expansion.used).unwrap_or_default());
    }
    let mut editing: Vec<_> = loaded.editing.iter().collect();
    editing.sort_by_key(|block| (block.start, block.plugin.id(), Arc::clone(&block.state)));
    for block in editing {
        parts.push(block.start.to_le_bytes().to_vec());
        parts.push(block.plugin.id().as_bytes().to_vec());
        parts.push(block.state.to_vec());
    }
    Fingerprint::of_parts(parts.iter().map(Vec::as_slice))
}

/// [`Made`] of a module that has it.
pub(super) struct Shape;

impl<'a> Query<Checking<'a>> for Shape {
    type Value = Option<Made>;
    const NAME: &'static str = "shape";
    const VERSION: u32 = 2;
    const KIND: Kind = Kind::Input;
    const COMPARED: bool = true;

    fn run(reads: &Read<'_, 'a>, path: &str) -> Result<Option<Made>, Stopped> {
        Ok(reads.context.made(reads.context.at(path)))
    }

    fn same(before: &Option<Made>, now: &Option<Made>) -> bool {
        before == now
    }

    /// Only the code: a module that is made in any other way is checked in
    /// every process, see [`Checking::untold`].
    fn fingerprint(value: &Option<Made>) -> Option<Fingerprint> {
        Some(
            value
                .as_ref()
                .map_or(Fingerprint::of(b""), |made| made.code),
        )
    }
}

/// What the run checks every module by, in parts that reports name.
pub(super) struct Setting;

pub(super) const CONFIG: &str = "config";
pub(super) const WORLD: &str = "implicit packages";
pub(super) const MODE: &str = "mode";
pub(super) const PLUGINS: &str = "plugin inputs";
pub(super) const PACKAGE: &str = "package name";
#[cfg(feature = "native-project")]
pub(super) const ENVIRONMENT: &str = "environment";

impl<'a> Query<Checking<'a>> for Setting {
    type Value = Fingerprint;
    const NAME: &'static str = "setting";
    const VERSION: u32 = 1;
    const KIND: Kind = Kind::Input;

    fn run(reads: &Read<'_, 'a>, label: &str) -> Result<Fingerprint, Stopped> {
        let checking = reads.context;
        Ok(match label {
            CONFIG => {
                let config = checking.project.map(|project| &project.config);
                let read = config.map(|config| (config.checked(), config.unused_proof_premises));
                Fingerprint::of(format!("{read:?}").as_bytes())
            }
            WORLD => Fingerprint::of(format!("{:?}", types::world_digest()).as_bytes()),
            PACKAGE => Fingerprint::of(format!("{:?}", checking.own_package).as_bytes()),
            #[cfg(feature = "native-project")]
            ENVIRONMENT => Fingerprint::of(format!("{:?}", checking.env_ctx.resolved).as_bytes()),
            MODE => {
                let kept = match checking.cached_ir {
                    CachedIr::Kept => 0,
                    #[cfg(feature = "ide")]
                    CachedIr::Untyped => 1,
                    CachedIr::Dropped => 2,
                };
                #[cfg(all(feature = "ide", not(slim)))]
                let observes = checking.observe_proofs;
                #[cfg(not(all(feature = "ide", not(slim))))]
                let observes = false;
                Fingerprint::of(&[
                    kept,
                    u8::from(checking.stages_by_class),
                    u8::from(checking.proving),
                    u8::from(checking.keeps_verdicts),
                    u8::from(observes),
                ])
            }
            _ => plugins(checking),
        })
    }

    fn fingerprint(value: &Fingerprint) -> Option<Fingerprint> {
        Some(*value)
    }
}

/// What tells the plugins that see every module apart: one without blocks
/// is checked again when one of them changes.
fn plugins(checking: &Checking<'_>) -> Fingerprint {
    let mut parts: Vec<Vec<String>> = (checking.watching.iter())
        .map(|w| {
            let names = w.watched.names().iter().map(|name| format!("{name:?}"));
            (["watching", &w.package, w.plugin.id()]
                .map(str::to_owned)
                .into_iter())
            .chain(names)
            .collect()
        })
        .chain(checking.projecting.iter().map(|p| {
            (["projecting", &p.package, p.plugin.id()]
                .map(str::to_owned)
                .into_iter())
            .chain(p.schemas.iter().cloned())
            .collect()
        }))
        .collect();
    parts.sort();
    parts.push(vec![format!("{:?}", checking.plugin_attributes)]);
    let lengths: Vec<[u8; 8]> = (parts.iter())
        .map(|part| (part.len() as u64).to_le_bytes())
        .collect();
    Fingerprint::of_parts((parts.iter().zip(&lengths)).flat_map(|(part, length)| {
        [length.as_slice()]
            .into_iter()
            .chain(part.iter().map(String::as_bytes))
    }))
}

/// The foreign metadata that modules under one environment condition are
/// checked against, by the condition.
pub(super) struct Foreign;

impl<'a> Query<Checking<'a>> for Foreign {
    type Value = Fingerprint;
    const NAME: &'static str = "foreign";
    const VERSION: u32 = 1;
    const KIND: Kind = Kind::Input;

    fn run(reads: &Read<'_, 'a>, condition: &str) -> Result<Fingerprint, Stopped> {
        let environment = reads.context.env_ctx;
        let read = (
            environment.foreign_backend_for((!condition.is_empty()).then_some(condition)),
            environment.validate_foreign_metadata,
            environment.native_overrides(),
        );
        Ok(Fingerprint::of(format!("{read:?}").as_bytes()))
    }

    fn fingerprint(value: &Fingerprint) -> Option<Fingerprint> {
        Some(*value)
    }
}

/// [`Owner`] of a module by its name.
pub(super) struct Owned;

impl<'a> Query<Checking<'a>> for Owned {
    type Value = Option<Owner>;
    const NAME: &'static str = "owner";
    const VERSION: u32 = 1;
    const KIND: Kind = Kind::Input;

    fn run(reads: &Read<'_, 'a>, name: &str) -> Result<Option<Owner>, Stopped> {
        Ok(reads.context.owner(name))
    }

    fn fingerprint(value: &Option<Owner>) -> Option<Fingerprint> {
        let read = value.as_ref().map(|owner| (&owner.root, &owner.package));
        Some(Fingerprint::of(format!("{read:?}").as_bytes()))
    }
}

/// The path of the module a name stands for, when the run loaded it.
pub(super) struct Site;

impl<'a> Query<Checking<'a>> for Site {
    type Value = Option<String>;
    const NAME: &'static str = "site";
    const VERSION: u32 = 1;
    const KIND: Kind = Kind::Input;

    fn run(reads: &Read<'_, 'a>, name: &str) -> Result<Option<String>, Stopped> {
        let checking = reads.context;
        let i = checking.by_name.get(name);
        Ok(i.map(|&i| super::look::path_key(&checking.modules[i])))
    }

    fn fingerprint(value: &Option<String>) -> Option<Fingerprint> {
        Some(Fingerprint::of_parts(value.iter().map(String::as_bytes)))
    }
}

/// A module the run did not load from a source: a built-in one, one of a
/// package checked by an earlier run, or one a REPL holds.
pub(super) struct Outside;

pub(super) struct Taken {
    pub(super) interface: Option<Shared>,
    pub(super) private: Option<Arc<Interface>>,
    #[cfg(feature = "native-project")]
    digest: Option<Fingerprint>,
}

impl<'a> Query<Checking<'a>> for Outside {
    type Value = Taken;
    const NAME: &'static str = "outside";
    const VERSION: u32 = 1;
    const KIND: Kind = Kind::Input;
    const COMPARED: bool = true;

    fn run(reads: &Read<'_, 'a>, name: &str) -> Result<Taken, Stopped> {
        let checking = reads.context;
        let interface = checking.from_packages.get(name).cloned();
        Ok(Taken {
            private: checking.privates.get(name).cloned(),
            #[cfg(feature = "native-project")]
            digest: checking
                .stores()
                .then(|| match &interface {
                    None => Some(Fingerprint::of(b"absent")),
                    Some(Shared::BuiltIn(_)) => Some(Fingerprint::of(b"built-in")),
                    Some(Shared::Counted(interface)) => (checking.precompiled.digest_of(name))
                        .or_else(|| Some(exported_digest(interface))),
                })
                .flatten(),
            interface,
        })
    }

    fn same(before: &Taken, now: &Taken) -> bool {
        alike(before.interface.as_ref(), now.interface.as_ref()) && before.private == now.private
    }

    fn fingerprint(value: &Taken) -> Option<Fingerprint> {
        #[cfg(feature = "native-project")]
        return value.digest;
        #[cfg(not(feature = "native-project"))]
        {
            let _ = value;
            None
        }
    }
}

/// The digest of what importers read of `exported`.
pub(in crate::project::load) fn exported_digest(exported: &Interface) -> Fingerprint {
    Fingerprint::of(&serde_json::to_vec(&comparable_copy(exported)).unwrap_or_default())
}

/// Whether two interfaces say the same to an importer. Types are equal however
/// their arrows are called, which the code of an importer depends on, so equal
/// ones are compared by what a digest covers too.
pub(super) fn alike(before: Option<&Shared>, now: Option<&Shared>) -> bool {
    match (before, now) {
        (Some(before), Some(now)) => {
            before.same_place(now)
                || (comparable_copy(before) == comparable_copy(now)
                    && exported_digest(before) == exported_digest(now))
        }
        (None, None) => true,
        _ => false,
    }
}

/// A definition a proof unfolded, by the kind of lookup, its module and its
/// name.
pub(super) struct Item;

impl<'a> Query<Checking<'a>> for Item {
    type Value = Option<ir::Item>;
    const NAME: &'static str = "proof item";
    const VERSION: u32 = 1;
    const KIND: Kind = Kind::Input;
    const COMPARED: bool = true;

    fn run(reads: &Read<'_, 'a>, key: &str) -> Result<Option<ir::Item>, Stopped> {
        let mut parts = key.splitn(3, SEP);
        let mut part = || parts.next().expect("three parts");
        let (kind, module, name) = (part(), part(), part());
        let kind = if kind == "value" {
            ir::ProofLookup::Value
        } else {
            ir::ProofLookup::Instance
        };
        let checking = reads.context;
        let found = checking.lowered(module).or_else(|| {
            super::builtin_modules_of(checking.stages_by_class)
                .iter()
                .find(|ir| ir.name == *module)
        });
        Ok(found.and_then(|ir| kind.find(ir, module, name)).cloned())
    }

    fn same(before: &Option<ir::Item>, now: &Option<ir::Item>) -> bool {
        before == now
    }

    fn fingerprint(_: &Option<ir::Item>) -> Option<Fingerprint> {
        None
    }
}

/// Whether the run lowered a module, for a proof that asked for its proofs.
pub(super) struct Lemmas;

impl<'a> Query<Checking<'a>> for Lemmas {
    type Value = [bool; 2];
    const NAME: &'static str = "lemmas";
    const VERSION: u32 = 1;
    const KIND: Kind = Kind::Input;

    fn run(reads: &Read<'_, 'a>, name: &str) -> Result<[bool; 2], Stopped> {
        let proofs = reads.context.proofs_of(name);
        Ok([
            proofs.is_some(),
            proofs.is_some_and(|proofs| !proofs.is_empty()),
        ])
    }

    fn fingerprint(value: &[bool; 2]) -> Option<Fingerprint> {
        Some(Fingerprint::of(&value.map(u8::from)))
    }
}

/// Never the same: what reads it is checked in every run.
pub(super) struct Untold;

impl<'a> Query<Checking<'a>> for Untold {
    type Value = ();
    const NAME: &'static str = "untold";
    const VERSION: u32 = 1;
    const KIND: Kind = Kind::Input;
    const COMPARED: bool = true;

    fn run(_: &Read<'_, 'a>, _: &str) -> Result<(), Stopped> {
        Ok(())
    }

    fn same((): &(), (): &()) -> bool {
        false
    }

    fn fingerprint((): &()) -> Option<Fingerprint> {
        Some(Fingerprint::unlike_any())
    }
}

impl Checking<'_> {
    /// Whether the check of `loaded` depends on what no query answers for.
    pub(super) fn untold(&self, loaded: &Loaded) -> bool {
        (loaded.has_proofs() && !self.can_reuse_proof(loaded))
            || (self.proving && loaded.has_laws())
            || self.proves_contracts(loaded)
            || (self.stores() && !self.storable(loaded))
    }

    /// Whether another process may take what the check of `loaded` gave: not
    /// of applications, inline modules, module templates and lexical scopes,
    /// whose code comes from several places.
    pub(super) fn storable(&self, loaded: &Loaded) -> bool {
        let inline = |tree: &super::Node| tree.nodes().any(|n| n.kind == K::InlineModuleDecl);
        self.cached_ir == CachedIr::Kept
            && !matches!(loaded.root, Root::Other(_))
            && loaded.virtual_of.is_none()
            && loaded.scope_of.is_none()
            && loaded.member_of.is_none()
            && loaded.syntax.inline_imports.is_empty()
            && !Self::is_module_template(loaded)
            && !(loaded.parse.may_have(K::InlineModuleDecl) && inline(&loaded.parse.tree))
            && !(loaded.expansion.as_ref()).is_some_and(|expansion| inline(&expansion.tree))
            && self.scopes_of(loaded).next().is_none()
    }
}
