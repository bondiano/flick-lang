//! Where the check of a module takes what it knows of other modules from.

use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, OnceLock};

use super::super::shared::Shared;
use super::run::Found;
use super::{
    BTreeMap, Checking, FileId, Interface, Loaded, Output, Root, companion_of, ir, private_view,
};
use crate::iface::Export;
#[cfg(feature = "native-project")]
use crate::project::target_preflight::Missing;
use crate::project::{KeptInterface, ModuleIr};

/// What a run has worked out so far. It fills up between the levels of the
/// import graph, so all modules of one level see the same.
pub(super) struct Known {
    /// The first module at each path, the key of its queries.
    pub(super) by_path: BTreeMap<String, usize>,
    /// The level of each module.
    pub(super) level: Vec<usize>,
    /// The modules whose private view the run needs.
    pub(super) viewed: HashSet<String>,
    /// The modules that are lexical scopes of others.
    pub(super) scopes: Vec<usize>,
    /// What the check of each module gave, in a run that needs it whole.
    pub(super) outputs: Vec<OnceLock<Arc<Output>>>,
    /// Their IR, which proofs read.
    pub(super) ir: Vec<OnceLock<ModuleIr>>,
    /// Interfaces with their re-exports at the places of this run.
    placed: Vec<OnceLock<KeptInterface>>,
    /// The files whose loading found an error, as an import of a module
    /// that is not there: names of theirs have no meaning.
    pub(super) unloaded: HashSet<FileId>,
    /// An error was found, after which modules are no longer lowered.
    pub(super) failed: AtomicBool,
    /// The run asks of each module alone whether it is clear, and has the
    /// code of none that is.
    #[cfg(feature = "native-project")]
    pub(super) alone: AtomicBool,
    #[cfg(feature = "native-project")]
    pub(super) missing: OnceLock<Missing>,
}

impl Known {
    pub(super) fn new(
        modules: &[Loaded],
        levels: &[Vec<usize>],
        unloaded: HashSet<FileId>,
        viewed: HashSet<String>,
    ) -> Self {
        let mut by_path = BTreeMap::new();
        for (i, module) in modules.iter().enumerate() {
            by_path.entry(path_key(module)).or_insert(i);
        }
        let mut level = vec![0; modules.len()];
        for (at, modules) in levels.iter().enumerate() {
            for &i in modules {
                level[i] = at;
            }
        }
        let cells = |_| OnceLock::new();
        Self {
            by_path,
            level,
            viewed,
            scopes: (0..modules.len())
                .filter(|&i| modules[i].scope_of.is_some())
                .collect(),
            outputs: (0..modules.len()).map(cells).collect(),
            ir: (0..modules.len()).map(|_| OnceLock::new()).collect(),
            placed: (0..modules.len()).map(|_| OnceLock::new()).collect(),
            unloaded,
            failed: AtomicBool::new(false),
            #[cfg(feature = "native-project")]
            alone: AtomicBool::new(false),
            #[cfg(feature = "native-project")]
            missing: OnceLock::new(),
        }
    }

    /// Shows what the check of module `i` found to the levels after it.
    pub(super) fn keep(&self, i: usize, found: &Found) {
        if let Some(output) = &found.whole {
            let _ = self.outputs[i].set(Arc::clone(output));
        }
        if let Some(ir) = found.body.as_ref().and_then(|body| body.ir.get()) {
            let _ = self.ir[i].set(ir);
        }
    }
}

pub(super) fn path_key(module: &Loaded) -> String {
    module.path.to_string_lossy().into_owned()
}

/// Who a module belongs to, whether the run loaded its source or took it
/// checked: what decides what of it another module sees.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Owner {
    pub(super) root: Root,
    pub(super) package: Option<String>,
}

/// The modules around the one that is checked. A graph records each answer,
/// so whatever a check asks of another module goes through here.
pub(super) trait Look {
    /// The interface of the module `name`, all of it.
    fn exported(&self, name: &str) -> Option<Shared>;
    /// All that the module `name` declares, for the one that may see it.
    fn private(&self, name: &str) -> Option<Shared>;
    /// `None` for a built-in module and for one that is not there.
    fn owner(&self, name: &str) -> Option<Owner>;
    /// The module `name` that the run loaded from its source; the caller
    /// takes no more of it than its path.
    fn loaded(&self, name: &str) -> Option<usize>;
    /// The same for a caller that reads its syntax or its file.
    fn source(&self, name: &str) -> Option<usize>;
    /// What a proof unfolds of another module.
    fn proof_item(&self, kind: ir::ProofLookup, module: &str, name: &str);
    /// Whether the module `name` has proofs that a proof may use.
    fn proof_module(&self, name: &str);
    /// The check read what no answer stands for: a later run checks again.
    fn untracked(&self);
}

/// Everything as the run has it, unrecorded: for a run without a graph,
/// which is also what one with a graph is compared with.
pub(super) struct Plain<'c, 'a>(pub(super) &'c Checking<'a>);

impl Look for Plain<'_, '_> {
    fn exported(&self, name: &str) -> Option<Shared> {
        match self.0.by_name.get(name) {
            Some(&i) => {
                let output = self.0.known.outputs[i].get()?;
                Some(Shared::Counted(Arc::clone(&output.exported).into()))
            }
            None => self.0.from_packages.get(name).cloned(),
        }
    }

    fn private(&self, name: &str) -> Option<Shared> {
        match self.0.by_name.get(name) {
            Some(&i) => (self.0.known.outputs[i].get()).map(|output| private_view(output).into()),
            None => {
                (self.0.privates.get(name)).map(|view| Shared::Counted(Arc::clone(view).into()))
            }
        }
    }

    fn owner(&self, name: &str) -> Option<Owner> {
        self.0.owner(name)
    }

    fn loaded(&self, name: &str) -> Option<usize> {
        self.0.by_name.get(name).copied()
    }

    fn source(&self, name: &str) -> Option<usize> {
        self.loaded(name)
    }

    fn proof_item(&self, _: ir::ProofLookup, _: &str, _: &str) {}

    fn proof_module(&self, _: &str) {}

    fn untracked(&self) {}
}

impl Checking<'_> {
    pub(super) fn owner(&self, name: &str) -> Option<Owner> {
        if let Some(&i) = self.by_name.get(name) {
            let module = &self.modules[i];
            return Some(Owner {
                root: module.root.clone(),
                package: module.definition_package().map(str::to_owned),
            });
        }
        self.precompiled.package_of(name).map(|package| Owner {
            root: Root::Package(package.to_owned()),
            package: Some(package.to_owned()),
        })
    }

    /// Whether modules of this level and the next are lowered: not after an
    /// error, which fails the build anyway and leaves names unresolved.
    pub(super) fn lowering(&self) -> bool {
        self.lower && (self.lower_failed || !self.known.failed.load(Ordering::Relaxed))
    }

    pub(super) fn sees_private_of(&self, loaded: &str, target: &str) -> bool {
        companion_of(loaded) == Some(target)
            || (self.repl_private_access.get(loaded)).is_some_and(|focused| focused == target)
    }

    /// What `loaded` sees of the module `name`: nothing of a private module
    /// of another package, and a namespace member as its parent shows it.
    pub(super) fn visible(&self, loaded: &Loaded, look: &dyn Look, name: &str) -> Option<Shared> {
        if self.sees_private_of(&loaded.name, name)
            && let Some(view) = look.private(name)
        {
            return Some(view);
        }
        let raw = look.exported(name)?;
        if let Some(member) = &raw.member_of
            && !loaded.can_access_member(member)
        {
            let parent = self.visible(loaded, look, &member.parent)?;
            return (parent.modules.get(&member.name)).map(|view| view.clone().into());
        }
        let seen = !raw.private
            || (look.owner(name)).is_some_and(|owner| loaded.can_access(&owner.root, name));
        seen.then_some(raw)
    }

    /// What the module `name` exports, as [`placed`], once for its readers. The
    /// interface of a lexical scope calls itself as the module it is a part of.
    pub(super) fn placed_export(
        &self,
        name: &str,
        interface: Shared,
        exported: &dyn Fn(&str) -> Option<Shared>,
    ) -> Shared {
        match self.by_name.get(name) {
            Some(&i) if re_exports(interface.outline()) => Shared::Counted(
                (self.known.placed[i])
                    .get_or_init(|| placed(interface.into_counted(), exported))
                    .clone(),
            ),
            _ => interface,
        }
    }
}

/// Whether it holds places of names that other modules declare.
fn re_exports(interface: &Interface) -> bool {
    !interface.modules.is_empty()
        || (interface.exports.iter()).any(|export| export.entity.module != interface.module)
}

/// `interface` with the names it re-exports, also in the modules it holds,
/// declared where their modules now say. No answer depends on places, which an
/// edit above a declaration moves, so whoever uses one takes it from here.
pub(super) fn placed(
    mut interface: KeptInterface,
    exported: &dyn Fn(&str) -> Option<Shared>,
) -> KeptInterface {
    let mut owners = BTreeMap::new();
    let named = interface.outline();
    if moves(named, &named.module, &mut owners, exported) {
        place(interface.make_mut(), &owners);
    }
    interface
}

type Owners = BTreeMap<String, Option<Shared>>;

/// Whether [`place`] changes `interface`, which is the module `own` or in it;
/// finds the `owners` of its names.
fn moves(
    interface: &Interface,
    own: &str,
    owners: &mut Owners,
    exported: &dyn Fn(&str) -> Option<Shared>,
) -> bool {
    let mut any = false;
    for export in &interface.exports {
        let owner = &export.entity.module;
        if owner != own && !owners.contains_key(owner) {
            owners.insert(owner.clone(), exported(owner));
        }
        any |= declared(export, owners).is_some_and(|declared| declared.at != export.at);
    }
    (interface.modules.values()).fold(any, |any, part| moves(part, own, owners, exported) || any)
}

fn place(interface: &mut Interface, owners: &Owners) {
    for export in &mut interface.exports {
        if let Some(declared) = declared(export, owners) {
            export.at = declared.at;
        }
    }
    for part in interface.modules.values_mut() {
        place(part, owners);
    }
}

/// What the module that declares the name of `export` now says of it.
fn declared<'o>(export: &Export, owners: &'o Owners) -> Option<&'o Export> {
    let owner = owners.get(&export.entity.module)?.as_ref()?;
    (owner.outline().exports.iter()).find(|declared| declared.entity == export.entity)
}
