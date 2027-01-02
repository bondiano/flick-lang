//! The functions a comparison of two revisions of a project is about, and
//! where each stands before anything is proved. They are those of both
//! revisions, so that no edit takes one out of the report.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use flick_backend_support::reach::Key;

use super::{Compiled, Definitions};
use crate::iface::{Decl, Interface};
use crate::types::{ModuleSignature, written};

mod captures;
mod identity;
mod outcome;
mod pairs;

use identity::Identity;
pub use outcome::{
    Compared, Gives, Obligations, Outcome, Reason, Refusal, Shows, Side, Status, Witness, compare,
    compare_public, overall,
};
#[cfg(test)]
pub(crate) use pairs::replay::Taken;
pub use pairs::{Own, Pairs};

/// One revision of the project.
#[derive(Clone, Copy)]
pub struct Revision<'a> {
    /// `None` when it has an error, or no project.
    pub definitions: Option<&'a Definitions>,
    /// The source files the comparison is asked of. A test and a proof module
    /// are none.
    pub selected: &'a [PathBuf],
}

/// A selected function, by the module and name of its source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    pub module: String,
    pub name: String,
    pub standing: Standing,
    /// Both revisions give it one contract, and all it reaches is identical.
    /// It is not asked of a function whose standing says all there is.
    pub same_contract: bool,
    /// Its definition in the IR of each revision that has one.
    definitions: [Option<Key>; 2],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Standing {
    /// Its definition, its contract and everything they reach are identical.
    Unchanged,
    /// Both revisions have it, and something it is made of differs.
    Affected,
    Added,
    Removed,
    /// Both revisions have it, and only the baseline exposes it.
    NoLongerExposed,
    /// Its type differs, or a data type in it.
    Signature,
    /// It reaches a package that only the working tree has, which stands for
    /// the one of the baseline too.
    DependencyNotIsolated,
    BaselineBroken,
    CandidateBroken,
}

/// What one revision has of a function.
struct Declared {
    /// The module of its file, also when an inline module has it.
    file: String,
    /// Its definition in the IR.
    definition: Key,
    exposed: bool,
    contracted: bool,
}

/// By module and name in the source.
type Functions = BTreeMap<(String, String), Declared>;

/// Every selected function once, in the order of modules and names. It is
/// empty when no function is selected, or both revisions are broken.
/// `isolated` says that both revisions ask for the same packages of the
/// target's package manager.
pub fn functions(baseline: Revision, candidate: Revision, isolated: bool) -> Vec<Function> {
    selected_functions(baseline, candidate, isolated, declared)
}

fn selected_functions(
    baseline: Revision,
    candidate: Revision,
    isolated: bool,
    declarations: fn(Revision) -> Functions,
) -> Vec<Function> {
    let (old, new) = (declarations(baseline), declarations(candidate));
    let files: BTreeSet<String> = selected(baseline).chain(selected(candidate)).collect();
    let subjects: BTreeSet<&(String, String)> = (old.iter().chain(&new))
        .filter(|(_, d)| (d.exposed || d.contracted) && files.contains(&d.file))
        .map(|(name, _)| name)
        .collect();
    let mut identity =
        (baseline.definitions.zip(candidate.definitions)).map(|(old, new)| Identity::new(old, new));
    let standing = |name: &(String, String), identity: &mut Option<Identity>| match (
        old.get(name),
        new.get(name),
        identity,
    ) {
        (_, _, None) if baseline.definitions.is_none() => Standing::BaselineBroken,
        (_, _, None) => Standing::CandidateBroken,
        (Some(old), Some(new), Some(identity)) => compared(old, new, identity, isolated),
        (None, _, _) => Standing::Added,
        (_, None, _) => Standing::Removed,
    };
    let function = |name: &(String, String)| {
        let standing = standing(name, &mut identity);
        let definitions = [&old, &new].map(|side| side.get(name).map(|d| d.definition.clone()));
        let same_contract = match (standing, &definitions, &mut identity) {
            (Standing::Affected, [Some(old), Some(new)], Some(identity)) => {
                identity.same_contract(old, new)
            }
            _ => false,
        };
        Function {
            module: name.0.clone(),
            name: name.1.clone(),
            standing,
            same_contract,
            definitions,
        }
    };
    subjects.into_iter().map(function).collect()
}

fn compared(old: &Declared, new: &Declared, identity: &mut Identity, isolated: bool) -> Standing {
    let (exposed, new, old) = (
        new.exposed || !old.exposed,
        &new.definition,
        &old.definition,
    );
    if !exposed {
        Standing::NoLongerExposed
    } else if !isolated && identity.reaches_installed(old, new) {
        Standing::DependencyNotIsolated
    } else if let Some(same) = identity.same_template(&old.0, &new.0) {
        if same {
            Standing::Unchanged
        } else {
            Standing::Affected
        }
    } else if !identity.same_signature(old, new) {
        Standing::Signature
    } else if old == new && identity.same_value(old) {
        Standing::Unchanged
    } else {
        Standing::Affected
    }
}

/// The names of the selected modules in the source.
fn selected(revision: Revision) -> impl Iterator<Item = String> {
    (own(revision.definitions))
        .filter(move |module| revision.selected.contains(&module.path))
        .map(|module| written(&module.name).into_owned())
}

fn own(definitions: Option<&Definitions>) -> impl Iterator<Item = &Compiled> {
    (definitions.into_iter())
        .flat_map(|d| &d.compilation.modules)
        .filter(|module| module.package.is_none())
}

/// The functions that the project's own modules declare or expose.
fn declared(revision: Revision) -> Functions {
    let mut found = Functions::new();
    let Some(definitions) = revision.definitions else {
        return found;
    };
    for module in own(revision.definitions) {
        let file = file_of(definitions, module);
        let checked = definitions.functions_of(&module.name);
        let every = checked.chain(entities(&module.declarations).map(|(_, name)| name));
        for name in every {
            // `Inner$name` is `name` of the inline module `Inner`
            let source = format!("{}.{}", written(&module.name), name.replace('$', "."));
            let (within, function) = source.rsplit_once('.').unwrap_or_default();
            let declared = Declared {
                file: file.clone(),
                definition: (module.name.clone(), name.to_owned()),
                exposed: false,
                contracted: definitions.has_contract(&module.name, name),
            };
            found.insert((within.to_owned(), function.to_owned()), declared);
        }
    }
    add_exports(definitions, &mut found, |_| true);
    found
}

/// Only what an importer can name. Private helpers still participate in the
/// proofs of their callers, but have no release contract of their own.
fn public(revision: Revision) -> Functions {
    let mut found = Functions::new();
    if let Some(definitions) = revision.definitions {
        add_exports(definitions, &mut found, |m| !m.test && !m.interface.private);
    }
    found
}

fn add_exports(
    definitions: &Definitions,
    found: &mut Functions,
    include: impl Fn(&Compiled) -> bool,
) {
    // the file that applies a module with parameters offers the result
    for module in own(Some(definitions)).filter(|m| m.interface.member_of.is_none() && include(m)) {
        let name = written(&module.name);
        expose(definitions, &name, &name, &module.interface, found);
    }
}

/// The module of the file that has the source of `module`.
fn file_of(definitions: &Definitions, module: &Compiled) -> String {
    let parent = module
        .interface
        .member_of
        .as_ref()
        .and_then(|member| (own(Some(definitions))).find(|m| m.name == member.parent));
    parent.map_or_else(
        || written(&module.name).into_owned(),
        |parent| file_of(definitions, parent),
    )
}

/// Marks what `interface` offers, which is that of `module` in `file`. A
/// function of another module that it passes on is one of its own names too.
fn expose(
    definitions: &Definitions,
    file: &str,
    module: &str,
    interface: &Interface,
    found: &mut Functions,
) {
    if let Some(mut signature) = interface.parameterized.as_ref() {
        while let ModuleSignature::Parameterized { result, .. } = signature {
            signature = result;
        }
        let result = signature.interface(&interface.module);
        return expose(definitions, file, module, &result, found);
    }
    for (home, name) in entities(interface) {
        let Some(definition) = definitions.key(home, name) else {
            continue;
        };
        let declared = Declared {
            file: file.to_owned(),
            exposed: true,
            contracted: definitions.has_contract(home, name),
            definition,
        };
        found.insert((module.to_owned(), name.to_owned()), declared);
    }
    for (inner, interface) in &interface.modules {
        let inner = format!("{module}.{inner}");
        expose(definitions, file, &inner, interface, found);
    }
}

/// The module and name of each function, constants and those of the host among
/// them. A method of a class is none.
fn entities(interface: &Interface) -> impl Iterator<Item = (&str, &str)> {
    (interface.exports.iter())
        .filter(|e| matches!(e.decl, Decl::Let | Decl::Foreign) && e.parent.is_none())
        .map(|e| (&*e.entity.module, &*e.entity.name))
}
