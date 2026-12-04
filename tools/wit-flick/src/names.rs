//! One naming table shared by the source generator and the component adapter.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, ensure};
use flick_syntax::syntax::kind::keyword;
use wit_parser::{LiveTypes, Resolve, Type, TypeDefKind, TypeId, TypeOwner, WorldId};

/// A WIT field or function name as a Flick identifier.
pub fn field_name(name: &str) -> String {
    let mut name = name.replace('-', "_").to_ascii_lowercase();
    if keyword(&name).is_some() {
        name.push('_');
    }
    name
}

pub(crate) fn pascal(name: &str) -> String {
    name.split('-')
        .filter_map(|word| {
            let mut chars = word.chars();
            let first = chars.next()?.to_ascii_uppercase();
            Some(format!("{first}{}", chars.as_str().to_ascii_lowercase()))
        })
        .collect()
}

pub(crate) fn valid_module(name: &str) -> Result<()> {
    ensure!(
        name.split('.').all(|segment| {
            segment.starts_with(|c: char| c.is_ascii_uppercase())
                && segment
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
        }),
        "invalid Flick module name {name:?}"
    );
    Ok(())
}

pub(crate) fn allocate(used: &mut BTreeSet<String>, base: &str) -> String {
    let mut name = base.to_owned();
    for suffix in 2.. {
        if used.insert(name.clone()) {
            break;
        }
        name = format!("{base}_{suffix}");
    }
    name
}

/// Source names for the named types and constructors of a resolved WIT world.
/// A WIT `use` of an existing type shares the original declaration.
#[derive(Debug)]
pub struct Names {
    types: BTreeMap<TypeId, String>,
    definitions: Vec<TypeId>,
    constructors: BTreeMap<TypeId, BTreeMap<String, String>>,
    originals: BTreeMap<TypeId, TypeId>,
}

impl Names {
    /// Build the same Flick names used in source, without rendering a module.
    pub fn for_world(resolve: &Resolve, world: WorldId) -> Self {
        let mut live = LiveTypes::default();
        live.add_world(resolve, world);
        Self::new(resolve, world, &live)
    }

    pub(crate) fn new(resolve: &Resolve, world: WorldId, live: &LiveTypes) -> Self {
        let mut used = [
            "Unit", "Bool", "Int", "Int8", "Int16", "Int32", "Int64", "UInt8", "UInt16", "UInt32",
            "UInt64", "Float", "Float32", "String", "List", "Option", "Result", "Exports",
            "ReadFile", "Env", "Fetch",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();
        let package = resolve.worlds[world].package;
        let mut types = BTreeMap::new();
        let mut definitions = Vec::new();
        let mut constructors = BTreeMap::<TypeId, BTreeMap<String, String>>::new();
        let mut originals = BTreeMap::new();
        let mut used_constructors = BTreeSet::new();
        for id in live.iter() {
            let definition = &resolve.types[id];
            let Some(name) = &definition.name else {
                continue;
            };
            if let TypeDefKind::Type(Type::Id(target)) = definition.kind {
                originals.insert(id, originals.get(&target).copied().unwrap_or(target));
            }
            if let TypeDefKind::Type(Type::Id(target)) = definition.kind
                && resolve.types[target].name.as_ref() == Some(name)
                && let Some(original) = types.get(&target).cloned()
            {
                types.insert(id, original);
                continue;
            }

            let mut base = pascal(name);
            if let TypeOwner::Interface(owner) = definition.owner
                && let Some(owner_package) = resolve.interfaces[owner].package
                && Some(owner_package) != package
            {
                base.insert_str(0, &pascal(&resolve.packages[owner_package].name.name));
            }
            let chosen = allocate(&mut used, &base);
            let mut add_case = |case: &str| {
                let name = allocate(&mut used_constructors, &format!("{chosen}{}", pascal(case)));
                constructors
                    .entry(id)
                    .or_default()
                    .insert(case.to_owned(), name);
            };
            match &definition.kind {
                TypeDefKind::Enum(e) => e.cases.iter().for_each(|c| add_case(&c.name)),
                TypeDefKind::Variant(v) => v.cases.iter().for_each(|c| add_case(&c.name)),
                _ => {}
            }
            types.insert(id, chosen);
            definitions.push(id);
        }
        Self {
            types,
            definitions,
            constructors,
            originals,
        }
    }

    /// The Flick name for a named WIT type, including imports through `use`.
    pub fn ty(&self, id: TypeId) -> Option<&str> {
        self.types.get(&id).map(String::as_str)
    }

    /// The Flick constructor for a case declared on a WIT enum or variant.
    pub fn constructor(&self, id: TypeId, case: &str) -> Option<&str> {
        let original = self.originals.get(&id).copied().unwrap_or(id);
        self.constructors
            .get(&original)?
            .get(case)
            .map(String::as_str)
    }

    pub(crate) fn declarations(&self) -> impl Iterator<Item = TypeId> + '_ {
        self.definitions.iter().copied()
    }
}
