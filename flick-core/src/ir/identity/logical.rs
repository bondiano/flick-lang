//! Qualified logical names of resolved declarations.
use std::collections::BTreeMap;

use fln_literals::is_valid_module_name;

use crate::iface::{Decl, Entity, Export, Namespace};

/// A stable qualified module name in its locked logical package.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ModuleId {
    pub package: String,
    pub name: String,
}

impl ModuleId {
    fn is_resolved(&self) -> bool {
        !self.package.is_empty() && is_valid_module_name(&self.name)
    }
}

/// Confirmed provenance supplied by the resolver. Omit untracked applications from its map.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModuleIdentity {
    /// A declaration in a named source module.
    Source(ModuleId),
    /// A materialized module with a known template and a uniquely identified application.
    Application { template: ModuleId, site: ModuleId },
}

/// A resolved declaration in its defining package and module application.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct DefId {
    origin: String,
    entity: Entity,
    declaration: Decl,
    application: Option<ModuleId>,
}

impl DefId {
    /// Looks up the defining entity retained through re-exports. Incomplete provenance yields no ID.
    pub fn from_export(
        export: &Export,
        modules: &BTreeMap<String, ModuleIdentity>,
    ) -> Option<Self> {
        let (definition, application) = match modules.get(&export.entity.module)? {
            ModuleIdentity::Source(id) if id.name == export.entity.module => (id, None),
            ModuleIdentity::Source(_) => return None,
            ModuleIdentity::Application { template, site } => (template, Some(site)),
        };
        if !definition.is_resolved() || application.is_some_and(|site| !site.is_resolved()) {
            return None;
        }
        let entity = Entity {
            module: definition.name.clone(),
            namespace: export.entity.namespace,
            name: export.entity.name.clone(),
        };
        Some(Self {
            origin: definition.package.clone(),
            entity,
            declaration: export.decl,
            application: application.cloned(),
        })
    }

    /// The stable package origin.
    pub fn origin(&self) -> &str {
        &self.origin
    }

    /// The defining symbol in its canonical module.
    pub fn entity(&self) -> &Entity {
        &self.entity
    }

    /// The resolver's declaration form.
    pub fn declaration(&self) -> Decl {
        self.declaration
    }

    /// The module application's stable identity, when applicable.
    pub fn application(&self) -> Option<&ModuleId> {
        self.application.as_ref()
    }
}

/// Logical identity of a nominal type declaration, including its application.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct TypeId(DefId);

impl TypeId {
    /// Extracts the identity of a nominal type from its resolved declaration.
    pub fn from_definition(id: DefId) -> Option<Self> {
        let nominal = matches!(
            id.declaration,
            Decl::Adt | Decl::Opaque | Decl::Abstract | Decl::Error | Decl::Service
        );
        (id.entity.namespace == Namespace::Type && nominal).then_some(Self(id))
    }

    /// The defining symbol and package of this type.
    pub fn definition(&self) -> &DefId {
        &self.0
    }
}
