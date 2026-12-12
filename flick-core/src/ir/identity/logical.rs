//! Qualified logical names of resolved declarations and their logical-origin validation.
use std::collections::BTreeMap;

use fln_literals::is_valid_module_name;

use crate::iface::{Decl, Entity, Export, Namespace};

mod cbor;
pub(super) use cbor::{decl_tag, namespace_tag};

/// Validates that `package` is a logical package origin rather than a filesystem path or checkout root.
///
/// Rejects empty strings, whitespace, control characters, Unix absolute paths (`/…`),
/// Windows paths (`\`, drive prefixes `C:…`), home paths (`~…`), `file:` URIs,
/// and `.` / `..` / empty slash-delimited segments.
#[must_use]
pub fn is_valid_logical_package(package: &str) -> bool {
    if package.is_empty() {
        return false;
    }
    if package
        .chars()
        .any(|c| c.is_control() || c.is_whitespace() || c == '\\')
    {
        return false;
    }
    if package.starts_with('/') || package.ends_with('/') || package.starts_with('~') {
        return false;
    }
    if package.len() >= 5 && package[..5].eq_ignore_ascii_case("file:") {
        return false;
    }
    let bytes = package.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return false;
    }
    for segment in package.split('/') {
        if segment.is_empty() || segment == "." || segment == ".." {
            return false;
        }
    }
    true
}

/// A stable qualified module name in its locked logical package.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ModuleId {
    pub package: String,
    pub name: String,
}

impl ModuleId {
    /// Canonical CBOR frame domain for standalone [`ModuleId`] objects.
    pub const DOMAIN: &'static str = "flick:module-id:v1";
    /// Canonical CBOR frame schema version for [`ModuleId`].
    pub const SCHEMA: u8 = 1;

    /// Constructs a [`ModuleId`] if `package` is a valid logical origin and `name` is a valid module path.
    #[must_use]
    pub fn try_new(package: impl Into<String>, name: impl Into<String>) -> Option<Self> {
        let id = Self {
            package: package.into(),
            name: name.into(),
        };
        id.is_resolved().then_some(id)
    }

    /// Returns `true` when both the logical package origin and module name are valid.
    #[must_use]
    pub fn is_resolved(&self) -> bool {
        is_valid_logical_package(&self.package) && is_valid_module_name(&self.name)
    }
}

/// Confirmed provenance supplied by the resolver. Omit untracked applications from its map.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ModuleIdentity {
    /// A declaration in a named source module.
    Source(ModuleId),
    /// A materialized module with a known template and a uniquely identified application.
    Application { template: ModuleId, site: ModuleId },
}

impl ModuleIdentity {
    /// Canonical CBOR frame domain for standalone [`ModuleIdentity`] objects.
    pub const DOMAIN: &'static str = "flick:module-identity:v1";
    /// Canonical CBOR frame schema version for [`ModuleIdentity`].
    pub const SCHEMA: u8 = 1;

    /// Returns `true` when every contained [`ModuleId`] has a valid logical origin and name.
    #[must_use]
    pub fn is_resolved(&self) -> bool {
        match self {
            Self::Source(id) => id.is_resolved(),
            Self::Application { template, site } => template.is_resolved() && site.is_resolved(),
        }
    }
}

/// A resolved declaration in its defining package and module application.
///
/// # Examples
///
/// ```
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// use flick_core::iface::{Decl, Entity, Namespace};
/// use flick_core::ir::identity::{DecodeLimits, DefId, TypeId};
///
/// let def = DefId::try_new(
///     "workspace:billing",
///     Entity {
///         module: "App.Ids".into(),
///         namespace: Namespace::Type,
///         name: "UserId".into(),
///     },
///     Decl::Opaque,
///     None,
/// )
/// .ok_or("invalid logical identity")?;
/// let bytes = def.to_cbor_bytes();
/// assert_eq!(DefId::from_cbor_bytes(&bytes, DecodeLimits::DEFAULT)?, def);
///
/// let nominal = TypeId::from_definition(def).ok_or("expected nominal type")?;
/// assert_eq!(
///     TypeId::from_cbor_bytes(&nominal.to_cbor_bytes(), DecodeLimits::DEFAULT)?,
///     nominal
/// );
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct DefId {
    origin: String,
    entity: Entity,
    declaration: Decl,
    application: Option<ModuleId>,
}

impl DefId {
    /// Canonical CBOR frame domain for standalone [`DefId`] objects.
    pub const DOMAIN: &'static str = "flick:def-id:v1";
    /// Canonical CBOR frame schema version for [`DefId`].
    pub const SCHEMA: u8 = 1;

    /// Constructs a validated [`DefId`] directly from logical components.
    ///
    /// Returns `None` if `origin` is not a valid logical package, `entity.module` is not a valid
    /// module name, `entity.name` is empty, or `application` is not resolved.
    #[must_use]
    pub fn try_new(
        origin: impl Into<String>,
        entity: Entity,
        declaration: Decl,
        application: Option<ModuleId>,
    ) -> Option<Self> {
        let origin = origin.into();
        if !is_valid_logical_package(&origin)
            || !is_valid_module_name(&entity.module)
            || entity.name.is_empty()
            || application.as_ref().is_some_and(|site| !site.is_resolved())
        {
            return None;
        }
        Some(Self {
            origin,
            entity,
            declaration,
            application,
        })
    }

    /// Looks up the defining entity retained through re-exports. Incomplete provenance yields no ID.
    #[must_use]
    pub fn from_export(
        export: &Export,
        modules: &BTreeMap<String, ModuleIdentity>,
    ) -> Option<Self> {
        let (definition, application) = match modules.get(&export.entity.module)? {
            ModuleIdentity::Source(id) if id.name == export.entity.module => (id, None),
            ModuleIdentity::Source(_) => return None,
            ModuleIdentity::Application { template, site } => (template, Some(site)),
        };
        let entity = Entity {
            module: definition.name.clone(),
            namespace: export.entity.namespace,
            name: export.entity.name.clone(),
        };
        Self::try_new(
            definition.package.clone(),
            entity,
            export.decl,
            application.cloned(),
        )
    }

    /// The stable package origin.
    #[must_use]
    pub fn origin(&self) -> &str {
        &self.origin
    }

    /// The defining symbol in its canonical module.
    #[must_use]
    pub fn entity(&self) -> &Entity {
        &self.entity
    }

    /// The resolver's declaration form.
    #[must_use]
    pub fn declaration(&self) -> Decl {
        self.declaration
    }

    /// The module application's stable identity, when applicable.
    #[must_use]
    pub fn application(&self) -> Option<&ModuleId> {
        self.application.as_ref()
    }
}

/// Logical identity of a nominal type declaration, including its application.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct TypeId(DefId);

impl TypeId {
    /// Canonical CBOR frame domain for standalone [`TypeId`] objects.
    pub const DOMAIN: &'static str = "flick:type-id:v1";
    /// Canonical CBOR frame schema version for [`TypeId`].
    pub const SCHEMA: u8 = 1;

    /// Extracts the identity of a nominal type from its resolved declaration.
    #[must_use]
    pub fn from_definition(id: DefId) -> Option<Self> {
        let nominal = matches!(
            id.declaration,
            Decl::Adt | Decl::Opaque | Decl::Abstract | Decl::Error | Decl::Service
        );
        (id.entity.namespace == Namespace::Type && nominal).then_some(Self(id))
    }

    /// Looks up a nominal [`TypeId`] directly from an [`Export`] and resolved module provenance.
    #[must_use]
    pub fn from_export(
        export: &Export,
        modules: &BTreeMap<String, ModuleIdentity>,
    ) -> Option<Self> {
        Self::from_definition(DefId::from_export(export, modules)?)
    }

    /// The defining symbol and package of this type.
    #[must_use]
    pub fn definition(&self) -> &DefId {
        &self.0
    }
}
