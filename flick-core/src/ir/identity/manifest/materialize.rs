//! Every reference of a manifest resolved through a verified store.

use std::collections::BTreeMap;
use std::fmt;

use super::{InitStep, ManifestError, ManifestExport, ModuleManifest, Resource};
use crate::ir::identity::store::{ContentId, ContentStore, StoreHost, VerifiedObject};

/// Where a manifest holds a reference.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ManifestLocation {
    Interface,
    Export(usize),
    DeclarationInterface(usize),
    DeclarationBody(usize),
    InstanceInterface(usize),
    InstanceImplementation(usize),
    Resource(usize),
    Metadata,
}

impl fmt::Display for ManifestLocation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Interface => f.write_str("interface"),
            Self::Export(i) => write!(f, "exports[{i}].interface"),
            Self::DeclarationInterface(i) => write!(f, "declarations[{i}].interface"),
            Self::DeclarationBody(i) => write!(f, "declarations[{i}].body"),
            Self::InstanceInterface(i) => write!(f, "instances[{i}].interface"),
            Self::InstanceImplementation(i) => write!(f, "instances[{i}].implementation"),
            Self::Resource(i) => write!(f, "resources[{i}]"),
            Self::Metadata => f.write_str("metadata"),
        }
    }
}

/// A manifest whose every referenced object the store returned verified.
#[derive(Debug)]
pub struct MaterializedModule<'m> {
    manifest: &'m ModuleManifest,
    objects: BTreeMap<ContentId, VerifiedObject>,
}

impl ModuleManifest {
    /// Every typed reference with its location, in manifest order.
    #[must_use]
    pub fn references(&self) -> Vec<(ManifestLocation, ContentId)> {
        let mut references = vec![(ManifestLocation::Interface, self.interface.into())];
        for (i, export) in self.exports.iter().enumerate() {
            if let ManifestExport::Entity { interface, .. } = export {
                references.push((ManifestLocation::Export(i), (*interface).into()));
            }
        }
        for (i, declaration) in self.declarations.iter().enumerate() {
            references.push((
                ManifestLocation::DeclarationInterface(i),
                declaration.interface.into(),
            ));
            if let Some(body) = declaration.body {
                references.push((ManifestLocation::DeclarationBody(i), body.into()));
            }
        }
        for (i, instance) in self.instances.iter().enumerate() {
            references.push((
                ManifestLocation::InstanceInterface(i),
                instance.interface.into(),
            ));
            references.push((
                ManifestLocation::InstanceImplementation(i),
                instance.implementation.into(),
            ));
        }
        for (i, Resource::Preamble(code)) in self.resources.iter().enumerate() {
            references.push((ManifestLocation::Resource(i), (*code).into()));
        }
        if let Some(metadata) = self.metadata {
            references.push((ManifestLocation::Metadata, metadata.into()));
        }
        references
    }

    /// Reads every referenced object from `store`.
    ///
    /// # Errors
    ///
    /// The first reference the store has no object for, as
    /// [`ManifestError::Dangling`] with its location, or one it could not read
    /// or verify, as [`ManifestError::Store`].
    pub fn materialize<H: StoreHost>(
        &self,
        store: &ContentStore<H>,
    ) -> Result<MaterializedModule<'_>, ManifestError> {
        let mut objects = BTreeMap::new();
        for (location, id) in self.references() {
            if objects.contains_key(&id) {
                continue;
            }
            match store.get(id) {
                Ok(Some(object)) => {
                    objects.insert(id, object);
                }
                Ok(None) => return Err(ManifestError::Dangling { location, id }),
                Err(error) => return Err(ManifestError::Store { location, error }),
            }
        }
        Ok(MaterializedModule {
            manifest: self,
            objects,
        })
    }
}

impl MaterializedModule<'_> {
    /// The verified object of a reference the manifest holds.
    #[must_use]
    pub fn object(&self, id: impl Into<ContentId>) -> Option<&VerifiedObject> {
        self.objects.get(&id.into())
    }

    /// The initialization the module runs.
    #[must_use]
    pub fn initialization(&self) -> &[InitStep] {
        &self.manifest.initialization
    }

    /// The host code the module carries, in order.
    pub fn resources(&self) -> impl Iterator<Item = &VerifiedObject> {
        self.manifest
            .resources
            .iter()
            .map(|Resource::Preamble(code)| &self.objects[&ContentId::from(*code)])
    }
}
