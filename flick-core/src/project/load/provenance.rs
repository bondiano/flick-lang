//! Layer-4 provenance bridge from loaded project compilations to [`crate::ir::identity`].
//!
//! Keeps [`crate::ir::identity`] free of `crate::project` imports while preserving
//! `Loaded.virtual_of` (`StaticCapture`) and named-site provenance across compilation.
use std::collections::{BTreeMap, BTreeSet};

use super::{Compilation, Compiled, Loader, Root};
use crate::iface::StaticMember;
use crate::ir::identity::{
    ModuleIdentity, ModuleRecord, PackageOrigins, SiteOrigin, builtin_provenance,
    extract_provenance,
};
use crate::project::Project;
use crate::project::lock::Lock;

/// Captures checkout-independent module provenance records from `loader` and `compiled`.
pub(super) fn collect_records(
    loader: &Loader<'_>,
    compiled: &[Compiled],
) -> BTreeMap<String, ModuleRecord> {
    let mut records = BTreeMap::new();
    for loaded in &loader.modules {
        if loaded.scope_of.is_some() || loaded.name.is_empty() {
            continue;
        }
        let site_origin = if loaded.virtual_of.is_none() {
            SiteOrigin::Named
        } else {
            virtual_site_origin(loader, compiled, &loaded.name, loaded.member_of.as_ref())
        };
        let package = match &loaded.root {
            Root::Package(name) => Some(name.clone()),
            _ => None,
        };
        let record = ModuleRecord {
            name: loaded.name.clone(),
            package,
            member_of: loaded.member_of.clone(),
            capture: loaded.virtual_of.as_ref().map(|v| v.capture.clone()),
            materialized_body: loaded
                .syntax
                .header
                .as_ref()
                .and_then(|header| header.materialized_body.clone()),
            site_origin,
        };
        records.insert(loaded.name.clone(), record);
    }

    for module in compiled {
        if module.name.is_empty() || records.contains_key(&module.name) {
            continue;
        }
        let site_origin = match &module.interface.outline().member_of {
            None => SiteOrigin::Named,
            Some(StaticMember { parent, name }) => {
                if compiled
                    .iter()
                    .find(|candidate| candidate.name == *parent)
                    .is_some_and(|parent_mod| {
                        parent_mod.interface.outline().modules.contains_key(name)
                    })
                {
                    SiteOrigin::Named
                } else {
                    SiteOrigin::Anonymous
                }
            }
        };
        let record = ModuleRecord {
            name: module.name.clone(),
            package: module.package.clone(),
            member_of: module.interface.outline().member_of.clone(),
            capture: module
                .interface
                .outline()
                .template
                .as_ref()
                .and_then(|template| template.capture.clone()),
            materialized_body: module
                .interface
                .outline()
                .template
                .as_ref()
                .and_then(|template| template.materialized_body.clone()),
            site_origin,
        };
        records.insert(module.name.clone(), record);
    }

    records
}

fn virtual_site_origin(
    loader: &Loader<'_>,
    compiled: &[Compiled],
    module_name: &str,
    member_of: Option<&StaticMember>,
) -> SiteOrigin {
    let Some(StaticMember { parent, name }) = member_of else {
        return SiteOrigin::Anonymous;
    };
    if let Some(&parent_idx) = loader.by_name.get(parent) {
        return if loader.modules[parent_idx]
            .syntax
            .applications
            .iter()
            .any(|application| application.name == *name)
        {
            SiteOrigin::Named
        } else {
            SiteOrigin::Anonymous
        };
    }
    if loader.precompiled.package_of(module_name).is_some()
        && compiled
            .iter()
            .find(|candidate| candidate.name == *parent)
            .is_some_and(|parent_mod| parent_mod.interface.outline().modules.contains_key(name))
    {
        return SiteOrigin::Named;
    }
    SiteOrigin::Anonymous
}

impl Compilation {
    /// Derives logical [`PackageOrigins`] from a project manifest and optional lockfile.
    ///
    /// Never reads `project.root` or any filesystem path. Returns `None` when `[package]` is
    /// absent or its name fails logical-package validation, or when a locked package carries
    /// invalid logical metadata.
    #[must_use]
    pub fn package_origins_for_project(
        project: &Project,
        lock: Option<&Lock>,
    ) -> Option<PackageOrigins> {
        let root_name = project.config.package.as_ref()?.name.as_str();
        let mut origins = PackageOrigins::new(root_name)?;
        if let Some(lock) = lock {
            let mut mapped = BTreeSet::new();
            for dependency in &project.config.dependencies {
                if let Some(locked) = lock.find(&dependency.name, &dependency.source) {
                    let origin = format!("{}@{}#{}", locked.name, locked.version, locked.checksum);
                    if !origins.try_add_dependency(&dependency.name, origin) {
                        return None;
                    }
                    mapped.insert(dependency.name.as_str());
                }
            }
            for locked in &lock.packages {
                if mapped.contains(locked.name.as_str()) {
                    continue;
                }
                let unique = lock
                    .packages
                    .iter()
                    .filter(|other| other.name == locked.name)
                    .count()
                    == 1;
                if unique {
                    let origin = format!("{}@{}#{}", locked.name, locked.version, locked.checksum);
                    if !origins.try_add_dependency(&locked.name, origin) {
                        return None;
                    }
                }
            }
        }
        Some(origins)
    }

    /// Extracts checkout-independent [`ModuleIdentity`] provenance for every resolvable module
    /// in this compilation.
    ///
    /// Anonymous `HomExpressionN` intermediates without a stable named declaration site are
    /// omitted conservatively rather than hashing process-local serial numbers.
    #[must_use]
    pub fn module_provenance(&self, origins: &PackageOrigins) -> BTreeMap<String, ModuleIdentity> {
        let live: BTreeSet<&str> = self.modules.iter().map(|m| m.name.as_str()).collect();
        let mut provenance = if self.provenance_records.is_empty() {
            let fallback: Vec<ModuleRecord> = self
                .modules
                .iter()
                .filter(|m| {
                    m.interface.outline().member_of.is_none()
                        && m.interface.outline().template.is_none()
                })
                .map(|m| ModuleRecord::source(&m.name, m.package.clone()))
                .collect();
            extract_provenance(&fallback, origins)
        } else {
            extract_provenance(self.provenance_records.values(), origins)
        };
        let builtins = origins
            .includes_builtins()
            .then(builtin_provenance)
            .unwrap_or_default();
        provenance.retain(|name, _| live.contains(name.as_str()) || builtins.contains_key(name));
        provenance
    }

    /// Convenience wrapper deriving [`PackageOrigins`] from `project` and `lock`, then extracting
    /// [`Compilation::module_provenance`].
    #[must_use]
    pub fn module_provenance_for_project(
        &self,
        project: &Project,
        lock: Option<&Lock>,
    ) -> Option<BTreeMap<String, ModuleIdentity>> {
        let origins = Self::package_origins_for_project(project, lock)?;
        Some(self.module_provenance(&origins))
    }
}
