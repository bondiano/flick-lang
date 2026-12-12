//! Checkout-independent provenance extraction for resolved modules and static applications.
//!
//! This module stays in layer 3 (`ir`): it consumes pure logical [`ModuleRecord`] metadata
//! (containing no filesystem paths or checkout roots) and produces deterministic
//! [`ModuleIdentity`] maps suitable for [`DefId::from_export`] and [`TypeId::from_export`].
use std::collections::{BTreeMap, BTreeSet};

use super::logical::{DefId, ModuleId, ModuleIdentity, TypeId, is_valid_logical_package};
use crate::iface::{Interface, Namespace, StaticCapture, StaticMember};
use crate::types::{builtin_sources, implicit_package_of};

/// Whether a module declaration site has a stable logical name or was synthesized anonymously.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum SiteOrigin {
    /// Declared directly in source (a file module or an explicit `module Name = …` site).
    Named,
    /// Synthesized anonymously by the loader (e.g. an untracked `HomExpressionN` intermediate).
    Anonymous,
}

/// Checkout-independent provenance metadata collected for a single loaded or compiled module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleRecord {
    /// Canonical module name (or loader-assigned virtual name for materialized modules).
    pub name: String,
    /// Dependency package name (`None` for the root project's own modules).
    pub package: Option<String>,
    /// Parent namespace relationship for materialized applications and nested modules.
    pub member_of: Option<StaticMember>,
    /// Static application capture recorded by the loader, when materialized.
    pub capture: Option<StaticCapture>,
    /// Target module name selected for an expression-bodied module or alias.
    pub materialized_body: Option<String>,
    /// Whether this module has an explicit named declaration site.
    pub site_origin: SiteOrigin,
}

impl ModuleRecord {
    /// Creates a [`ModuleRecord`] for an ordinary named source module.
    #[must_use]
    pub fn source(name: impl Into<String>, package: Option<String>) -> Self {
        Self {
            name: name.into(),
            package,
            member_of: None,
            capture: None,
            materialized_body: None,
            site_origin: SiteOrigin::Named,
        }
    }
}

/// Logical package origins supplied for provenance extraction, independent of checkout paths.
///
/// # Examples
///
/// ```
/// use flick_core::ir::identity::{
///     ModuleId, ModuleIdentity, ModuleRecord, PackageOrigins, extract_provenance,
/// };
///
/// let origins = PackageOrigins::new("workspace:app")
///     .expect("valid logical package")
///     .with_dependency("token_lib", "token_lib@0.1.0")
///     .expect("valid dependency origin");
/// let records = [
///     ModuleRecord::source("App.Main", None),
///     ModuleRecord::source("Lib.Token", Some("token_lib".into())),
/// ];
/// let provenance = extract_provenance(&records, &origins);
/// assert_eq!(
///     provenance.get("App.Main"),
///     Some(&ModuleIdentity::Source(ModuleId {
///         package: "workspace:app".into(),
///         name: "App.Main".into(),
///     }))
/// );
/// assert_eq!(
///     provenance.get("Lib.Token"),
///     Some(&ModuleIdentity::Source(ModuleId {
///         package: "token_lib@0.1.0".into(),
///         name: "Lib.Token".into(),
///     }))
/// );
/// ```
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PackageOrigins {
    root: Option<String>,
    dependencies: BTreeMap<String, String>,
    include_builtins: bool,
}

impl PackageOrigins {
    /// Creates a [`PackageOrigins`] table with `root` as the root project's logical package origin.
    ///
    /// Returns `None` if `root` is empty or resembles a filesystem path or checkout root.
    #[must_use]
    pub fn new(root: impl Into<String>) -> Option<Self> {
        let root = root.into();
        is_valid_logical_package(&root).then_some(Self {
            root: Some(root),
            dependencies: BTreeMap::new(),
            include_builtins: false,
        })
    }

    /// Creates an empty [`PackageOrigins`] table with no root package origin configured.
    #[must_use]
    pub fn empty() -> Self {
        Self::default()
    }

    /// Sets the logical origin of the root project, returning `false` if `root` is invalid.
    pub fn try_set_root(&mut self, root: impl Into<String>) -> bool {
        let root = root.into();
        if !is_valid_logical_package(&root) {
            return false;
        }
        self.root = Some(root);
        true
    }

    /// Maps dependency name `dependency` to a locked logical `origin`.
    ///
    /// Returns `false` if `dependency` is empty or `origin` is not a valid logical package origin.
    pub fn try_add_dependency(
        &mut self,
        dependency: impl Into<String>,
        origin: impl Into<String>,
    ) -> bool {
        let dependency = dependency.into();
        let origin = origin.into();
        if dependency.is_empty() || !is_valid_logical_package(&origin) {
            return false;
        }
        self.dependencies.insert(dependency, origin);
        true
    }

    /// Builder helper adding a dependency mapping, returning `None` if either argument is invalid.
    #[must_use]
    pub fn with_dependency(
        mut self,
        dependency: impl Into<String>,
        origin: impl Into<String>,
    ) -> Option<Self> {
        self.try_add_dependency(dependency, origin).then_some(self)
    }

    /// Includes built-in and implicit standard-library modules as fallback provenance entries.
    #[must_use]
    pub fn with_builtins(mut self) -> Self {
        self.include_builtins = true;
        self
    }

    /// The configured root package origin, if any.
    #[must_use]
    pub fn root(&self) -> Option<&str> {
        self.root.as_deref()
    }

    /// Whether built-in and implicit modules are included as fallback entries.
    #[must_use]
    pub const fn includes_builtins(&self) -> bool {
        self.include_builtins
    }

    /// Resolves the logical package origin for `dependency` (`None` for the root project).
    #[must_use]
    pub fn resolve_package<'a>(&'a self, dependency: Option<&'a str>) -> Option<&'a str> {
        let candidate = match dependency {
            None => self.root.as_deref()?,
            Some(dep) => self.dependencies.get(dep).map_or(dep, String::as_str),
        };
        is_valid_logical_package(candidate).then_some(candidate)
    }
}

/// Returns the deterministic [`ModuleIdentity`] provenance map for all built-in and implicit modules.
#[must_use]
pub fn builtin_provenance() -> BTreeMap<String, ModuleIdentity> {
    let mut out = BTreeMap::new();
    for &(name, _) in builtin_sources() {
        let package = implicit_package_of(name).unwrap_or("std");
        if let Some(id) = ModuleId::try_new(package, name) {
            out.insert(name.to_owned(), ModuleIdentity::Source(id));
        }
    }
    out
}

/// Extracts checkout-independent [`ModuleIdentity`] provenance from loaded module records.
///
/// The result is invariant under input iteration order and checkout paths:
/// - named source modules map to [`ModuleIdentity::Source`];
/// - materialized named applications of stably named templates map to
///   [`ModuleIdentity::Application`];
/// - anonymous compiler-generated `HomExpressionN` intermediates (and applications whose site
///   chain or template depends on an anonymous intermediate) are conservatively omitted;
/// - conflicting duplicate module records are conservatively omitted.
#[must_use]
pub fn extract_provenance<'a>(
    records: impl IntoIterator<Item = &'a ModuleRecord>,
    origins: &PackageOrigins,
) -> BTreeMap<String, ModuleIdentity> {
    let mut by_name: BTreeMap<&'a str, &'a ModuleRecord> = BTreeMap::new();
    let mut ambiguous: BTreeSet<&'a str> = BTreeSet::new();
    for record in records {
        let key = record.name.as_str();
        if ambiguous.contains(key) {
            continue;
        }
        if let Some(&existing) = by_name.get(key) {
            if existing != record {
                by_name.remove(key);
                ambiguous.insert(key);
            }
        } else {
            by_name.insert(key, record);
        }
    }

    let mut provenance = BTreeMap::new();
    for (&name, &record) in &by_name {
        match classify_record(record, &by_name) {
            RecordRole::Omit => {}
            RecordRole::Source => {
                let Some(package) = origins.resolve_package(record.package.as_deref()) else {
                    continue;
                };
                let Some(id) = ModuleId::try_new(package, name) else {
                    continue;
                };
                provenance.insert(name.to_owned(), ModuleIdentity::Source(id));
            }
            RecordRole::Application {
                template_name,
                template_package,
            } => {
                let Some(tpl_pkg) = origins.resolve_package(template_package) else {
                    continue;
                };
                let Some(site_pkg) = origins.resolve_package(record.package.as_deref()) else {
                    continue;
                };
                let Some(template) = ModuleId::try_new(tpl_pkg, template_name) else {
                    continue;
                };
                let Some(site) = ModuleId::try_new(site_pkg, name) else {
                    continue;
                };
                provenance.insert(
                    name.to_owned(),
                    ModuleIdentity::Application { template, site },
                );
            }
        }
    }

    if origins.includes_builtins() {
        for (name, identity) in builtin_provenance() {
            if !by_name.contains_key(name.as_str()) && !ambiguous.contains(name.as_str()) {
                provenance.entry(name).or_insert(identity);
            }
        }
    }

    provenance
}

/// Resolves every export in `interface` that has complete logical provenance into its [`DefId`].
///
/// Re-exports retain the defining module's [`DefId`]. Exports whose defining module is missing
/// from `provenance` are omitted.
#[must_use]
pub fn interface_def_ids(
    interface: &Interface,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> BTreeMap<(Namespace, String), DefId> {
    let mut defs = BTreeMap::new();
    for export in &interface.exports {
        if let Some(id) = DefId::from_export(export, provenance) {
            defs.insert((export.entity.namespace, export.entity.name.clone()), id);
        }
    }
    defs
}

/// Resolves every nominal type export in `interface` with complete provenance into its [`TypeId`].
#[must_use]
pub fn interface_type_ids(
    interface: &Interface,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> BTreeMap<String, TypeId> {
    let mut types = BTreeMap::new();
    for export in &interface.exports {
        if let Some(id) = TypeId::from_export(export, provenance) {
            types.insert(export.entity.name.clone(), id);
        }
    }
    types
}

enum RecordRole<'a> {
    Source,
    Application {
        template_name: &'a str,
        template_package: Option<&'a str>,
    },
    Omit,
}

fn has_stable_site<'a>(name: &'a str, by_name: &BTreeMap<&'a str, &'a ModuleRecord>) -> bool {
    let mut visited = BTreeSet::new();
    let mut current = name;
    while let Some(record) = by_name.get(current) {
        if !visited.insert(current) {
            return false;
        }
        if record.site_origin != SiteOrigin::Named {
            return false;
        }
        let Some(member) = &record.member_of else {
            return true;
        };
        current = member.parent.as_str();
    }
    true
}

fn template_is_stable<'a>(
    template_name: &'a str,
    by_name: &BTreeMap<&'a str, &'a ModuleRecord>,
) -> bool {
    match by_name.get(template_name) {
        Some(_) => has_stable_site(template_name, by_name),
        None => true,
    }
}

fn template_package_of<'a>(
    capture: &'a StaticCapture,
    template_name: &'a str,
    by_name: &BTreeMap<&'a str, &'a ModuleRecord>,
) -> Option<&'a str> {
    capture.definition_package.as_deref().or_else(|| {
        by_name
            .get(template_name)
            .and_then(|r| r.package.as_deref())
    })
}

fn classify_record<'a>(
    record: &'a ModuleRecord,
    by_name: &BTreeMap<&'a str, &'a ModuleRecord>,
) -> RecordRole<'a> {
    if !has_stable_site(record.name.as_str(), by_name) {
        return RecordRole::Omit;
    }

    if let Some(capture) = &record.capture {
        if let Some(template_name) = capture.template.as_deref() {
            if !template_is_stable(template_name, by_name) {
                return RecordRole::Omit;
            }
            return RecordRole::Application {
                template_name,
                template_package: template_package_of(capture, template_name, by_name),
            };
        }
        if let Some(target) = record.materialized_body.as_deref() {
            return classify_materialized_body(record.name.as_str(), target, by_name);
        }
        return RecordRole::Source;
    }

    if let Some(target) = record.materialized_body.as_deref() {
        return classify_materialized_body(record.name.as_str(), target, by_name);
    }

    RecordRole::Source
}

fn classify_materialized_body<'a>(
    start: &'a str,
    first_target: &'a str,
    by_name: &BTreeMap<&'a str, &'a ModuleRecord>,
) -> RecordRole<'a> {
    let mut visited = BTreeSet::from([start]);
    let mut current = first_target;
    loop {
        if !visited.insert(current) {
            return RecordRole::Omit;
        }
        let Some(target) = by_name.get(current) else {
            return RecordRole::Omit;
        };
        if let Some(capture) = &target.capture
            && let Some(template_name) = capture.template.as_deref()
        {
            if !template_is_stable(template_name, by_name) {
                return RecordRole::Omit;
            }
            return RecordRole::Application {
                template_name,
                template_package: template_package_of(capture, template_name, by_name),
            };
        }
        if let Some(next) = target.materialized_body.as_deref() {
            current = next;
            continue;
        }
        if target.capture.is_none() {
            return RecordRole::Source;
        }
        return RecordRole::Omit;
    }
}
