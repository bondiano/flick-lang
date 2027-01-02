//! Structured JSON documentation model generated from checked [`Interface`]s
//! and `///` source comments, including tokenized cross-linked signatures,
//! per-member docs, effect summaries, and cross-module typeclass instances.

mod build;
mod effects;

use std::collections::BTreeMap;
use std::fmt;
use std::ops::Not;

use serde::Serialize;

use crate::iface::{Export, Interface};
use crate::types::{OpClass, Ownership, TypeToken};
use build::{DocSourceCache, InstanceIndex, build_module};

/// Current version of the `flick doc --format json` catalog schema.
pub const DOC_SCHEMA_VERSION: u32 = 1;

/// Input descriptor for one documented public module.
pub struct DocModuleInput<'a> {
    pub interface: &'a Interface,
    pub package: &'a str,
    pub source: &'a str,
    pub module_source_url: Option<String>,
}

/// Top-level JSON document emitted by `flick doc --format json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocCatalog {
    pub schema_version: u32,
    pub packages: Vec<DocPackage>,
    pub modules: Vec<DocModule>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocPackage {
    pub name: String,
    pub modules: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocModule {
    pub name: String,
    pub package: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_url: Option<String>,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub hidden: bool,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub prelude: bool,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub std_prelude: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub when: Option<String>,
    pub types: Vec<DocType>,
    pub classes: Vec<DocClass>,
    pub services: Vec<DocService>,
    pub values: Vec<DocValue>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocSignature {
    pub text: String,
    pub tokens: Vec<TypeToken>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct DocTypeRef {
    pub module: String,
    pub name: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DocTypeForm {
    Adt,
    Error,
    Alias,
    Opaque,
    Kind,
    TypeLet,
    ModuleContract,
    ModuleSignature,
    Nominal,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DocOwnership {
    Unrestricted,
    Affine,
    Linear,
}

impl From<Ownership> for DocOwnership {
    fn from(value: Ownership) -> Self {
        match value {
            Ownership::Unrestricted => Self::Unrestricted,
            Ownership::Affine => Self::Affine,
            Ownership::Linear => Self::Linear,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocType {
    pub name: String,
    pub form: DocTypeForm,
    pub kind: DocSignature,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub variance: Option<String>,
    pub ownership: DocOwnership,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_url: Option<String>,
    pub origin_module: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub via: Vec<String>,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub reexport: bool,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub hidden: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub params: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub alias_body: Option<DocSignature>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fields: Vec<DocField>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub constructors: Vec<DocConstructor>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub kind_members: Vec<DocKindMember>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub kind_declaration: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub contract_code: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expanded_signature: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub instances: Vec<DocInstance>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DocFieldMode {
    Plain,
    Mutable,
    Atomic,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocField {
    pub name: String,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub optional: bool,
    pub mode: DocFieldMode,
    pub signature: DocSignature,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocConstructor {
    pub name: String,
    pub signature: DocSignature,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_url: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocKindMember {
    pub name: String,
    pub kind: DocSignature,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocClass {
    pub name: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub params: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub supers: Vec<DocSignature>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fundeps: Vec<String>,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub derive: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub variance: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_url: Option<String>,
    pub origin_module: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub via: Vec<String>,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub reexport: bool,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub hidden: bool,
    pub methods: Vec<DocMethod>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub implementors: Vec<DocInstance>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocMethod {
    pub name: String,
    pub signature: DocSignature,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub has_default: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_url: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocService {
    pub name: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub params: Vec<String>,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub effect: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_url: Option<String>,
    pub origin_module: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub via: Vec<String>,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub reexport: bool,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub hidden: bool,
    pub operations: Vec<DocOperation>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DocOpClass {
    Tail,
    Abort,
    Control,
}

impl From<OpClass> for DocOpClass {
    fn from(value: OpClass) -> Self {
        match value {
            OpClass::Tail => Self::Tail,
            OpClass::Abort => Self::Abort,
            OpClass::Control => Self::Control,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocOperation {
    pub name: String,
    pub signature: DocSignature,
    pub op_class: DocOpClass,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DocValueKind {
    Let,
    Foreign,
    Blocked,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocEffects {
    pub pure: bool,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub polymorphic_services: bool,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub polymorphic_errors: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub services: Vec<DocTypeRef>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub errors: Vec<DocTypeRef>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocValue {
    pub name: String,
    pub decl_kind: DocValueKind,
    pub signature: DocSignature,
    pub effects: DocEffects,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub blocked: Option<String>,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub server_fn: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_url: Option<String>,
    pub origin_module: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub via: Vec<String>,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub reexport: bool,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub hidden: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DocInstance {
    pub module: String,
    #[serde(default, skip_serializing_if = "Not::not")]
    pub implicit: bool,
    pub text: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub context: Vec<DocSignature>,
    pub head: DocSignature,
    pub class_ref: DocTypeRef,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub target_types: Vec<DocTypeRef>,
}

/// One missing documentation item reported by [`check_coverage`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoverageGap {
    pub package: String,
    pub module: String,
    pub item: Option<String>,
    pub kind: &'static str,
}

impl fmt::Display for CoverageGap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.item {
            Some(item) => write!(
                f,
                "[{}] {}.{} ({}) is missing a `///` doc comment",
                self.package, self.module, item, self.kind
            ),
            None => write!(
                f,
                "[{}] {} ({}) is missing a module `///` doc comment",
                self.package, self.module, self.kind
            ),
        }
    }
}

/// Checks that every non-hidden module and public declaration in `packages`
/// has a non-empty documentation comment.
#[must_use]
pub fn check_coverage(catalog: &DocCatalog, packages: &[&str]) -> Vec<CoverageGap> {
    let mut gaps = Vec::new();
    for module in &catalog.modules {
        if module.hidden || (!packages.is_empty() && !packages.contains(&module.package.as_str())) {
            continue;
        }
        if module.doc.as_deref().is_none_or(|d| d.trim().is_empty()) {
            gaps.push(CoverageGap {
                package: module.package.clone(),
                module: module.name.clone(),
                item: None,
                kind: "module",
            });
        }
        for ty in &module.types {
            if ty.hidden {
                continue;
            }
            if ty.doc.as_deref().is_none_or(|d| d.trim().is_empty()) {
                gaps.push(CoverageGap {
                    package: module.package.clone(),
                    module: module.name.clone(),
                    item: Some(ty.name.clone()),
                    kind: "type",
                });
            }
        }
        for class in &module.classes {
            if class.hidden {
                continue;
            }
            if class.doc.as_deref().is_none_or(|d| d.trim().is_empty()) {
                gaps.push(CoverageGap {
                    package: module.package.clone(),
                    module: module.name.clone(),
                    item: Some(class.name.clone()),
                    kind: "class",
                });
            }
        }
        for service in &module.services {
            if service.hidden {
                continue;
            }
            if service.doc.as_deref().is_none_or(|d| d.trim().is_empty()) {
                gaps.push(CoverageGap {
                    package: module.package.clone(),
                    module: module.name.clone(),
                    item: Some(service.name.clone()),
                    kind: if service.effect { "effect" } else { "service" },
                });
            }
        }
        for value in &module.values {
            if value.hidden {
                continue;
            }
            if value.doc.as_deref().is_none_or(|d| d.trim().is_empty()) {
                gaps.push(CoverageGap {
                    package: module.package.clone(),
                    module: module.name.clone(),
                    item: Some(value.name.clone()),
                    kind: "value",
                });
            }
        }
    }
    gaps
}

/// Builds a complete [`DocCatalog`] from public modules, all loaded interfaces
/// (including private/instance-only modules so instance tables stay complete),
/// source lookup, and source-URL resolution.
#[must_use]
pub fn catalog<'a>(
    inputs: &[DocModuleInput<'a>],
    all_interfaces: &[&Interface],
    source_of: &impl Fn(&str) -> Option<&'a str>,
    export_source_url: &impl Fn(&Export) -> Option<String>,
) -> DocCatalog {
    let instance_index = InstanceIndex::build(all_interfaces);
    let mut doc_cache = DocSourceCache::default();
    let mut packages_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut modules = Vec::with_capacity(inputs.len());

    for input in inputs {
        let module = build_module(
            input,
            &instance_index,
            &mut doc_cache,
            source_of,
            export_source_url,
        );
        packages_map
            .entry(module.package.clone())
            .or_default()
            .push(module.name.clone());
        modules.push(module);
    }

    let packages = packages_map
        .into_iter()
        .map(|(name, mut mods)| {
            mods.sort();
            DocPackage {
                name,
                modules: mods,
            }
        })
        .collect();

    modules.sort_by(|a, b| a.name.cmp(&b.name));

    DocCatalog {
        schema_version: DOC_SCHEMA_VERSION,
        packages,
        modules,
    }
}
