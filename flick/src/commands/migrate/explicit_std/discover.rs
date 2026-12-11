//! File discovery, local module inventory, static dependency hints, and
//! qualifier-shadowing tables for `flick migrate explicit-std`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::implicit_packages::{IMPLICIT_PACKAGES, STD};
use flick_core::plugin::{blocks_under, derive, first_party, head_token};
use flick_core::project::{self, Host, Project};
use flick_core::resolve::{self, Decl, ModuleSyntax, Namespace};
use flick_core::source::FileId;
use flick_core::syntax::{self, cst::Node, kind::SyntaxKind as K};
use flick_core::types;

use crate::command::Outcome;
use crate::sources::{self, FsHost};

/// A `.fl` file owned by the project (source, test, proof, or test companion).
pub(super) struct ProjectFile {
    pub path: PathBuf,
    pub shown: String,
    pub original: String,
    pub module_name: Option<String>,
    pub header_span: (u32, u32),
    pub is_companion: bool,
}

/// Where a local module is declared in the project.
#[derive(Debug, Clone)]
pub(super) struct LocalModule {
    pub path: PathBuf,
    pub shown: String,
    pub span: (u32, u32),
}

/// Why a qualifier name in a file shadows an official module of the same name.
#[derive(Debug, Clone)]
pub(super) enum ShadowKind {
    ImportAlias(String),
    Declaration(Decl),
    LocalModule,
    ImportedType(String),
}

/// A local binding or import alias that shadows an official module qualifier.
#[derive(Debug, Clone)]
pub(super) struct ShadowInfo {
    pub kind: ShadowKind,
    pub span: (u32, u32),
}

impl ShadowInfo {
    pub(super) fn describe(&self, qualifier: &str) -> String {
        match &self.kind {
            ShadowKind::ImportAlias(module) => {
                format!("`import {module} as {qualifier}` binds `{qualifier}` here")
            }
            ShadowKind::Declaration(Decl::Service) => {
                format!("local service `{qualifier}` declared here")
            }
            ShadowKind::Declaration(Decl::Error) => {
                format!("local error `{qualifier}` declared here")
            }
            ShadowKind::Declaration(Decl::Class) => {
                format!("local class `{qualifier}` declared here")
            }
            ShadowKind::Declaration(_) => format!("local type `{qualifier}` declared here"),
            ShadowKind::LocalModule => format!("local module `{qualifier}` declared here"),
            ShadowKind::ImportedType(module) => {
                format!("`{qualifier}` imported from `{module}` here")
            }
        }
    }
}

/// Discovers and reads every `.fl` file under the project's source, test, and
/// proof roots (including `*.test.fl` companions), respecting backend skip dirs.
pub(super) fn discover_files(
    host: &FsHost,
    project: &Project,
    outcome: &mut Outcome,
) -> Option<Vec<ProjectFile>> {
    let skip = sources::skip_dirs(Some(project));
    let mut raw_paths = Vec::new();
    for root in [
        project.source_root(),
        project.test_root(),
        project.proof_root(),
    ] {
        if root.is_dir() {
            sources::all_files_skipping(&root.to_string_lossy(), &skip, &mut raw_paths);
        }
    }
    let mut normalized: Vec<PathBuf> = raw_paths
        .iter()
        .map(|p| project::normalize(&host.cwd.join(p)))
        .collect();
    normalized.sort();
    normalized.dedup();

    let mut files = Vec::with_capacity(normalized.len());
    let mut failed = false;
    for path in normalized {
        let shown = host.display(&path);
        match fs::read_to_string(&path) {
            Ok(original) => {
                let is_companion = project::is_companion(&path);
                let parse = syntax::parse(&original, FileId::default()).into_module();
                let mod_syntax = resolve::module_syntax(&parse.tree, &original, FileId::default());
                let (module_name, header_span) = match &mod_syntax.header {
                    Some(header) => (
                        Some(header.name.clone()),
                        (header.span.start, header.span.end),
                    ),
                    None => (infer_module_name(project, &path, is_companion), (0, 0)),
                };
                files.push(ProjectFile {
                    path,
                    shown,
                    original,
                    module_name,
                    header_span,
                    is_companion,
                });
            }
            Err(err) => {
                failed = true;
                outcome.diagnostics.push(Diagnostic::new(
                    codes::P001,
                    Severity::Error,
                    format!("cannot read `{shown}`: {err}"),
                ));
            }
        }
    }
    (!failed).then_some(files)
}

fn infer_module_name(project: &Project, path: &Path, is_companion: bool) -> Option<String> {
    if is_companion {
        return None;
    }
    for root in [
        project.source_root(),
        project.test_root(),
        project.proof_root(),
    ] {
        if let Ok(rel) = path.strip_prefix(&root)
            && let Some(name) = project::module_name(rel)
        {
            return Some(name);
        }
    }
    None
}

/// Non-companion local modules owned by this project, indexed by module name.
pub(super) fn local_modules(files: &[ProjectFile]) -> BTreeMap<String, LocalModule> {
    let mut out = BTreeMap::new();
    for file in files {
        if file.is_companion {
            continue;
        }
        if let Some(name) = &file.module_name {
            out.entry(name.clone()).or_insert_with(|| LocalModule {
                path: file.path.clone(),
                shown: file.shown.clone(),
                span: file.header_span,
            });
        }
    }
    out
}

/// Official packages statically referenced by `project`'s runners, explicit
/// imports, first-party plugin blocks, and derives.
pub(super) fn static_needed_packages(
    project: &Project,
    files: &[ProjectFile],
    local: &BTreeMap<String, LocalModule>,
) -> BTreeSet<&'static str> {
    let mut needed = BTreeSet::new();
    for entry in &project.config.entries {
        if let Some((runner, _)) = &entry.runner
            && !local.contains_key(runner)
            && let Some(pkg) = types::official_package_of(runner)
        {
            needed.insert(pkg);
        }
    }
    let meta = first_party::metadata();
    for file in files {
        let parse = syntax::parse(&file.original, FileId::default()).into_module();
        let mod_syntax = resolve::module_syntax(&parse.tree, &file.original, FileId::default());
        collect_imports_needed(&mod_syntax, local, &mut needed);
        collect_blocks_needed(&parse.tree, &file.original, &mod_syntax, meta, &mut needed);
        collect_derives_needed(&parse.tree, &file.original, &mod_syntax, local, &mut needed);
    }
    needed
}

fn collect_imports_needed(
    syntax: &ModuleSyntax,
    local: &BTreeMap<String, LocalModule>,
    needed: &mut BTreeSet<&'static str>,
) {
    for import in syntax.imports.iter().chain(&syntax.inline_imports) {
        if !local.contains_key(&import.module)
            && let Some(pkg) = types::official_package_of(&import.module)
        {
            needed.insert(pkg);
        }
    }
}

fn collect_blocks_needed(
    tree: &Node,
    text: &str,
    syntax: &ModuleSyntax,
    meta: &flick_plugin::PluginMetadata,
    needed: &mut BTreeSet<&'static str>,
) {
    let imported_heads = syntax.heads();
    let mut blocks = Vec::new();
    blocks_under(tree, &mut blocks);
    for block in blocks {
        let Some(token) = head_token(block) else {
            continue;
        };
        let head = token.text(text);
        if imported_heads.iter().any(|h| h == head) {
            continue;
        }
        if let Some(spec) = meta.heads.iter().find(|h| h.head == head)
            && let Some(pkg) = types::official_package_of(&spec.module)
        {
            needed.insert(pkg);
        }
    }
}

fn collect_derives_needed(
    tree: &Node,
    text: &str,
    syntax: &ModuleSyntax,
    local: &BTreeMap<String, LocalModule>,
    needed: &mut BTreeSet<&'static str>,
) {
    let local_types: BTreeSet<String> = resolve::declarations(tree, text, FileId::default())
        .into_iter()
        .filter(|d| d.namespace == Namespace::Type)
        .map(|d| d.name)
        .collect();
    let imported_non_official = |name: &str| {
        syntax.imports.iter().any(|imp| {
            types::official_package_of(&imp.module).is_none()
                && imp
                    .exposing
                    .iter()
                    .any(|item| item.name == name || item.name.is_empty())
        })
    };
    for node in tree.nodes() {
        let classes = match node.kind {
            K::TypeDecl | K::ErrorDecl => {
                let Some(clause) = node.nodes().find(|c| c.kind == K::DerivingClause) else {
                    continue;
                };
                derive::named(clause, text)
            }
            K::DerivingDecl => derive::named(node, text),
            _ => continue,
        };
        for class in classes {
            if class.qualifier.is_empty() {
                if local_types.contains(&class.name) || imported_non_official(&class.name) {
                    continue;
                }
                match class.name.as_str() {
                    "Schema" | "Url" | "Generic" => {
                        needed.insert(STD);
                    }
                    "Form" => {
                        needed.insert("ui");
                    }
                    "HttpApi" => {
                        needed.insert("http");
                    }
                    _ => {}
                }
            } else {
                let resolved = syntax
                    .imports
                    .iter()
                    .find(|i| i.qualifier() == class.qualifier)
                    .map_or(class.qualifier.as_str(), |i| i.module.as_str());
                if !local.contains_key(resolved)
                    && let Some(pkg) = types::official_package_of(resolved)
                {
                    needed.insert(pkg);
                }
            }
        }
    }
}

/// Qualifiers bound locally in `text` (by import alias, local type/service/etc.
/// declaration, inline module, module parameter, or unqualified type import)
/// that could shadow an official module of the same name.
pub(super) fn shadowed_qualifiers(text: &str) -> BTreeMap<String, ShadowInfo> {
    let parse = syntax::parse(text, FileId::default()).into_module();
    let mod_syntax = resolve::module_syntax(&parse.tree, text, FileId::default());
    let mut shadows = BTreeMap::new();

    for import in &mod_syntax.imports {
        if let Some(alias) = &import.alias
            && *alias != import.module
        {
            shadows.entry(alias.clone()).or_insert(ShadowInfo {
                kind: ShadowKind::ImportAlias(import.module.clone()),
                span: (import.span.start, import.span.end),
            });
        }
        for item in &import.exposing {
            if item.name.starts_with(|c: char| c.is_ascii_uppercase()) && import.module != item.name
            {
                shadows.entry(item.name.clone()).or_insert(ShadowInfo {
                    kind: ShadowKind::ImportedType(import.module.clone()),
                    span: (item.span.start, item.span.end),
                });
            }
        }
    }
    for decl in resolve::declarations(&parse.tree, text, FileId::default()) {
        if decl.namespace == Namespace::Type {
            shadows.entry(decl.name).or_insert(ShadowInfo {
                kind: ShadowKind::Declaration(decl.decl),
                span: (decl.span.start, decl.span.end),
            });
        }
    }
    if let Some(header) = &mod_syntax.header {
        for param in &header.parameters {
            shadows.entry(param.name.clone()).or_insert(ShadowInfo {
                kind: ShadowKind::LocalModule,
                span: (param.span.start, param.span.end),
            });
        }
    }
    for app in &mod_syntax.applications {
        shadows.entry(app.name.clone()).or_insert(ShadowInfo {
            kind: ShadowKind::LocalModule,
            span: (app.span.start, app.span.end),
        });
    }
    for node in parse.tree.nodes().filter(|n| n.kind == K::InlineModuleDecl) {
        if let Some(path) = node.nodes().find(|n| n.kind == K::ModulePath) {
            let name: String = path.text(text).split_whitespace().collect();
            let (start, end) = path.range();
            shadows.entry(name).or_insert(ShadowInfo {
                kind: ShadowKind::LocalModule,
                span: (start, end),
            });
        }
    }
    shadows
}

/// Orders official package names in canonical [`IMPLICIT_PACKAGES`] order.
pub(super) fn ordered_official(packages: &BTreeSet<&'static str>) -> Vec<&'static str> {
    IMPLICIT_PACKAGES
        .iter()
        .copied()
        .filter(|pkg| packages.contains(pkg))
        .collect()
}
