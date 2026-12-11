//! Diagnostic classification and ambiguity detection for
//! `flick migrate explicit-std`: `FLICK-R021`, `FLICK-R022`, `MOVED_NAMES`,
//! untrusted official sources, homonymous local modules (`FLICK-R002`), and
//! qualifier shadowing (`FLICK-R010`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::Namespace;
use flick_core::implicit_packages::{IMPLICIT_PACKAGES, STD, name_moved_to};
use flick_core::project::{self, Project};
use flick_core::source::{FileId, SourceMap, Span};
use flick_core::types;

use super::discover::{LocalModule, ProjectFile, ShadowInfo, ShadowKind};

/// Kind of migration ambiguity that prevents safe automatic rewriting.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum AmbiguityKind {
    HomonymousModule,
    QualifierShadowing,
}

impl AmbiguityKind {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::HomonymousModule => "homonymous_module",
            Self::QualifierShadowing => "qualifier_shadowing",
        }
    }
}

/// Recorded ambiguity for human and JSON reporting.
#[derive(Debug, Clone)]
pub(super) struct Ambiguity {
    pub kind: AmbiguityKind,
    pub path: String,
    pub line: usize,
    pub column: usize,
    pub name: String,
    pub message: String,
}

/// Computes 1-based `(line, column)` for byte offset `at` in `text`.
pub(super) fn line_col(text: &str, at: u32) -> (usize, usize) {
    let at = (at as usize).min(text.len());
    let before = &text[..at];
    let line = before.matches('\n').count() + 1;
    let col = before
        .rfind('\n')
        .map_or(before.len(), |i| before.len() - i - 1)
        + 1;
    (line, col)
}

/// Resolves the normalized filesystem path of a diagnostic's primary span.
pub(super) fn diagnostic_path(
    diag: &Diagnostic,
    sources: &SourceMap,
    cwd: &Path,
) -> Option<PathBuf> {
    let span = diag.span?;
    let shown = &sources.get(span.file).path;
    Some(project::normalize(&cwd.join(shown)))
}

/// Official package name from `FLICK-R021`, or from a `FLICK-T001` unknown
/// module / service-prefix qualifier (such as `Host.Console` before `std` is loaded).
pub(super) fn extract_needed_package(
    diag: &Diagnostic,
    local: &BTreeMap<String, LocalModule>,
    shadows: Option<&BTreeMap<String, ShadowInfo>>,
) -> Option<&'static str> {
    if diag.code == codes::R021 {
        let marker = "belongs to the package `";
        let rest = diag.message.split_once(marker)?.1;
        let pkg = rest.split('`').next()?;
        return IMPLICIT_PACKAGES.iter().copied().find(|p| *p == pkg);
    }
    if diag.code == codes::T001 {
        let qualifier = diag
            .message
            .strip_prefix("unknown module `")
            .and_then(|s| s.strip_suffix('`'))
            .or_else(|| {
                diag.message
                    .strip_prefix('`')
                    .and_then(|s| s.strip_suffix("` is no effect in scope"))
            })?;
        return official_prefix_package(qualifier, local, shadows);
    }
    None
}

fn official_prefix_package(
    qualifier: &str,
    local: &BTreeMap<String, LocalModule>,
    shadows: Option<&BTreeMap<String, ShadowInfo>>,
) -> Option<&'static str> {
    let shadowed = |q: &str| shadows.is_some_and(|map| map.contains_key(q));
    if !local.contains_key(qualifier)
        && !shadowed(qualifier)
        && let Some(pkg) = types::official_package_of(qualifier)
    {
        return Some(pkg);
    }
    let mut parts = qualifier.match_indices('.').map(|(at, _)| at).rev();
    parts.find_map(|at| {
        let prefix = &qualifier[..at];
        if local.contains_key(prefix) || shadowed(prefix) {
            return None;
        }
        types::official_package_of(prefix)
    })
}

/// Official `(module, package)` from `FLICK-R022`.
pub(super) fn extract_r022_module(diag: &Diagnostic) -> Option<(String, &'static str)> {
    if diag.code != codes::R022 {
        return None;
    }
    let rest = diag.message.strip_prefix("module `")?;
    let (module, after) = rest.split_once("` of the package `")?;
    let pkg = after.strip_suffix("` is not imported")?;
    let official = IMPLICIT_PACKAGES.iter().copied().find(|p| *p == pkg)?;
    Some((module.to_owned(), official))
}

/// Unqualified `MOVED_NAMES` symbol from `FLICK-T001` (used when `std` has
/// `prelude = false`).
pub(super) fn extract_moved_name(diag: &Diagnostic) -> Option<&str> {
    if diag.code != codes::T001 {
        return None;
    }
    let name = [
        "cannot find value `",
        "cannot find constructor `",
        "unknown type `",
    ]
    .iter()
    .find_map(|prefix| diag.message.strip_prefix(prefix)?.strip_suffix('`'))
    .filter(|name| !name.contains(['.', '`']))?;
    (name_moved_to(name) == Some(STD)).then_some(name)
}

/// Syntax errors (`FLICK-S*`) on any file owned by the project.
pub(super) fn project_syntax_errors(
    diagnostics: &[Diagnostic],
    check_sources: &SourceMap,
    files: &HashMap<PathBuf, &ProjectFile>,
    cwd: &Path,
    out_sources: &mut SourceMap,
) -> Vec<Diagnostic> {
    let mut found = Vec::new();
    for diag in diagnostics {
        if diag.severity != Severity::Error || !diag.code.to_string().starts_with("FLICK-S") {
            continue;
        }
        let Some(path) = diagnostic_path(diag, check_sources, cwd) else {
            continue;
        };
        let Some(file) = files.get(&path) else {
            continue;
        };
        let mut relocated = diag.clone();
        if let Some(span) = diag.span {
            let id = intern_source(out_sources, &file.shown, &file.original);
            relocated.span = Some(Span::new(id, span.start, span.end));
        }
        relocated.related.clear();
        found.push(relocated);
    }
    found
}

/// Reports any official package in the active world that comes from an
/// untrusted source (`FLICK-R016`), refusing to rewrite the project.
pub(super) fn check_untrusted(
    project: &Project,
    manifest_shown: &str,
    manifest_text: &str,
    out_sources: &mut SourceMap,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    for &pkg in IMPLICIT_PACKAGES {
        if !types::is_untrusted_package(pkg) {
            continue;
        }
        let file = intern_source(out_sources, manifest_shown, manifest_text);
        let span = project
            .config
            .dependencies
            .iter()
            .find(|d| d.name == pkg)
            .map_or_else(
                || Span::new(file, 0, 0),
                |d| Span::new(file, d.span.start, d.span.end),
            );
        diagnostics.push(
            Diagnostic::error(
                codes::R016,
                format!(
                    "official package `{pkg}` comes from an untrusted source; \
                     refusing to migrate"
                ),
                span,
            )
            .with_fix(|| {
                (
                    format!(
                        "declare `{pkg}` from an official release, `FLICK_STD_PATH`, or the \
                         compiler checkout before running `flick migrate explicit-std`"
                    ),
                    Vec::new(),
                )
            }),
        );
    }
    diagnostics
}

/// Checks whether any local module collides with an official module provided by
/// `effective_official`, reporting `FLICK-R002` and recording ambiguities.
pub(super) fn check_homonyms(
    local: &BTreeMap<String, LocalModule>,
    effective_official: &[&str],
    files: &HashMap<PathBuf, &ProjectFile>,
    out_sources: &mut SourceMap,
    ambiguities: &mut Vec<Ambiguity>,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    for (module_name, info) in local {
        let Some(owner) = types::official_package_of(module_name) else {
            continue;
        };
        if !effective_official.contains(&owner) {
            continue;
        }
        let text = files
            .get(&info.path)
            .map_or("", |file| file.original.as_str());
        let file_id = intern_source(out_sources, &info.shown, text);
        let span = Span::new(file_id, info.span.0, info.span.1);
        let (line, column) = line_col(text, info.span.0);
        let message = format!(
            "local module `{module_name}` in `{}` collides with official module `{module_name}` \
             of package `{owner}`; refusing unsafe rewrite",
            info.shown
        );
        ambiguities.push(Ambiguity {
            kind: AmbiguityKind::HomonymousModule,
            path: info.shown.clone(),
            line,
            column,
            name: module_name.clone(),
            message: message.clone(),
        });
        diagnostics.push(Diagnostic::error(codes::R002, message, span).with_fix(|| {
            (
                format!(
                    "rename `{}` (for example to `App.{module_name}`) before running \
                         `flick migrate explicit-std`",
                    info.shown
                ),
                Vec::new(),
            )
        }));
    }
    diagnostics
}

/// Checks whether `module` is shadowed by a local declaration or import alias
/// in `shadows`.
pub(super) fn find_shadow<'a>(
    module: &str,
    shadows: &'a BTreeMap<String, ShadowInfo>,
) -> Option<(&'a str, &'a ShadowInfo)> {
    if let Some((key, info)) = shadows.get_key_value(module) {
        return Some((key.as_str(), info));
    }
    let root = module.split('.').next()?;
    let (key, info) = shadows.get_key_value(root)?;
    Some((key.as_str(), info))
}

/// Builds an actionable `FLICK-R010` diagnostic for a shadowed official
/// qualifier and records the ambiguity (once per `(path, qualifier)`).
#[allow(clippy::too_many_arguments)]
pub(super) fn record_shadowing(
    file: &ProjectFile,
    qualifier: &str,
    official_module: &str,
    package: &str,
    use_span: (u32, u32),
    shadow: &ShadowInfo,
    seen: &mut BTreeSet<(PathBuf, String)>,
    out_sources: &mut SourceMap,
    ambiguities: &mut Vec<Ambiguity>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if !seen.insert((file.path.clone(), official_module.to_owned())) {
        return;
    }
    let file_id = intern_source(out_sources, &file.shown, &file.original);
    let span = Span::new(file_id, use_span.0, use_span.1);
    let shadow_span = Span::new(file_id, shadow.span.0, shadow.span.1);
    let (line, column) = line_col(&file.original, use_span.0);
    let leaf = official_module
        .rsplit('.')
        .next()
        .unwrap_or(official_module);
    let message = format!(
        "ambiguous qualifier `{qualifier}` in `{}`: shadows official module `{official_module}` \
         of package `{package}`; skipping unsafe import insertion",
        file.shown
    );
    ambiguities.push(Ambiguity {
        kind: AmbiguityKind::QualifierShadowing,
        path: file.shown.clone(),
        line,
        column,
        name: official_module.to_owned(),
        message: message.clone(),
    });
    diagnostics.push(
        Diagnostic::error(codes::R010, message, span)
            .with_related(shadow_span, shadow.describe(qualifier))
            .with_fix(|| {
                (
                    format!(
                        "rename the shadowing `{qualifier}` binding/alias, or add \
                         `import {official_module} as Std{leaf}` and qualify uses"
                    ),
                    Vec::new(),
                )
            }),
    );
}

/// Inspects a non-`R022` diagnostic (`FLICK-T001` or `FLICK-R005`) on `file` to
/// detect qualifier shadowing (local `type`/`service` or `import Bar as Foo`
/// hiding an official module `Foo`).
#[allow(clippy::too_many_arguments)]
pub(super) fn check_shadowed_use(
    diag: &Diagnostic,
    file: &ProjectFile,
    text: &str,
    shadows: &BTreeMap<String, ShadowInfo>,
    stages_by_class: bool,
    seen: &mut BTreeSet<(PathBuf, String)>,
    out_sources: &mut SourceMap,
    ambiguities: &mut Vec<Ambiguity>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let Some(span) = diag.span else {
        return;
    };
    let use_span = (span.start, span.end);

    if diag.code == codes::T001 {
        if let Some((qual, member)) = parse_service_missing_op(&diag.message)
            && let Some(shadow) = shadows.get(qual)
            && let Some(pkg) = types::official_package_of(qual)
            && official_exports(qual, member, stages_by_class)
        {
            record_shadowing(
                file,
                qual,
                qual,
                pkg,
                use_span,
                shadow,
                seen,
                out_sources,
                ambiguities,
                diagnostics,
            );
            return;
        }
        if let Some(qual) = diag
            .message
            .strip_prefix('`')
            .and_then(|s| s.strip_suffix("` is a type, not a module or a service"))
            && let Some(shadow) = shadows.get(qual)
            && let Some(pkg) = types::official_package_of(qual)
        {
            let slice = text
                .get(span.start as usize..span.end as usize)
                .unwrap_or("");
            let member = slice.strip_prefix(&format!("{qual}."));
            if member.is_none_or(|m| official_exports(qual, m, stages_by_class)) {
                record_shadowing(
                    file,
                    qual,
                    qual,
                    pkg,
                    use_span,
                    shadow,
                    seen,
                    out_sources,
                    ambiguities,
                    diagnostics,
                );
            }
            return;
        }
    }

    if (diag.code == codes::R004 || diag.code == codes::R005 || diag.code == codes::T001)
        && let Some((imported_mod, member)) = parse_not_exported(&diag.message)
    {
        for (alias, shadow) in shadows {
            let ShadowKind::ImportAlias(target) = &shadow.kind else {
                continue;
            };
            if (target == imported_mod || alias == imported_mod)
                && let Some(pkg) = types::official_package_of(alias)
                && official_exports(alias, member, stages_by_class)
            {
                record_shadowing(
                    file,
                    alias,
                    alias,
                    pkg,
                    use_span,
                    shadow,
                    seen,
                    out_sources,
                    ambiguities,
                    diagnostics,
                );
                return;
            }
        }
    }
}

fn parse_service_missing_op(message: &str) -> Option<(&str, &str)> {
    let rest = message.strip_prefix("service `")?;
    let (qual, after) = rest.split_once("` has no operation `")?;
    let member = after.strip_suffix('`')?;
    Some((qual, member))
}

fn parse_not_exported(message: &str) -> Option<(&str, &str)> {
    let rest = message.strip_prefix('`')?;
    for sep in [
        "` does not export type `",
        "` does not export constructor `",
        "` does not export `",
    ] {
        if let Some((module, after)) = rest.split_once(sep) {
            return Some((module, after.strip_suffix('`')?));
        }
    }
    None
}

/// Checks whether built-in official module `module` exports `member`; returns
/// `true` if `module` is not loaded in the current world (conservative fallback).
fn official_exports(module: &str, member: &str, stages_by_class: bool) -> bool {
    let Some(interface) = types::builtins_of(stages_by_class)
        .iter()
        .find(|i| i.module == module)
    else {
        return true;
    };
    [Namespace::Value, Namespace::Type, Namespace::Constructor]
        .into_iter()
        .any(|ns| interface.find(ns, member).is_some())
        || interface.modules.contains_key(member)
}

pub(super) fn intern_source(sources: &mut SourceMap, shown: &str, text: &str) -> FileId {
    sources
        .intern_bytes(shown.to_owned(), text.as_bytes().to_vec())
        .0
}
