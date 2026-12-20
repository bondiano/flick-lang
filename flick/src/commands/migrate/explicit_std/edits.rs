//! Manifest edits, deduplicated/sorted source import edits, and human/JSON
//! reports for `flick migrate explicit-std`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_core::DEFAULT_STD_VERSION;
use flick_core::resolve::{self, Import, ItemKind};
use flick_core::source::FileId;
use flick_core::syntax::{self, kind::SyntaxKind as K};
use serde_json::json;

use super::diagnostics::Ambiguity;
use crate::commands::manifest;

/// Applies newly required direct official dependencies (already ordered in
/// `IMPLICIT_PACKAGES` order) to `original` `flick.toml` text without touching
/// existing entries.
pub(super) fn plan_manifest(original: &str, added: &[&'static str]) -> String {
    let mut text = original.to_owned();
    for &pkg in added {
        let line = format!("{pkg} = \"{DEFAULT_STD_VERSION}\"");
        text = manifest::add(&text, pkg, &line);
    }
    text
}

/// Planned source file edit (final text + human-readable import lines added).
pub(super) struct SourcePlan {
    pub shown: String,
    pub original: String,
    pub migrated: String,
    pub imports: Vec<String>,
}

/// Computes the updated source text and added import descriptions for a single
/// `.fl` file, returning `None` if no edit is needed.
pub(super) fn plan_source_imports(
    original: &str,
    missing_modules: &BTreeSet<String>,
    missing_base_names: &BTreeSet<String>,
) -> Option<(String, Vec<String>)> {
    let parse = syntax::parse(original, FileId::default()).into_module();
    let mod_syntax = resolve::module_syntax(&parse.tree, original, FileId::default());

    let mut new_lines: BTreeMap<String, String> = BTreeMap::new();
    for module in missing_modules {
        let already = mod_syntax
            .imports
            .iter()
            .any(|imp| imp.module == *module && imp.alias.is_none());
        if !already {
            new_lines.insert(module.clone(), format!("import {module}"));
        }
    }

    let mut replacements: Vec<(usize, usize, String)> = Vec::new();
    let mut descriptions: Vec<String> = Vec::new();

    let base_items = format_base_items(missing_base_names);
    if !base_items.is_empty() {
        let existing_base = mod_syntax
            .imports
            .iter()
            .find(|imp| imp.module == "Std.Base" && imp.alias.is_none());
        if let Some(existing) = existing_base {
            if let Some((range, replaced, desc)) =
                merge_base_import(&parse.tree, original, existing, &base_items)
            {
                replacements.push((range.0, range.1, replaced));
                descriptions.push(desc);
            }
        } else {
            let line = format!("import Std.Base exposing ({})", base_items.join(", "));
            new_lines.insert("Std.Base".to_owned(), line);
        }
    }

    if !new_lines.is_empty() {
        let lines: Vec<String> = new_lines.into_values().collect();
        descriptions.extend(lines.iter().cloned());
        let joined = lines.join("\n");
        let edit = resolve::import_line_edit(&parse.tree, FileId::default(), &joined);
        replacements.push((
            edit.span.start as usize,
            edit.span.end as usize,
            edit.replacement,
        ));
    }

    if replacements.is_empty() {
        return None;
    }

    replacements.sort_by_key(|(start, end, _)| (*start, *end));
    let mut out = String::with_capacity(original.len() + 64);
    let mut cursor = 0;
    for (start, end, replacement) in replacements {
        if start < cursor || end > original.len() {
            return None;
        }
        out.push_str(&original[cursor..start]);
        out.push_str(&replacement);
        cursor = end;
    }
    out.push_str(&original[cursor..]);
    if out == original {
        return None;
    }
    descriptions.sort();
    Some((out, descriptions))
}

/// Formats `MOVED_NAMES` entries into sorted, deduplicated `Std.Base` exposing
/// items (collapsing class + method pairs into `Class(..)` and `TimeoutError`
/// into `TimeoutError(..)`).
fn format_base_items(names: &BTreeSet<String>) -> Vec<String> {
    const CLASS_METHODS: &[(&str, &[&str])] = &[
        ("Into", &["into"]),
        ("Foldable", &["fold", "fold_map"]),
        ("Traversable", &["traverse"]),
        ("Semigroup", &["combine"]),
        ("Monoid", &["empty"]),
    ];

    let mut items = BTreeSet::new();
    let mut covered_methods = BTreeSet::new();
    for &(class, methods) in CLASS_METHODS {
        if names.contains(class) && methods.iter().any(|m| names.contains(*m)) {
            items.insert(format!("{class}(..)"));
            for &method in methods {
                covered_methods.insert(method);
            }
        }
    }
    for name in names {
        if covered_methods.contains(name.as_str()) {
            continue;
        }
        if name == "TimeoutError" {
            items.insert("TimeoutError(..)".to_owned());
        } else if !CLASS_METHODS
            .iter()
            .any(|(class, _)| *class == name && items.contains(&format!("{class}(..)")))
        {
            items.insert(name.clone());
        }
    }
    items.into_iter().collect()
}

/// Merges `new_items` into an existing `import Std.Base` declaration if any are
/// not already exposed.
fn merge_base_import(
    tree: &syntax::cst::Node,
    text: &str,
    existing: &Import,
    new_items: &[String],
) -> Option<((usize, usize), String, String)> {
    if existing.exposing.iter().any(|i| i.kind == ItemKind::All) {
        return None;
    }
    let already_exposed = |candidate: &str| {
        let base = candidate.strip_suffix("(..)").unwrap_or(candidate);
        existing.exposing.iter().any(|item| {
            if candidate.ends_with("(..)") {
                item.name == base && item.kind == ItemKind::ConAll
            } else {
                item.name == base
                    || (item.kind == ItemKind::ConAll && method_of_class(&item.name, base))
            }
        })
    };
    let missing: Vec<&String> = new_items
        .iter()
        .filter(|item| !already_exposed(item))
        .collect();
    if missing.is_empty() {
        return None;
    }

    let entry = tree
        .nodes()
        .filter(|n| n.kind == K::ImportDecl)
        .flat_map(|n| resolve::import_entries(n, text))
        .find(|e| e.path.range() == (existing.span.start, existing.span.end))?;
    let (target_start, target_end) = entry.owner().range();
    let mut merged: BTreeSet<String> = existing
        .exposing
        .iter()
        .map(|item| match item.kind {
            ItemKind::ConAll => format!("{}(..)", item.name),
            ItemKind::All => "..".to_owned(),
            ItemKind::Value | ItemKind::Con => item.name.clone(),
        })
        .collect();
    for item in missing {
        if let Some(base) = item.strip_suffix("(..)") {
            merged.remove(base);
        }
        merged.insert(item.clone());
    }
    let items: Vec<String> = merged.into_iter().collect();
    let replaced = if entry.item.is_some() {
        let sub_text = entry.path.text(text);
        let sub = sub_text.trim();
        let alias = entry
            .explicit_alias
            .map_or(String::new(), |a| format!(" as {a}"));
        format!("{sub}{alias} exposing ({})", items.join(", "))
    } else {
        let alias = entry
            .explicit_alias
            .map_or(String::new(), |a| format!(" as {a}"));
        format!("import Std.Base{alias} exposing ({})", items.join(", "))
    };
    let current = &text[target_start as usize..target_end as usize];
    if current == replaced {
        return None;
    }
    Some((
        (target_start as usize, target_end as usize),
        replaced.clone(),
        replaced,
    ))
}

fn method_of_class(class: &str, method: &str) -> bool {
    matches!(
        (class, method),
        ("Into", "into")
            | ("Foldable", "fold" | "fold_map")
            | ("Traversable", "traverse")
            | ("Semigroup", "combine")
            | ("Monoid", "empty")
            | ("TimeoutError", "TimeoutError")
    )
}

/// Summary data rendered to stdout in human or `--json` mode.
pub(super) struct Report<'a> {
    pub write: bool,
    pub manifest_shown: &'a str,
    pub added_packages: &'a [&'static str],
    pub manifest_written: bool,
    pub lockfile_shown: &'a str,
    pub lockfile_updated: bool,
    pub files: &'a [SourcePlan],
    pub written_files: &'a [String],
    pub ambiguities: &'a [Ambiguity],
}

pub(super) fn human_report(report: &Report<'_>) -> String {
    let mut out = String::new();
    let nothing = report.added_packages.is_empty()
        && report.files.is_empty()
        && report.ambiguities.is_empty();
    if nothing {
        return "nothing to migrate: explicit dependencies and imports are already up to date\n"
            .to_owned();
    }

    if !report.added_packages.is_empty() {
        let _ = writeln!(out, "{}", report.manifest_shown);
        for pkg in report.added_packages {
            let _ = writeln!(
                out,
                "  add `{pkg} = \"{DEFAULT_STD_VERSION}\"` to `[dependencies]`"
            );
        }
    }

    for file in report.files {
        let _ = writeln!(out, "{}", file.shown);
        for line in &file.imports {
            let _ = writeln!(out, "  add `{line}`");
        }
    }

    for ambiguity in report.ambiguities {
        let _ = writeln!(
            out,
            "{}:{}:{} {}",
            ambiguity.path, ambiguity.line, ambiguity.column, ambiguity.message
        );
    }

    let dep_count = report.added_packages.len();
    let import_count: usize = report.files.iter().map(|f| f.imports.len()).sum();
    let total_written = report.written_files.len() + usize::from(report.manifest_written);
    if report.write {
        let lock_note = if report.lockfile_updated {
            format!(", updated `{}`", report.lockfile_shown)
        } else {
            String::new()
        };
        let _ = writeln!(
            out,
            "added {dep_count} dependencies and {import_count} imports; wrote {total_written} files{lock_note}"
        );
    } else {
        let _ = writeln!(
            out,
            "{dep_count} dependencies and {import_count} imports to add; run with `--write` to apply"
        );
    }
    out
}

pub(super) fn json_report(report: &Report<'_>) -> String {
    let added: Vec<_> = report
        .added_packages
        .iter()
        .map(|pkg| json!({ "package": pkg, "version": DEFAULT_STD_VERSION }))
        .collect();
    let files: Vec<_> = report
        .files
        .iter()
        .map(|file| {
            json!({
                "path": file.shown,
                "imports": file.imports,
                "written": report.written_files.iter().any(|w| w == &file.shown),
            })
        })
        .collect();
    let ambiguities: Vec<_> = report
        .ambiguities
        .iter()
        .map(|a| {
            json!({
                "kind": a.kind.as_str(),
                "path": a.path,
                "line": a.line,
                "column": a.column,
                "name": a.name,
                "message": a.message,
            })
        })
        .collect();
    let mut written: Vec<String> = Vec::new();
    if report.manifest_written {
        written.push(report.manifest_shown.to_owned());
    }
    if report.lockfile_updated {
        written.push(report.lockfile_shown.to_owned());
    }
    written.extend(report.written_files.iter().cloned());

    let mut out = json!({
        "dry_run": !report.write,
        "manifest": {
            "path": report.manifest_shown,
            "added": added,
            "written": report.manifest_written,
        },
        "lockfile": {
            "path": report.lockfile_shown,
            "updated": report.lockfile_updated,
        },
        "files": files,
        "ambiguities": ambiguities,
        "written": written,
    })
    .to_string();
    out.push('\n');
    out
}
