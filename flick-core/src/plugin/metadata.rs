//! Host-side validation of [`flick_plugin::PluginMetadata`] declared by
//! plugins. First-party `std` may declare compiler-owned diagnostic codes;
//! external plugins cannot declare `own_codes`, collide with `std` or `result`
//! heads, or supply malformed head/watch/derive specifications.

use std::collections::HashSet;

use flick_plugin::{AttributeSpec, HeadSpec, PluginMetadata};
use fln_literals::{is_valid_con, is_valid_ident, is_valid_module_name};

use super::first_party;
use crate::diagnostics::codes::{self, Code};
use crate::iface;
use crate::syntax::HeadCatalog;
use crate::types::is_reserved_core_attribute;

/// A single validation problem in a plugin's [`PluginMetadata`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MetadataIssue {
    pub code: Code,
    pub message: String,
}

/// Validates `metadata` declared by the plugin of `package`.
#[must_use]
pub fn validate(
    package: &str,
    metadata: &PluginMetadata,
    std_catalog: &HeadCatalog,
) -> Vec<MetadataIssue> {
    let mut issues = Vec::new();
    let is_std = package == first_party::PACKAGE;

    if !is_std && !metadata.own_codes.is_empty() {
        issues.push(MetadataIssue {
            code: codes::P036,
            message: format!(
                "plugin `{package}` declares `own_codes` ({}), which is reserved for `{}`",
                metadata.own_codes.join(", "),
                first_party::PACKAGE
            ),
        });
    }

    let mut seen_heads = HashSet::new();
    for spec in &metadata.heads {
        validate_head(
            package,
            is_std,
            spec,
            std_catalog,
            &mut seen_heads,
            &mut issues,
        );
    }

    let mut seen_watch = HashSet::new();
    for entry in &metadata.watch {
        if !is_watched(entry) {
            issues.push(MetadataIssue {
                code: codes::P036,
                message: format!(
                    "plugin `{package}` declared invalid watched name `{entry}`: expected `Module.name`, `*.name`, `Module.Service`, `@maker`, or `@cell`"
                ),
            });
        } else if !seen_watch.insert(entry.as_str()) {
            issues.push(MetadataIssue {
                code: codes::P036,
                message: format!(
                    "plugin `{package}` declared duplicate watched name `{entry}` in metadata"
                ),
            });
        }
    }

    let mut seen_derives = HashSet::new();
    for derive in &metadata.derives {
        if !is_qualified_type(derive) {
            issues.push(MetadataIssue {
                code: codes::P036,
                message: format!(
                    "plugin `{package}` declared invalid derive class `{derive}`: expected a qualified name such as `Module.Class`"
                ),
            });
        } else if !seen_derives.insert(derive.as_str()) {
            issues.push(MetadataIssue {
                code: codes::P036,
                message: format!(
                    "plugin `{package}` declared duplicate derive class `{derive}` in metadata"
                ),
            });
        }
    }

    let mut seen_attributes = HashSet::new();
    for spec in &metadata.attributes {
        validate_attribute(package, is_std, spec, &mut seen_attributes, &mut issues);
    }

    let mut seen_projections = HashSet::new();
    for schema in &metadata.projections {
        if !is_valid_projection_schema(schema) {
            issues.push(MetadataIssue {
                code: codes::P036,
                message: format!(
                    "plugin `{package}` declared invalid projection schema `{schema}`: expected a dot-separated lowercase schema name such as `pkg.facts`"
                ),
            });
        } else if is_reserved_projection_schema(schema) {
            issues.push(MetadataIssue {
                code: codes::P044,
                message: format!(
                    "plugin `{package}` cannot declare projection schema `{schema}`: it is reserved by the compiler frontend"
                ),
            });
        } else if !seen_projections.insert(schema.as_str()) {
            issues.push(MetadataIssue {
                code: codes::P036,
                message: format!(
                    "plugin `{package}` declared duplicate projection schema `{schema}` in metadata"
                ),
            });
        }
    }

    issues
}

/// Compiler-owned projection schemas that plugins cannot emit.
const RESERVED_PROJECTION_SCHEMAS: &[&str] = &[
    "flick.javascript",
    "flick.typescript",
    "flick.go",
    "flick.interface",
];

/// Whether `schema` is a valid reverse-domain / namespaced projection schema
/// name: at least two dot-separated lowercase ASCII segments (such as
/// `flick.ui` or `acme.metrics`).
#[must_use]
pub fn is_valid_projection_schema(schema: &str) -> bool {
    let mut count = 0usize;
    for segment in schema.split('.') {
        count += 1;
        let Some(first) = segment.bytes().next() else {
            return false;
        };
        if !first.is_ascii_lowercase()
            || segment.ends_with('-')
            || segment.contains("--")
            || !segment
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'-' | b'_'))
        {
            return false;
        }
    }
    count >= 2
}

/// Whether `schema` is reserved for the compiler's own frontend projections.
#[must_use]
pub fn is_reserved_projection_schema(schema: &str) -> bool {
    RESERVED_PROJECTION_SCHEMAS.contains(&schema)
}

/// Whether `version` is a strict `major.minor.patch` `SemVer` release string
/// (non-negative integers without leading zeros).
#[must_use]
pub fn is_valid_projection_version(version: &str) -> bool {
    let mut parts = version.split('.');
    let valid_num = |s: &str| {
        !s.is_empty()
            && s.bytes().all(|b| b.is_ascii_digit())
            && (s == "0" || !s.starts_with('0'))
            && s.parse::<u64>().is_ok()
    };
    matches!(
        (parts.next(), parts.next(), parts.next(), parts.next()),
        (Some(major), Some(minor), Some(patch), None)
            if valid_num(major) && valid_num(minor) && valid_num(patch)
    )
}

fn validate_attribute<'a>(
    package: &str,
    is_std: bool,
    spec: &'a AttributeSpec,
    seen_attributes: &mut HashSet<&'a str>,
    issues: &mut Vec<MetadataIssue>,
) {
    if !is_valid_attribute_name(&spec.name) {
        issues.push(MetadataIssue {
            code: codes::P036,
            message: format!(
                "plugin `{package}` declared invalid attribute `@{}`: expected `name` or `namespace.name` of lowercase identifiers",
                spec.name
            ),
        });
        return;
    }
    if is_reserved_core_attribute(&spec.name) {
        issues.push(MetadataIssue {
            code: codes::P044,
            message: format!(
                "plugin `{package}` cannot declare attribute `@{}`: `@{}` is a built-in compiler attribute",
                spec.name, spec.name
            ),
        });
        return;
    }
    if !is_std
        && first_party::metadata()
            .attributes
            .iter()
            .any(|a| a.name == spec.name)
    {
        issues.push(MetadataIssue {
            code: codes::P044,
            message: format!(
                "`@{}` is an attribute of `{}`'s plugin, which every module has, so the plugin of `{package}` cannot declare it",
                spec.name,
                first_party::PACKAGE
            ),
        });
        return;
    }
    if !seen_attributes.insert(spec.name.as_str()) {
        issues.push(MetadataIssue {
            code: codes::P036,
            message: format!(
                "plugin `{package}` declared duplicate attribute `@{}` in metadata",
                spec.name
            ),
        });
    }
    if spec.targets.is_empty() {
        issues.push(MetadataIssue {
            code: codes::P036,
            message: format!(
                "plugin `{package}` declared attribute `@{}` with no targets",
                spec.name
            ),
        });
    } else {
        let mut seen_targets = HashSet::new();
        if spec.targets.iter().any(|t| !seen_targets.insert(*t)) {
            issues.push(MetadataIssue {
                code: codes::P036,
                message: format!(
                    "plugin `{package}` declared attribute `@{}` with duplicate targets",
                    spec.name
                ),
            });
        }
    }
}

/// Whether `name` is `ident` or `namespace.ident`, each segment a valid lowercase word.
fn is_valid_attribute_name(name: &str) -> bool {
    match name.split_once('.') {
        Some((ns, attr)) => !attr.contains('.') && is_valid_word(ns) && is_valid_word(attr),
        None => is_valid_word(name),
    }
}

fn validate_head<'a>(
    package: &str,
    is_std: bool,
    spec: &'a HeadSpec,
    std_catalog: &HeadCatalog,
    seen_heads: &mut HashSet<&'a str>,
    issues: &mut Vec<MetadataIssue>,
) {
    if spec.head == "result" {
        issues.push(MetadataIssue {
            code: codes::P044,
            message: format!(
                "plugin `{package}` cannot declare head `result`: `result` is a built-in block head (`result {{ … }}`)"
            ),
        });
        return;
    }
    if !is_valid_ident(&spec.head) {
        issues.push(MetadataIssue {
            code: codes::P036,
            message: format!(
                "plugin `{package}` declared invalid block head `{}`: expected a lowercase non-keyword identifier",
                spec.head
            ),
        });
        return;
    }
    if !is_std && std_catalog.is_implicit(&spec.head) {
        issues.push(MetadataIssue {
            code: codes::P044,
            message: format!(
                "`{}` is a head of `{}`'s plugin, which every module has, so the plugin of `{package}` cannot declare it",
                spec.head,
                first_party::PACKAGE
            ),
        });
        return;
    }
    if !seen_heads.insert(spec.head.as_str()) {
        issues.push(MetadataIssue {
            code: codes::P036,
            message: format!(
                "plugin `{package}` declared duplicate block head `{}` in metadata",
                spec.head
            ),
        });
    }
    if !is_valid_module_name(&spec.module) {
        issues.push(MetadataIssue {
            code: codes::P036,
            message: format!(
                "plugin `{package}` declared head `{}` with invalid module `{}`: expected a capitalized module path",
                spec.head, spec.module
            ),
        });
    }
    if spec.top && spec.bare {
        issues.push(MetadataIssue {
            code: codes::P036,
            message: format!(
                "plugin `{package}` declared head `{}` with both `top` and `bare`, which are contradictory",
                spec.head
            ),
        });
    }
    let mut seen_decls = HashSet::new();
    for word in &spec.declarations {
        if !is_valid_word(word) {
            issues.push(MetadataIssue {
                code: codes::P036,
                message: format!(
                    "plugin `{package}` declared head `{}` with invalid declaration keyword `{word}`",
                    spec.head
                ),
            });
        } else if !seen_decls.insert(word.as_str()) {
            issues.push(MetadataIssue {
                code: codes::P036,
                message: format!(
                    "plugin `{package}` declared head `{}` with duplicate declaration keyword `{word}`",
                    spec.head
                ),
            });
        }
    }
}

/// Whether `word` is a non-empty lowercase/underscore ASCII word (keywords like
/// `type` or `fn` are allowed as declaration second-words such as `refined type`).
fn is_valid_word(word: &str) -> bool {
    word.starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
        && word.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// Whether `name` is a qualified type/class name (`Module.Class` or `A.B.Class`).
fn is_qualified_type(name: &str) -> bool {
    name.contains('.') && is_valid_module_name(name)
}

/// Whether `watched` names what a plugin is told of: a value of a module
/// (`Jobs.Pending.queue`, or `*.parse` for the name of any module), a service
/// (`Store.Read`), or a tag the compiler follows (`@maker`, `@cell`).
#[must_use]
pub fn is_watched(watched: &str) -> bool {
    if let Some(tag) = watched.strip_prefix('@') {
        return tag == iface::MAKER || tag == iface::CELL;
    }
    let Some((module, name)) = watched.rsplit_once('.') else {
        return false;
    };
    (is_valid_word(name) || is_valid_con(name)) && (module == "*" || is_valid_module_name(module))
}

#[cfg(test)]
#[path = "metadata_tests.rs"]
mod tests;
