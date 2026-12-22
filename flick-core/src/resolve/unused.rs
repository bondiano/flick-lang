//! Imports nothing uses, and local names nothing refers to.

use std::cell::LazyCell;
use std::collections::HashSet;

use flick_backend_support::suites::companion_of;

use super::scope::Scope;
use super::syntax::{Import, Item, ItemKind};
use super::uses::{Reference, Unused};
use super::{Interface, Module};
use crate::diagnostics::{Code, Diagnostic, Edit, Severity, codes};
use crate::plugin::first_party;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::{KEYWORDS, SyntaxKind as K};
use crate::types::implicit_package_of;

/// Warnings for local names bound and never used.
pub(super) fn unused_locals(
    unused: &[Unused],
    module: &Module,
) -> impl Iterator<Item = Diagnostic> {
    // Collect potential collisions once, and only for a multi-site fix.
    let taken = LazyCell::new(move || {
        module
            .tree
            .tokens()
            .into_iter()
            .filter(|t| t.kind == K::Ident)
            .map(|t| t.text(module.text))
            .collect::<HashSet<_>>()
    });
    // The walker releases every pattern's binders together, in source order.
    let locals = unused
        .chunk_by(|a, b| a.pattern == b.pattern)
        .flat_map(|pattern| pattern.iter().map(move |u| (u, pattern)));
    locals.map(move |(u, pattern)| {
        if let Some(removal) = u.needless_mut {
            let message = format!("`{}` is never assigned, so it needs no `mut`", u.name);
            let diagnostic = warning(codes::R020, message, u.span);
            if !u.mut_fix {
                return diagnostic;
            }
            return diagnostic.with_safe_fix(|| {
                let edit = Edit {
                    span: removal,
                    replacement: String::new(),
                };
                ("remove `mut`", vec![edit])
            });
        }
        let diagnostic = warning(codes::R013, format!("`{}` is never used", u.name), u.span);
        if u.written {
            return diagnostic;
        }
        diagnostic.with_fix(|| {
            // Keep the warning on each occurrence, but never rename just one
            // alternative. A repeated binder must not capture an existing `_x`.
            let sites = pattern.iter().filter(|other| other.name == u.name);
            let mut name = format!("_{}", u.name);
            let grouped = sites.clone().nth(1).is_some();
            if grouped {
                let mut suffix = 2;
                while taken.contains(name.as_str()) {
                    name = format!("_{}{suffix}", u.name);
                    suffix += 1;
                }
            }
            let message = if u.punned && !grouped {
                format!("bind it as `{} = {name}`", u.name)
            } else {
                format!("rename it `{name}` if it is unused on purpose")
            };
            let edits = sites
                .map(|site| {
                    if site.punned {
                        Edit {
                            span: site.span,
                            replacement: format!("{} = {name}", site.name),
                        }
                    } else if grouped {
                        Edit {
                            span: site.span,
                            replacement: name.clone(),
                        }
                    } else {
                        Edit {
                            span: Span::new(site.span.file, site.span.start, site.span.start),
                            replacement: "_".to_owned(),
                        }
                    }
                })
                .collect();
            (message, edits)
        })
    })
}

/// Premise binders unused in the proof, its goal and later premises.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn unused_proof_premises(
    module: &Module,
    proof: &Node,
    used: &HashSet<(u32, u32)>,
) -> Vec<Diagnostic> {
    proof
        .nodes()
        .filter(|n| n.kind == K::Params)
        .flat_map(Node::nodes)
        .filter(|n| n.kind == K::Premise)
        .flat_map(Node::nodes)
        .filter(|n| n.kind == K::VarPat)
        .flat_map(Node::child_tokens)
        .filter(|t| t.kind == K::Ident && t.end <= module.generated)
        .filter_map(|t| {
            let name = t.text(module.text);
            if used.contains(&(t.start, t.end)) || name.starts_with('_') {
                return None;
            }
            let span = Span::new(module.file, t.start, t.end);
            Some(warning(
                codes::T092,
                format!("premise `{name}` is never used"),
                span,
            ))
        })
        .collect()
}

fn packed_paths(node: &Node, text: &str, out: &mut Vec<String>) {
    if matches!(node.kind, K::PackExpr | K::ModuleNominalMember)
        && let Some(path) = node.nodes().find(|n| n.kind == K::ModulePath)
    {
        out.push(path.text(text).split_whitespace().collect());
    }
    for child in node.nodes() {
        packed_paths(child, text, out);
    }
}

/// Whether a type-level expression in `node` takes the module's `Truth`,
/// which an `if`, a comparison and `&&` of indices use without naming it.
fn takes_truth(node: &Node) -> bool {
    let compares = || {
        node.child_tokens().any(|t| {
            matches!(
                t.kind,
                K::Lt | K::Le | K::Gt | K::Ge | K::EqEq | K::NotEq | K::AndAnd | K::OrOr
            )
        })
    };
    node.kind == K::IfType
        || (node.kind == K::BinaryType && compares())
        || node.nodes().any(takes_truth)
}

fn module_expression_paths(node: &Node, text: &str, out: &mut Vec<String>) {
    if node.kind == K::ModulePath {
        out.push(node.text(text).split_whitespace().collect());
    }
    for child in node.nodes() {
        module_expression_paths(child, text, out);
    }
}

fn used_qualifiers<'a>(references: &'a [Reference], packed: &'a [String]) -> HashSet<&'a str> {
    let mut qualifiers = HashSet::new();
    for q in references
        .iter()
        .filter_map(|r| r.qualifier.as_deref())
        .chain(packed.iter().map(String::as_str))
    {
        for (i, _) in q.match_indices('.') {
            qualifiers.insert(&q[..i]);
        }
        qualifiers.insert(q);
    }
    qualifiers
}

impl Scope<'_> {
    /// Warnings for imports, and names they expose, that no reference and no
    /// export of the module uses.
    pub fn unused_imports(&self, references: &[Reference], diagnostics: &mut Vec<Diagnostic>) {
        let module = self.module();
        // `extend`, not `collect`: collecting compiles a sort of `&str` into the wasm compiler.
        let mut names: HashSet<&str> = HashSet::new();
        names.extend(
            references
                .iter()
                .filter(|r| r.qualifier.is_none())
                .map(|r| r.name.as_str()),
        );
        // a re-export uses the name too
        let header = module.syntax.header.as_ref();
        names.extend(
            header
                .and_then(|h| h.exposing.as_ref())
                .into_iter()
                .flatten()
                .map(|i| i.name.as_str()),
        );
        if takes_truth(module.tree) {
            names.insert("Truth");
        }
        // `M.S.op` uses the import `M` too: count each prefix of a qualifier
        let mut packed = Vec::new();
        packed_paths(module.tree, module.text, &mut packed);
        if let Some(header) = &module.syntax.header {
            if let Some(body) = &header.body {
                module_expression_paths(body, module.text, &mut packed);
            }
            if let Some(target) = &header.materialized_body {
                packed.push(target.clone());
            }
            // `exposing (module M)` uses the import that gives `M`
            packed.extend(header.modules.iter().map(|(m, _)| m.clone()));
        }
        for application in &module.syntax.applications {
            module_expression_paths(&application.expression, module.text, &mut packed);
            packed.push(application.template.clone());
            packed.extend(application.arguments.iter().cloned());
            if names.contains(application.name.as_str()) {
                packed.push(application.name.clone());
            }
        }
        let qualifiers = used_qualifiers(references, &packed);
        // `T.member`, a companion, uses the type `T`
        names.extend(qualifiers.iter().filter(|q| !q.contains('.')));
        let mut whole_unused: Vec<&Import> = Vec::new();
        for (import, interface) in self.imports() {
            if synthetic_import(module, import) {
                continue;
            }
            let Some(interface) = interface else {
                continue;
            };
            let unused: Vec<&Item> = import
                .exposing
                .iter()
                .filter(|item| !used(item, interface, &names))
                .collect();
            // every module has the heads of std's plugin: an import of one is
            // needed only for a block it lets the module write without `{`
            let of_std = implicit_package_of(&import.module).is_some_and(first_party::has_plugin);
            let needless: Vec<&Item> = (import.plugins.iter())
                .filter(|p| of_std && first_party::head_catalog().is_implicit(&p.name))
                .filter(|p| !module.syntax.bodiless.contains(&p.name))
                .collect();
            // blocks of the plugins it exposes use it
            let whole =
                unused.len() == import.exposing.len() && needless.len() == import.plugins.len();
            if !qualifiers.contains(import.qualifier())
                && !qualifiers.contains(import.module.as_str())
                && !self.reexport_used(interface, &|q| qualifiers.contains(q))
                && whole
            {
                // importing a module brings its instances, which may be the point
                if interface
                    .instances
                    .iter()
                    .any(|i| i.module == import.module)
                {
                    // the import stays for them; a head of std still goes
                    for item in needless {
                        diagnostics.push(needless_head(module.text, import, item));
                    }
                } else {
                    whole_unused.push(import);
                }
                continue;
            }
            for item in unused {
                // Synthesized imports have no separate source `exposing`
                // clause, so they have no user-editable item to diagnose.
                if item.span == import.span {
                    continue;
                }
                diagnostics.push(unused_item(module.text, import, item));
            }
            for item in needless {
                diagnostics.push(needless_head(module.text, import, item));
            }
        }
        let unused_spans: HashSet<(u32, u32)> = whole_unused
            .iter()
            .map(|i| (i.span.start, i.span.end))
            .collect();
        diagnostics.extend(
            whole_unused
                .into_iter()
                .map(|i| unused_import(module, i, &unused_spans)),
        );
    }
}

fn synthetic_import(module: &Module, import: &Import) -> bool {
    import.module.starts_with("$scope:")
        || import.module.starts_with("$lexical:")
        || companion_of(module.name) == Some(import.module.as_str())
        || module
            .syntax
            .applications
            .iter()
            .any(|application| import.module == format!("{}.{}", module.name, application.name))
}

fn used(item: &Item, interface: &Interface, names: &HashSet<&str>) -> bool {
    match item.kind {
        // a module that did not parse in full may give any name it lost
        ItemKind::All | ItemKind::ConAll if interface.incomplete => true,
        ItemKind::All => interface
            .exports
            .iter()
            .any(|e| names.contains(e.entity.name.as_str())),
        ItemKind::ConAll => {
            names.contains(item.name.as_str())
                || interface
                    .members(&item.name)
                    .any(|m| names.contains(m.entity.name.as_str()))
        }
        ItemKind::Value | ItemKind::Con => names.contains(item.name.as_str()),
    }
}

fn warning(code: Code, message: String, span: Span) -> Diagnostic {
    Diagnostic::new(code, Severity::Warning, message).with_span(span)
}

fn unused_import(
    module: &Module,
    import: &Import,
    unused_spans: &HashSet<(u32, u32)>,
) -> Diagnostic {
    let d = warning(
        codes::R012,
        format!("`{}` is imported but never used", import.module),
        import.span,
    );
    let decl = module.tree.nodes().find(|n| {
        n.kind == K::ImportDecl
            && n.range().0 <= import.span.start
            && import.span.end <= n.range().1
    });
    match decl {
        Some(decl) => {
            if let Some(group) = decl.nodes().find(|n| n.kind == K::ImportGroup) {
                let items: Vec<&Node> = group.nodes().filter(|n| n.kind == K::ImportItem).collect();
                let all_unused = items.iter().all(|item| {
                    item.nodes()
                        .find(|n| n.kind == K::ModulePath)
                        .is_some_and(|p| unused_spans.contains(&p.range()))
                });
                if !all_unused
                    && let Some(item) = items.iter().copied().find(|i| {
                        i.range().0 <= import.span.start && import.span.end <= i.range().1
                    })
                {
                    let (start, end) = group_item_removal(module.text, item.range());
                    let label = module.text[import.span.start as usize..import.span.end as usize]
                        .trim()
                        .to_owned();
                    return d.with_fix(|| {
                        (
                            format!("remove `{label}` from the import"),
                            vec![Edit {
                                span: Span::new(import.span.file, start, end),
                                replacement: String::new(),
                            }],
                        )
                    });
                }
            }
            let (start, end) = decl.range();
            let end = end + u32::from(module.text[end as usize..].starts_with('\n'));
            d.with_fix(|| {
                (
                    "remove the import",
                    vec![Edit {
                        span: Span::new(import.span.file, start, end),
                        replacement: String::new(),
                    }],
                )
            })
        }
        None => d,
    }
}

/// The byte range to delete for one `ImportItem` inside a grouped import
/// when at least one sibling item stays.
fn group_item_removal(text: &str, (item_start, item_end): (u32, u32)) -> (u32, u32) {
    let before = &text[..item_start as usize];
    let after = &text[item_end as usize..];
    // Multiline item on its own indented line with trailing comma: drop the whole line.
    let line_start = before.rfind('\n').map_or(0, |i| i + 1);
    let own_line = before[line_start..].bytes().all(|b| b == b' ');
    let gap = after.len() - after.trim_start_matches(' ').len();
    if own_line && after[gap..].starts_with(',') {
        let rest = &after[gap + 1..];
        let trail_spaces = rest.len() - rest.trim_start_matches(' ').len();
        if rest[trail_spaces..].starts_with('\n') {
            return (
                to_u32(line_start),
                item_end + to_u32(gap + 1 + trail_spaces + 1),
            );
        }
    }
    let trimmed_after = after.trim_start();
    if trimmed_after.starts_with(',') {
        let comma_offset = after.len() - trimmed_after.len();
        let rest = &after[comma_offset + 1..];
        let space = rest.len() - rest.trim_start().len();
        return (item_start, item_end + to_u32(comma_offset + 1 + space));
    }
    let trimmed_before = before.trim_end();
    if trimmed_before.ends_with(',') {
        return (to_u32(trimmed_before.len() - 1), item_end);
    }
    (item_start, item_end)
}

/// `R012` on `plugin head` for a head of std's plugin, which every module
/// has; removing it is safe.
fn needless_head(text: &str, import: &Import, item: &Item) -> Diagnostic {
    let message = format!("`plugin {}` is not needed: every module has it", item.name);
    warning(codes::R012, message, item.span).with_safe_fix(|| {
        let (start, end) = item_removal(text, import, item.span);
        (
            format!("remove `plugin {}` from the import", item.name),
            vec![Edit {
                span: Span::new(item.span.file, start, end),
                replacement: String::new(),
            }],
        )
    })
}

fn unused_item(text: &str, import: &Import, item: &Item) -> Diagnostic {
    let message = if item.kind == ItemKind::All {
        format!("nothing `(..)` brings from `{}` is used", import.module)
    } else if KEYWORDS.contains(&item.name.as_str()) {
        // an export list may name it, but in an expression it stays the keyword
        let module = import.alias.as_ref().unwrap_or(&import.module);
        format!(
            "`{}` spells a keyword, so the module can use it only as `{module}.{}`",
            item.name, item.name
        )
    } else {
        format!("`{}` is imported but never used", item.name)
    };
    warning(codes::R012, message, item.span).with_fix(|| {
        let what = if item.kind == ItemKind::All {
            "`(..)`".to_owned()
        } else {
            format!("`{}`", item.name)
        };
        let (start, end) = item_removal(text, import, item.span);
        (
            format!("remove {what} from the import"),
            vec![Edit {
                span: Span::new(item.span.file, start, end),
                replacement: String::new(),
            }],
        )
    })
}

/// The text to delete with an `exposing` item: its comma, or the whole
/// `exposing (…)` when it is the only item.
pub(crate) fn item_removal(text: &str, import: &Import, item: Span) -> (u32, u32) {
    let after = &text[item.end as usize..];
    let gap = after.len() - after.trim_start().len();
    if after.trim_start().starts_with(',') {
        let rest = &after[gap + 1..];
        let space = rest.len() - rest.trim_start().len();
        return (item.start, item.end + to_u32(gap + 1 + space));
    }
    let before = &text[..item.start as usize];
    let trimmed = before.trim_end();
    if trimmed.ends_with(',') {
        return (to_u32(trimmed.len() - 1), item.end);
    }
    let head = &text[import.span.end as usize..item.start as usize];
    let close = after
        .find(')')
        .map_or(item.end, |i| item.end + to_u32(i + 1));
    match head.rfind("exposing") {
        Some(i) => {
            let start = text[..import.span.end as usize + i].trim_end().len();
            (to_u32(start), close)
        }
        None => (item.start, item.end),
    }
}

fn to_u32(n: usize) -> u32 {
    u32::try_from(n).expect("source offsets fit in u32")
}

#[cfg(test)]
#[path = "unused_tests.rs"]
mod tests;
