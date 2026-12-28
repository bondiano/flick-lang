//! Remove an outer `forall` only where implicit signature variables have the
//! same scope. The checker treats a complete explicit `forall` differently
//! for polymorphic recursion, so recursive bindings are never rewritten.

use std::collections::HashSet;

use crate::resolve::{NO_GENERATED, free_values};
use crate::source::FileId;
use crate::syntax::cst::{Element, Node, foreign_words};
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{FunctionGroups, is_type};

pub(super) fn drop_redundant_foralls(tree: &mut Node, text: &str) {
    if !text.contains("forall") {
        return;
    }
    visit(tree, text, &HashSet::new(), true, K::SourceFile);
}

fn visit(node: &mut Node, text: &str, outer: &HashSet<String>, scope_known: bool, parent: K) {
    // Instance methods can generalize their own signature variables, but
    // those variables must not shadow the instance head or its constraints.
    if node.kind == K::InstanceDecl {
        let mut scoped = outer.clone();
        for child in &mut node.children {
            if let Element::Node(child) = child {
                if child.kind == K::Members {
                    visit(child, text, &scoped, scope_known, node.kind);
                } else if child.kind == K::Context || is_type(child.kind) {
                    scoped.extend(type_names(child, text));
                }
            }
        }
        return;
    }
    // Class and service binders, and recursive groups, need their written
    // quantifiers to preserve the checker's scoping and recursion rules.
    if matches!(node.kind, K::ClassDecl | K::ServiceDecl | K::RecGroup) {
        return;
    }
    if matches!(node.kind, K::SourceFile | K::Block | K::Members) {
        // Only modules form recursive groups. Inside an instance a reference
        // to the method name may select a different implementation.
        let groups = if node.kind == K::SourceFile || parent == K::InlineModuleDecl {
            FunctionGroups::of(node, text, FileId::default(), NO_GENERATED, None)
        } else {
            FunctionGroups::default()
        };
        let positions: Vec<usize> = node
            .children
            .iter()
            .enumerate()
            .filter_map(|(i, child)| matches!(child, Element::Node(_)).then_some(i))
            .collect();
        for pair in positions.windows(2) {
            let (left, right) = (pair[0], pair[1]);
            let (before, after) = node.children.split_at_mut(right);
            let (Element::Node(sig), Element::Node(decl)) = (&mut before[left], &after[0]) else {
                continue;
            };
            let signs = match decl.kind {
                K::LetDecl => {
                    same_name(sig, decl, text)
                        && !decl.has_token(K::RecKw)
                        && !groups.members.contains_key(&decl.range())
                        && (node.kind != K::Block || !local_self_reference(sig, decl, text))
                }
                K::ForeignDecl => {
                    foreign_words(decl).1.map(|t| t.text(text)) == signature_name(sig, text)
                }
                _ => false,
            };
            if sig.kind != K::Signature || !signs {
                continue;
            }
            if scope_known {
                shorten(sig, text, outer);
            }
        }
        for position in &positions {
            if let Some(Element::Node(entry)) = node.children.get_mut(*position)
                && entry.kind == K::ForeignEntry
                && scope_known
            {
                shorten(entry, text, outer);
            }
        }
        // Each let body has the variables of its own signature in scope.
        for (at, position) in positions.iter().enumerate() {
            let sig_vars = at.checked_sub(1)
                .and_then(|i| node.children.get(positions[i]))
                .and_then(|child| match child { Element::Node(n) if n.kind == K::Signature => Some(n), _ => None })
                .filter(|sig| node.children.get(*position).is_some_and(|child| {
                    matches!(child, Element::Node(decl) if decl.kind == K::LetDecl && same_name(sig, decl, text))
                }))
                .and_then(signature_type)
                .map(|ty| type_names(ty, text));
            let Some(Element::Node(child)) = node.children.get_mut(*position) else {
                continue;
            };
            let mut scoped = outer.clone();
            if let Some(names) = &sig_vars {
                scoped.extend(names.iter().cloned());
            }
            let known = scope_known && (child.kind != K::LetDecl || sig_vars.is_some());
            visit(child, text, &scoped, known, node.kind);
        }
        return;
    }
    for child in &mut node.children {
        if let Element::Node(child) = child {
            visit(child, text, outer, scope_known, node.kind);
        }
    }
}

// Formatting has no import environment. Keep the quantifier whenever a
// local reference could be recursive, even if an outer binding might win.
fn local_self_reference(sig: &Node, decl: &Node, text: &str) -> bool {
    let name = signature_name(sig, text);
    free_values(decl, text, FileId::default(), NO_GENERATED, &|_, _| false)
        .any(|value| Some(value.as_str()) == name)
}

fn signature_name<'t>(sig: &Node, text: &'t str) -> Option<&'t str> {
    sig.child_tokens()
        .find(|t| t.kind == K::Ident)
        .map(|t| t.text(text))
}

fn same_name(sig: &Node, decl: &Node, text: &str) -> bool {
    let name = signature_name(sig, text);
    name.is_some()
        && decl
            .nodes()
            .find(|n| n.kind == K::VarPat)
            .and_then(|n| n.child_tokens().find(|t| t.kind == K::Ident))
            .map(|t| t.text(text))
            == name
}

fn signature_type(sig: &Node) -> Option<&Node> {
    sig.nodes().find(|n| is_type(n.kind))
}

pub(crate) fn type_names(node: &Node, text: &str) -> HashSet<String> {
    let mut out = HashSet::new();
    collect_type_names(node, text, &mut out);
    out
}

fn collect_type_names(node: &Node, text: &str, out: &mut HashSet<String>) {
    if node.kind != K::NamedParamType && node.kind != K::RecordTypeField {
        for token in node.child_tokens() {
            if token.kind == K::Ident {
                out.insert(token.text(text).to_owned());
            }
        }
    }
    for child in node.nodes() {
        collect_type_names(child, text, out);
    }
}

fn shorten(sig: &mut Node, text: &str, outer: &HashSet<String>) {
    let Some(Element::Node(ty)) = sig
        .children
        .iter_mut()
        .find(|c| matches!(c, Element::Node(n) if is_type(n.kind)))
    else {
        return;
    };
    if let Some(body) = implicit_body(ty, text, outer).cloned() {
        *ty = body;
    }
}

/// The type under the outer `forall` of `ty`, when the signature binds the same
/// variables without it; `outer` are the names already in scope.
pub(crate) fn implicit_body<'n>(
    ty: &'n Node,
    text: &str,
    outer: &HashSet<String>,
) -> Option<&'n Node> {
    if ty.kind != K::ForallType || ty.nodes().any(|n| n.kind == K::TypeParam) {
        return None;
    }
    let vars: Vec<String> = ty
        .child_tokens()
        .filter(|t| t.kind == K::Ident)
        .map(|t| t.text(text).to_owned())
        .collect();
    let body = ty.nodes().next()?;
    let distinct: HashSet<&str> = vars.iter().map(String::as_str).collect();
    if vars.is_empty()
        || distinct.len() != vars.len()
        || body.kind == K::ForallType
        || vars.iter().any(|v| outer.contains(v))
    {
        return None;
    }
    // Replacing the wrapper must never discard a comment attached to it.
    if ty.tokens().iter().any(|t| t.kind.is_comment()) {
        return None;
    }
    let mut used = HashSet::new();
    used_names(body, text, &mut used);
    vars.iter().all(|v| used.contains(v)).then_some(body)
}

fn used_names(node: &Node, text: &str, used: &mut HashSet<String>) {
    if node.kind == K::ForallType {
        return;
    }
    if node.kind == K::NameType {
        used.extend(
            node.child_tokens()
                .filter(|t| t.kind == K::Ident)
                .map(|t| t.text(text).to_owned()),
        );
    }
    for child in node.nodes() {
        used_names(child, text, used);
    }
}
