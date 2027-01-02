//! CST-based `///` documentation comment extraction for declaration members
//! (class methods, service operations, ADT/error variants, and record fields).

use std::collections::HashMap;
use std::ptr;

#[cfg(feature = "native-project")]
use super::{DocComment, build_doc_comment};
use crate::source::FileId;
use crate::syntax::cst::{Element, Node};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::parse;

/// The `///` comment right above `child` among the children of `parent`,
/// where the parser keeps the comments before a node.
pub fn leading_doc(parent: &Node, child: &Node, text: &str) -> Option<String> {
    let at = parent
        .children
        .iter()
        .position(|c| matches!(c, Element::Node(n) if ptr::eq(n, child)))?;
    let mut lines = Vec::new();
    for element in parent.children[..at].iter().rev() {
        match element {
            Element::Token(t) if t.kind == K::DocComment => {
                let doc = t
                    .text(text)
                    .trim_end()
                    .strip_prefix("///")
                    .unwrap_or_default();
                lines.push(doc.strip_prefix(' ').unwrap_or(doc));
            }
            Element::Node(n) if n.kind == K::Attribute && lines.is_empty() => {}
            Element::Token(t) if t.kind.is_trivia() && !t.kind.is_comment() => {}
            _ => break,
        }
    }
    lines.reverse();
    (!lines.is_empty()).then(|| lines.join("\n"))
}

/// Extracts `///` comments attached to members of top-level declarations,
/// keyed by `(parent_name, member_name)`:
/// - `class` methods (`K::ClassDecl` -> `K::Members` -> `K::Signature`)
/// - `service` / `effect` operations (`K::ServiceDecl` -> `K::Members` -> `K::Signature`)
/// - ADT / error constructors (`K::TypeDecl` / `K::ErrorDecl` -> `K::Variant`)
/// - Record type alias fields (`K::TypeDecl` -> `K::RecordType` -> `K::RecordTypeField`)
#[must_use]
pub fn member_docs(text: &str) -> HashMap<(String, String), String> {
    let mut out = HashMap::new();
    let parsed = parse(text, FileId::new(0));
    collect_member_docs(&parsed.tree, text, &mut out);
    out
}

/// Same as [`member_docs`], returning [`DocComment`] values with byte offsets
/// for diagnostic span remapping back into the `.fl` file.
#[cfg(feature = "native-project")]
#[must_use]
pub fn located_member_docs(text: &str) -> HashMap<(String, String), DocComment> {
    let mut out = HashMap::new();
    let parsed = parse(text, FileId::new(0));
    collect_located_member_docs(&parsed.tree, text, &mut out);
    out
}

fn leading_doc_raw<'a>(parent: &Node, child: &Node, text: &'a str) -> Vec<(u32, u32, &'a str)> {
    let Some(at) = parent
        .children
        .iter()
        .position(|c| matches!(c, Element::Node(n) if ptr::eq(n, child)))
    else {
        return Vec::new();
    };
    let mut lines = Vec::new();
    let mut saw_pipe = false;
    for element in parent.children[..at].iter().rev() {
        match element {
            Element::Token(t) if t.kind == K::DocComment => {
                let raw = t.text(text).trim_end_matches(['\r', '\n']);
                if let Some(doc) = raw.strip_prefix("///") {
                    let space = usize::from(doc.starts_with(' '));
                    let content = &doc[space..];
                    let start = t
                        .start
                        .saturating_add(u32::try_from(3 + space).unwrap_or(u32::MAX));
                    let end =
                        start.saturating_add(u32::try_from(content.len()).unwrap_or(u32::MAX));
                    lines.push((start, end, content));
                }
            }
            Element::Node(n) if n.kind == K::Attribute && lines.is_empty() => {}
            Element::Token(t) if t.kind == K::Pipe && !saw_pipe && lines.is_empty() => {
                saw_pipe = true;
            }
            Element::Token(t) if t.kind.is_trivia() && !t.kind.is_comment() => {}
            _ => break,
        }
    }
    lines.reverse();
    lines
}

fn inner_leading_doc_raw<'a>(node: &Node, text: &'a str) -> Vec<(u32, u32, &'a str)> {
    let mut lines = Vec::new();
    for element in &node.children {
        match element {
            Element::Token(t) if t.kind == K::DocComment => {
                let raw = t.text(text).trim_end_matches(['\r', '\n']);
                if let Some(doc) = raw.strip_prefix("///") {
                    let space = usize::from(doc.starts_with(' '));
                    let content = &doc[space..];
                    let start = t
                        .start
                        .saturating_add(u32::try_from(3 + space).unwrap_or(u32::MAX));
                    let end =
                        start.saturating_add(u32::try_from(content.len()).unwrap_or(u32::MAX));
                    lines.push((start, end, content));
                }
            }
            Element::Node(n) if n.kind == K::Attribute && lines.is_empty() => {}
            Element::Token(t) if t.kind.is_trivia() && !t.kind.is_comment() => {}
            _ => break,
        }
    }
    lines
}

fn member_doc_lines<'a>(
    decl: &Node,
    container: &Node,
    member: &Node,
    text: &'a str,
) -> Vec<(u32, u32, &'a str)> {
    let lines = leading_doc_raw(container, member, text);
    if !lines.is_empty() {
        return lines;
    }
    let inner = inner_leading_doc_raw(member, text);
    if !inner.is_empty() {
        return inner;
    }
    if container
        .nodes()
        .next()
        .is_some_and(|first| ptr::eq(first, member))
    {
        return leading_doc_raw(decl, container, text);
    }
    Vec::new()
}

fn visit_member_docs<'a>(
    root: &Node,
    text: &'a str,
    f: &mut impl FnMut(String, String, Vec<(u32, u32, &'a str)>),
) {
    for decl in root.nodes() {
        match decl.kind {
            K::ClassDecl | K::ServiceDecl => {
                let Some(parent_name) = decl
                    .child_tokens()
                    .find(|t| t.kind == K::Con)
                    .map(|t| t.text(text).to_owned())
                else {
                    continue;
                };
                if let Some(members) = decl.nodes().find(|n| n.kind == K::Members) {
                    for sig in members.nodes().filter(|n| n.kind == K::Signature) {
                        let Some(member_name) = sig
                            .child_tokens()
                            .find(|t| t.kind == K::Ident)
                            .map(|t| t.text(text).to_owned())
                        else {
                            continue;
                        };
                        let lines = member_doc_lines(decl, members, sig, text);
                        if !lines.is_empty() {
                            f(parent_name.clone(), member_name, lines);
                        }
                    }
                }
            }
            K::TypeDecl | K::ErrorDecl | K::KindDecl => {
                let Some(parent_name) = decl
                    .child_tokens()
                    .find(|t| t.kind == K::Con)
                    .map(|t| t.text(text).to_owned())
                else {
                    continue;
                };
                for variant in decl.nodes().filter(|n| n.kind == K::Variant) {
                    let Some(ctor_name) = variant
                        .child_tokens()
                        .find(|t| t.kind == K::Con)
                        .map(|t| t.text(text).to_owned())
                    else {
                        continue;
                    };
                    let mut lines = leading_doc_raw(decl, variant, text);
                    if lines.is_empty() {
                        lines = inner_leading_doc_raw(variant, text);
                    }
                    if !lines.is_empty() {
                        f(parent_name.clone(), ctor_name, lines);
                    }
                }
                if let Some(record) = decl.nodes().find(|n| n.kind == K::RecordType) {
                    for field in record.nodes().filter(|n| n.kind == K::RecordTypeField) {
                        let Some(field_name) = field
                            .child_tokens()
                            .find(|t| t.kind == K::Ident)
                            .map(|t| t.text(text).to_owned())
                        else {
                            continue;
                        };
                        let lines = member_doc_lines(decl, record, field, text);
                        if !lines.is_empty() {
                            f(parent_name.clone(), field_name, lines);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_member_docs(root: &Node, text: &str, out: &mut HashMap<(String, String), String>) {
    visit_member_docs(root, text, &mut |parent, member, lines| {
        let joined: String = lines
            .into_iter()
            .map(|(_, _, content)| content)
            .collect::<Vec<_>>()
            .join("\n");
        out.entry((parent, member)).or_insert(joined);
    });
}

#[cfg(feature = "native-project")]
fn collect_located_member_docs(
    root: &Node,
    text: &str,
    out: &mut HashMap<(String, String), DocComment>,
) {
    visit_member_docs(root, text, &mut |parent, member, lines| {
        out.entry((parent, member))
            .or_insert_with(|| build_doc_comment(&lines));
    });
}
