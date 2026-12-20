//! A quantified constraint whose head is another one,
//! `forall a. P => forall b. Q => H`: reported with the form
//! `forall a b. (P, Q) => H` as a safe fix, and checked as that form.

use std::collections::HashSet;

use crate::diagnostics::{Diagnostic, Edit, codes};
use crate::syntax::cst::{Element, Node};
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::ty::Type;

/// One `forall` of a chain: its binders as written, with their names, and
/// its premises.
struct Level<'n> {
    binders: Vec<(String, &'n str)>,
    premises: Vec<&'n Node>,
}

impl Checker<'_> {
    /// Reports the constraint `node` when it is written
    /// `forall a. P => forall b. Q => H`.
    pub(in crate::types) fn nested_quantified_head(&mut self, node: &Node) {
        let node = unparen(node);
        if node.kind != K::ForallType {
            return;
        }
        let (levels, head) = levels(node, self.text);
        if levels.len() < 2 {
            return;
        }
        let span = self.span(node);
        let written = slice(node, self.text);
        let mut d = Diagnostic::error(
            codes::T002,
            format!(
                "nested quantified constraint `{written}` is not allowed: quantify all its variables in one `forall`"
            ),
            span,
        );
        if let Some(flat) = flat_text(&levels, head, self.text) {
            d = d.with_safe_fix(|| {
                (
                    format!("write `{flat}`"),
                    vec![Edit {
                        span,
                        replacement: flat,
                    }],
                )
            });
        }
        self.diagnostics.push(d);
    }
}

/// `forall a. P => forall b. Q => H` as `forall a b. (P, Q) => H`, the
/// error type when an inner binder would capture a name of the outer one.
pub(super) fn flat_quantified(t: Type) -> Type {
    let Type::Forall {
        mut vars,
        mut constraints,
        body,
    } = t
    else {
        return t;
    };
    let Type::Forall {
        vars: inner,
        constraints: more,
        body: head,
    } = *body
    else {
        return Type::Forall {
            vars,
            constraints,
            body,
        };
    };
    let captures = inner.iter().any(|b| {
        vars.iter().any(|v| v.name == b.name)
            || (constraints.iter())
                .any(|c| c.contains(&mut |t| matches!(t, Type::Var(n) if *n == b.name)))
    });
    if captures {
        return Type::Error;
    }
    vars.extend(inner);
    constraints.extend(more);
    flat_quantified(Type::Forall {
        vars,
        constraints,
        body: head,
    })
}

fn unparen(mut node: &Node) -> &Node {
    while node.kind == K::ParenType {
        match node.nodes().next() {
            Some(inner) if node.nodes().count() == 1 => node = inner,
            _ => break,
        }
    }
    node
}

fn slice<'s>(node: &Node, text: &'s str) -> &'s str {
    let (start, end) = node.range();
    &text[start as usize..end as usize]
}

/// The `forall`s of the chain from `node`, and the head after them.
fn levels<'n>(mut node: &'n Node, text: &'n str) -> (Vec<Level<'n>>, &'n Node) {
    let mut out = Vec::new();
    loop {
        let mut binders = Vec::new();
        for child in &node.children {
            match child {
                Element::Token(t) if t.kind == K::Ident => {
                    let name = t.text(text);
                    binders.push((name.to_owned(), name));
                }
                Element::Node(p) if p.kind == K::TypeParam => {
                    if let Some(t) = p.child_tokens().find(|t| t.kind == K::Ident) {
                        binders.push((t.text(text).to_owned(), slice(p, text)));
                    }
                }
                _ => {}
            }
        }
        let Some(body) = node.nodes().filter(|n| n.kind != K::TypeParam).last() else {
            out.push(Level {
                binders,
                premises: Vec::new(),
            });
            return (out, node);
        };
        // consecutive contexts `P => Q => H` are premises of one level
        let mut premises = Vec::new();
        let mut head = unparen(body);
        while head.kind == K::ConstrainedType {
            let parts: Vec<&Node> = head.nodes().collect();
            let [ps, h] = parts[..] else { break };
            premises.extend(flat_premises(ps));
            head = unparen(h);
        }
        out.push(Level { binders, premises });
        if head.kind != K::ForallType {
            return (out, head);
        }
        node = head;
    }
}

fn flat_premises(node: &Node) -> Vec<&Node> {
    match node.kind {
        K::TupleType => node.nodes().collect(),
        K::ParenType if node.nodes().count() == 1 => node.nodes().flat_map(flat_premises).collect(),
        _ => vec![node],
    }
}

/// The text of the flat form of `levels` over `head`; `None` when an inner
/// binder has the name of an outer binder or of a variable of an outer
/// premise.
fn flat_text(levels: &[Level<'_>], head: &Node, text: &str) -> Option<String> {
    let mut names: HashSet<&str> = HashSet::new();
    let mut binders = Vec::new();
    let mut premises = Vec::new();
    for level in levels {
        for (name, written) in &level.binders {
            if !names.insert(name.as_str()) {
                return None;
            }
            binders.push(*written);
        }
        for p in &level.premises {
            collect_premise_names(p, text, &mut names);
            premises.push((slice(p, text), p.kind));
        }
    }
    let binders = binders.join(" ");
    let head = slice(head, text);
    Some(match premises[..] {
        [] => format!("forall {binders}. {head}"),
        // a quantified premise keeps its parentheses, or its `forall` would
        // take the head as well
        [(one, K::ForallType)] => format!("forall {binders}. ({one}) => {head}"),
        [(one, _)] => format!("forall {binders}. {one} => {head}"),
        _ => {
            let written: Vec<&str> = premises.iter().map(|(p, _)| *p).collect();
            format!("forall {binders}. ({}) => {head}", written.join(", "))
        }
    })
}

fn collect_premise_names<'a>(node: &Node, text: &'a str, names: &mut HashSet<&'a str>) {
    if node.kind != K::NamedParamType && node.kind != K::RecordTypeField {
        for token in node.child_tokens() {
            if token.kind == K::Ident {
                names.insert(token.text(text));
            }
        }
    }
    for child in node.nodes() {
        collect_premise_names(child, text, names);
    }
}
