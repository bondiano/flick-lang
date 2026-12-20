//! Declarations: types and their variants, classes, instances, services and
//! foreign bindings.

use flick_pretty::docvec;

use super::WIDTH;
use super::printer::{Doc, INDENT, Printer, node_position, nodes, position};
use crate::syntax::cst::{Element, Node};
use crate::syntax::kind::SyntaxKind as K;

impl<'a> Printer<'a> {
    /// `type`, `kind` and `type error` declarations. Variants go on one line
    /// when they fit, else one per line after a `|`; a record hugs the `=`;
    /// `deriving` takes its own line, one level in, but follows the `}` of a
    /// record that breaks.
    pub fn type_decl(&mut self, n: &'a Node) -> Doc<'a> {
        let a = self.a;
        let deriving = node_position(n, K::DerivingClause);
        let native = node_position(n, K::NativeOverride);
        let rest = deriving.or(native).unwrap_or(n.children.len());
        let derivings: Vec<&'a Node> = n.nodes().filter(|c| c.kind == K::DerivingClause).collect();
        let Some(eq) = position(n, K::Eq) else {
            let head = self.elements(n, &n.children[..rest]);
            let deriving = self.deriving_clauses(&derivings);
            let native = self.deriving(n, native);
            return docvec![a, head, deriving, native];
        };
        let head = self.elements(n, &n.children[..=eq]);
        let value = &n.children[eq + 1..rest];
        let parts: Vec<&Node> = value
            .iter()
            .filter_map(|c| match c {
                Element::Node(c) => Some(c),
                Element::Token(_) => None,
            })
            .collect();
        let doc = match parts.as_slice() {
            _ if n.kind != K::ErrorDecl && parts.iter().any(|p| p.kind == K::Variant) => {
                self.variants(head, value)
            }
            [record] if record.kind == K::RecordType => {
                let record = self.node(record);
                let doc = docvec![a, head, " ", record];
                // after the `}` of a broken record, the first `deriving` ends its line
                if !self.fits(doc)
                    && let Some((&first, more)) = derivings.split_first()
                {
                    let first = self.node(first);
                    let more = self.deriving_clauses(more);
                    let native = self.deriving(n, native);
                    return docvec![a, doc, " ", first, more, native];
                }
                doc
            }
            _ => {
                let value = self.elements(n, value);
                let value = docvec![a, a.break_("", " "), value].nest(a, INDENT);
                docvec![a, head, value].group(a)
            }
        };
        let deriving = self.deriving_clauses(&derivings);
        let native = self.deriving(n, native);
        docvec![a, doc, deriving, native]
    }

    /// Each `deriving …` clause on its own indented line after a type
    /// declaration.
    fn deriving_clauses(&mut self, clauses: &[&'a Node]) -> Doc<'a> {
        let a = self.a;
        if clauses.is_empty() {
            return a.empty();
        }
        let docs: Vec<Doc<'a>> = clauses
            .iter()
            .map(|d| {
                let comments = self.comments.leading(d.range().0);
                let leading = if comments.is_empty() {
                    a.empty()
                } else {
                    self.comment_lines(&comments)
                };
                let d = self.node(d);
                docvec![a, a.line(), leading, d]
                    .nest(a, INDENT)
                    .force_break(a)
            })
            .collect();
        a.concat(docs)
    }

    /// `@native when …` on its own line after a type declaration.
    fn deriving(&mut self, n: &'a Node, at: Option<usize>) -> Doc<'a> {
        let a = self.a;
        match at.and_then(|at| n.children.get(at)) {
            Some(Element::Node(d)) => {
                let d = self.node(d);
                docvec![a, a.line(), d].nest(a, INDENT).force_break(a)
            }
            _ => a.empty(),
        }
    }

    fn variants(&mut self, head: Doc<'a>, value: &'a [Element]) -> Doc<'a> {
        let a = self.a;
        // each variant starts at its `|`, or at itself
        let mut starts = Vec::new();
        let mut pipe = None;
        let mut variants = Vec::new();
        for child in value {
            match child {
                Element::Token(t) if t.kind == K::Pipe => pipe = Some(t.start),
                Element::Node(v) if v.kind == K::Variant => {
                    starts.push(pipe.take().unwrap_or(v.range().0));
                    variants.push(v);
                }
                _ => {}
            }
        }
        let mut docs = Vec::with_capacity(variants.len());
        let mut commented = false;
        for (i, v) in variants.iter().enumerate() {
            let comments = self.comments.leading(starts[i]);
            commented |= !comments.is_empty();
            let doc = self.node(v);
            let next = starts.get(i + 1).copied().unwrap_or(v.range().1);
            let trailing = self.comments.trailing(next, None);
            commented |= trailing.is_some();
            let leading = if comments.is_empty() {
                a.empty()
            } else {
                self.comment_lines(&comments)
            };
            let doc = match trailing {
                Some(c) => docvec![a, doc, " ", c],
                None => doc,
            };
            docs.push((leading, doc));
        }
        let flat = a.join(docs.iter().map(|d| d.1), a.text(" | "));
        let flat = docvec![a, head, " ", flat];
        // the constructors of a GADT read as a table of what each builds
        let indexed = variants
            .iter()
            .any(|v| v.nodes().any(|n| n.kind == K::VariantResult));
        if !commented && !indexed && self.fits(flat) {
            return flat;
        }
        let lines = docs
            .into_iter()
            .map(|(leading, doc)| docvec![a, a.line(), leading, "| ", doc]);
        docvec![a, head, a.concat(lines).nest(a, INDENT)].force_break(a)
    }

    /// Whether `doc` fits on one line at the column of the declarations.
    fn fits(&self, doc: Doc<'a>) -> bool {
        let line = doc.to_pretty_string(usize::MAX);
        !line.contains('\n') && self.column + line.chars().count() <= WIDTH
    }

    /// Declarations with members, including anonymous static parameterized modules: the
    /// head, then the members one per line, one level in.
    pub fn class(&mut self, n: &'a Node) -> Doc<'a> {
        let a = self.a;
        let separator = if n.kind == K::ModuleParamExpr {
            K::Arrow
        } else {
            K::Eq
        };
        let (Some(eq), Some(members)) = (position(n, separator), n.nodes().last()) else {
            return self.class_head(n, &n.children);
        };
        if members.kind != K::Members {
            return self.class_head(n, &n.children);
        }
        let head = self.class_head(n, &n.children[..=eq]);
        let members = nodes(members);
        let first = members.first().map_or(u32::MAX, |m| m.range().0);
        let after = self.comments.trailing(first, None);
        let after = after.map_or(a.empty(), |c| docvec![a, " ", c]);
        let doc = self.members(&members, n.range().1);
        docvec![a, head, after, docvec![a, a.line(), doc].nest(a, INDENT)].force_break(a)
    }

    /// A class or instance header: stays on one line when it fits, else breaks
    /// after its superclass/instance `=>` context one level in.
    fn class_head(&mut self, n: &'a Node, children: &'a [Element]) -> Doc<'a> {
        let a = self.a;
        if matches!(n.kind, K::ClassDecl | K::InstanceDecl)
            && let Some(ctx) = children
                .iter()
                .position(|c| matches!(c, Element::Node(node) if node.kind == K::Context))
            && ctx + 1 < children.len()
        {
            let before = self.elements(n, &children[..=ctx]);
            let rest = self.elements(n, &children[ctx + 1..]);
            return docvec![
                a,
                before,
                docvec![a, a.break_("", " "), rest].nest(a, INDENT)
            ]
            .group(a);
        }
        self.elements(n, children)
    }

    /// Declarations one level in, one per line.
    pub fn members(&mut self, members: &[&'a Node], end: u32) -> Doc<'a> {
        self.column += INDENT;
        let items = self.items(members, end, Some(';'), &mut |p, m| p.node(m));
        self.column -= INDENT;
        self.join_lines(&items)
    }

    /// `foreign mode name from …`, then its metadata one per line.
    pub fn foreign(&mut self, n: &'a Node) -> Doc<'a> {
        let a = self.a;
        let Some(at) = node_position(n, K::ForeignMeta) else {
            return self.generic(n);
        };
        let head = self.elements(n, &n.children[..at]);
        let Element::Node(meta) = &n.children[at] else {
            unreachable!("a node position")
        };
        let items = self.items(&nodes(meta), meta.range().1, None, &mut |p, m| p.node(m));
        let lines = docvec![a, a.line(), self.join_lines(&items)].nest(a, INDENT);
        docvec![a, head, lines].force_break(a)
    }

    /// `foreign [mode] from … [meta] { entries }`: header, optional shared
    /// metadata indented beneath it, then braced entries one per line.
    pub fn foreign_group(&mut self, n: &'a Node) -> Doc<'a> {
        let a = self.a;
        let Some(open) = position(n, K::LBrace) else {
            return self.foreign(n);
        };
        if let Some(at) = node_position(n, K::ForeignMeta)
            && at < open
        {
            let head = self.elements(n, &n.children[..at]);
            let Element::Node(meta) = &n.children[at] else {
                unreachable!("a node position")
            };
            let items = self.items(&nodes(meta), meta.range().1, None, &mut |p, m| p.node(m));
            let lines = docvec![a, a.line(), self.join_lines(&items)].nest(a, INDENT);
            let body = self.braces(n, open, &[]);
            return docvec![a, head, lines, a.line(), body].force_break(a);
        }
        let head = self.elements(n, &n.children[..open]);
        let body = self.braces(n, open, &[]);
        docvec![a, head, " ", body]
    }

    /// `[mode] name : Type ["host"]` inside a `ForeignGroup`, with optional
    /// per-entry metadata indented beneath it.
    pub fn foreign_entry(&mut self, n: &'a Node) -> Doc<'a> {
        let a = self.a;
        let Some(colon) = position(n, K::Colon) else {
            return self.foreign(n);
        };
        let meta_at = node_position(n, K::ForeignMeta);
        let body_end = meta_at.unwrap_or(n.children.len());
        let head = self.elements(n, &n.children[..=colon]);
        let ty_node = n.children[colon + 1..body_end]
            .iter()
            .find_map(|c| match c {
                Element::Node(node) => Some(node),
                Element::Token(_) => None,
            });
        let host_tok = n.children[colon + 1..body_end]
            .iter()
            .find_map(|c| match c {
                Element::Token(tok) if tok.kind == K::String => Some(*tok),
                _ => None,
            });
        let sig_doc = if let Some(ty) = ty_node {
            let ty_doc = self.type_at_start(ty);
            let host_doc = host_tok.map_or(a.empty(), |tok| docvec![a, " ", self.tok(tok)]);
            docvec![
                a,
                head,
                docvec![a, a.break_("", " "), ty_doc, host_doc].nest(a, INDENT)
            ]
            .group(a)
        } else {
            self.elements(n, &n.children[..body_end])
        };
        let Some(at) = meta_at else {
            return sig_doc;
        };
        let Element::Node(meta) = &n.children[at] else {
            unreachable!("a node position")
        };
        let items = self.items(&nodes(meta), meta.range().1, None, &mut |p, m| p.node(m));
        let lines = docvec![a, a.line(), self.join_lines(&items)].nest(a, INDENT);
        docvec![a, sig_doc, lines].force_break(a)
    }
}
