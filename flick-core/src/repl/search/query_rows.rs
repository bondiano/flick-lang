//! Record, row, and capture-set CST conversion helpers for `:search` queries.

use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{Atom, Elem, Kind, Row, Type};

use super::query::QueryConverter;

#[derive(Clone, Copy)]
pub(super) enum RowDomain {
    Service,
    Error,
    Capture,
    Record,
}

impl RowDomain {
    fn kind(self) -> Kind {
        match self {
            RowDomain::Service => Kind::ServiceRow,
            RowDomain::Error => Kind::ErrorRow,
            RowDomain::Capture => Kind::CaptureRow,
            RowDomain::Record => Kind::Row(Box::new(Kind::Type)),
        }
    }
}

impl QueryConverter<'_> {
    pub(super) fn convert_capture_set(&mut self, node: &Node) -> Type {
        match node.kind {
            K::ParenType => node
                .nodes()
                .next()
                .map_or_else(Type::empty_row, |n| self.convert_capture_set(n)),
            K::RowType => self.convert_row_node(node, RowDomain::Capture),
            K::UnionType => {
                let mut kids = node.nodes();
                let left = kids
                    .next()
                    .map_or_else(Type::empty_row, |n| self.convert_capture_set(n));
                let right = kids
                    .next()
                    .map_or_else(Type::empty_row, |n| self.convert_capture_set(n));
                Type::Union(Box::new(left), Box::new(right))
            }
            K::NameType => {
                if node.has_token(K::NoneKw) {
                    return Type::empty_row();
                }
                let text = node.text(self.text);
                let name = text.trim();
                let var = self.record_var(name, Kind::CaptureRow);
                Type::Row(Row {
                    entries: Vec::new(),
                    tail: Some(Box::new(var)),
                    ..Row::default()
                })
            }
            _ => Type::empty_row(),
        }
    }

    pub(super) fn convert_record(&mut self, children: &[&Node]) -> Row {
        let mut entries = Vec::new();
        let mut tail = None;
        for child in children {
            match child.kind {
                K::RecordTypeField => {
                    let field_name = child
                        .child_tokens()
                        .find(|t| t.kind == K::Ident || t.kind.is_record_label())
                        .map(|t| t.text(self.text).to_owned());
                    let field_ty = child
                        .nodes()
                        .find(|n| n.kind != K::Attribute)
                        .map(|n| self.convert_type(n));
                    if let (Some(name), Some(ty)) = (field_name, field_ty) {
                        entries.push((Elem::Named(name), ty));
                    }
                }
                K::RowTail => {
                    if let Some(tail_node) = child.nodes().next() {
                        tail = Some(Box::new(
                            self.convert_row_tail(tail_node, RowDomain::Record),
                        ));
                    }
                }
                _ => {}
            }
        }
        Row::sort_entries(&mut entries);
        Row {
            entries,
            tail,
            ..Row::default()
        }
    }

    pub(super) fn convert_row_node(&mut self, node: &Node, domain: RowDomain) -> Type {
        let mut entries = Vec::new();
        let mut tails = Vec::new();
        let mut omits = Vec::new();
        let items: Vec<&Node> = node
            .nodes()
            .filter(|n| !matches!(n.kind, K::RowTail | K::Row))
            .collect();
        let explicit_tail = node.nodes().find(|n| n.kind == K::RowTail);

        if explicit_tail.is_none() && items.len() == 1 {
            let only = items[0];
            if only.kind == K::NameType && only.has_token(K::NoneKw) {
                return Type::empty_row();
            }
            if only.kind == K::UnionType {
                let mut kids = only.nodes();
                let left = kids
                    .next()
                    .map_or_else(Type::empty_row, |n| self.convert_row_tail(n, domain));
                let right = kids
                    .next()
                    .map_or_else(Type::empty_row, |n| self.convert_row_tail(n, domain));
                return Type::Union(Box::new(left), Box::new(right));
            }
            if only.kind == K::NameType
                && !only
                    .text(self.text)
                    .trim()
                    .starts_with(|c: char| c.is_ascii_uppercase())
            {
                let text = only.text(self.text);
                let name = text.trim();
                let var = self.record_var(name, domain.kind());
                return match domain {
                    RowDomain::Capture => Type::Row(Row {
                        entries: vec![(Elem::Capture(Atom::Var(name.to_owned())), var)],
                        tail: None,
                        ..Row::default()
                    }),
                    _ => Type::Row(Row {
                        entries: Vec::new(),
                        tail: Some(Box::new(var)),
                        ..Row::default()
                    }),
                };
            }
        }

        for item in items {
            match item.kind {
                K::RowOmit => {
                    if let Some(inner) = item.nodes().next() {
                        let text = inner.text(self.text);
                        let name = text.trim();
                        if !name.is_empty() {
                            omits.push(Elem::Named(name.to_owned()));
                        }
                    }
                }
                K::RowSpread => {
                    if let Some(inner) = item.nodes().next() {
                        tails.push(self.convert_row_tail(inner, domain));
                    }
                }
                _ => self.push_row_item(item, domain, &mut entries),
            }
        }

        if let Some(tail_node) = explicit_tail.and_then(|t| t.nodes().next()) {
            let mut tail_ty = self.convert_row_tail(tail_node, domain);
            if !omits.is_empty() {
                tail_ty = Type::Without {
                    row: Box::new(tail_ty),
                    gone: omits,
                };
            }
            tails.push(tail_ty);
        }

        Row::sort_entries(&mut entries);
        let tail = tails
            .into_iter()
            .reduce(|a, b| Type::Union(Box::new(a), Box::new(b)))
            .map(Box::new);
        Type::Row(Row {
            entries,
            tail,
            ..Row::default()
        })
    }

    fn push_row_item(&mut self, item: &Node, domain: RowDomain, entries: &mut Vec<(Elem, Type)>) {
        if item.kind == K::NameType && item.has_token(K::NoneKw) {
            return;
        }
        let ty = self.convert_type(item);
        let elem = match domain {
            RowDomain::Capture => match &ty {
                Type::Var(v) => Elem::Capture(Atom::Var(v.clone())),
                Type::Con { module, name } => Elem::Named(qualified_name(module, name)),
                _ => Elem::Named(item.text(self.text).trim().to_owned()),
            },
            RowDomain::Service | RowDomain::Error | RowDomain::Record => match ty.spine().0 {
                Type::Con { module, name } => Elem::Named(qualified_name(module, name)),
                Type::Var(v) => match domain {
                    RowDomain::Error => Elem::Error(Atom::Var(v.clone())),
                    _ => Elem::Service(Atom::Var(v.clone())),
                },
                _ => Elem::Named(item.text(self.text).trim().to_owned()),
            },
        };
        entries.push((elem, ty));
    }

    fn convert_row_tail(&mut self, node: &Node, domain: RowDomain) -> Type {
        match node.kind {
            K::NameType => self.convert_name(node, domain.kind()),
            K::UnionType => {
                let mut kids = node.nodes();
                let left = kids
                    .next()
                    .map_or_else(Type::empty_row, |n| self.convert_row_tail(n, domain));
                let right = kids
                    .next()
                    .map_or_else(Type::empty_row, |n| self.convert_row_tail(n, domain));
                Type::Union(Box::new(left), Box::new(right))
            }
            K::RowType => self.convert_row_node(node, domain),
            _ => self.convert_type(node),
        }
    }
}

fn qualified_name(module: &str, name: &str) -> String {
    if module.is_empty() {
        name.to_owned()
    } else {
        format!("{module}.{name}")
    }
}
