//! Hover on a field label: the field's type, its `///` comment and the
//! declaration its record belongs to, as TypeScript shows a property.

use std::fmt::Write;

use super::provenance::{alias_record, declared_field};
use super::{Ide, Location, tree};
use crate::doc;
use crate::iface::Namespace;
use crate::sort::sort_strs;
use crate::source::FileId;
use crate::syntax::cst::{Node, foreign_words};
use crate::syntax::fields;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{Form, Ref, Type, field_payload, show_type, stored_record};

/// Where a field is written: its declaration, label, type and comment.
struct Declared {
    module: String,
    label: (u32, u32),
    owner: Option<String>,
    written: String,
    optional: bool,
    /// `mut ` or `atomic `, as the declaration writes it.
    mode: String,
    doc: Option<String>,
}

impl Ide<'_> {
    /// Whether `offset` sits on a punned record literal/update field `{ name }`.
    pub(super) fn is_punned_record_field_at(&self, file: FileId, offset: u32) -> bool {
        let Some(m) = self.module(file) else {
            return false;
        };
        let path = tree::path_to(&m.tree, offset);
        matches!(path.as_slice(), [.., leaf] if leaf.is_punned_record_field())
            || matches!(
                path.as_slice(),
                [.., parent, leaf]
                    if (parent.is_punned_record_field()
                        || (parent.kind == K::Block
                            && m.typing.braced_records.contains(&parent.range())))
                        && leaf.kind == K::NameExpr
            )
    }

    /// Hover on what the checker types beside names: plugin blocks, SQL,
    /// field labels.
    pub(super) fn embedded_hover(&self, file: FileId, offset: u32) -> Option<(String, (u32, u32))> {
        self.plugin_hover(file, offset)
            .or_else(|| self.field_hover(file, offset))
    }

    /// Markdown for the field label at `offset`, and its range.
    fn field_hover(&self, file: FileId, offset: u32) -> Option<(String, (u32, u32))> {
        if let Some(hover) = self.declared_field(file, offset) {
            return Some(hover);
        }
        let (range, fields, declared) = self.field_at(file, offset)?;
        let label = &self.text(file)[range.0 as usize..range.1 as usize];
        // of several records with these fields none is shown as the one
        let declared = match &declared[..] {
            [one] => Some(one),
            _ => None,
        };
        let found = fields.iter().find(|(l, _, _)| l == label);
        let optional =
            found.is_some_and(|(_, _, opt)| *opt) || declared.is_some_and(|d| d.optional);
        let ty = found
            .map(|(_, t, _)| show_type(t))
            .or_else(|| declared.map(|d| d.written.clone()))?;
        Some((describe(label, &ty, declared, optional, false), range))
    }

    /// Where the field label at `offset` is declared: the field of the alias
    /// its record is, or, when the checker does not type its record as one,
    /// each record type with its fields.
    pub fn field_definitions(&self, file: FileId, offset: u32) -> Vec<Location> {
        let Some((_, _, declared)) = self.field_at(file, offset) else {
            return Vec::new();
        };
        declared
            .into_iter()
            .filter_map(|d| {
                Some(Location {
                    target: self.source(&d.module)?.target,
                    start: d.label.0,
                    end: d.label.1,
                })
            })
            .collect()
    }

    /// The field label at `offset`: its range, its record's fields and
    /// where it is written, by the alias its record is or else by its
    /// fields.
    #[allow(clippy::type_complexity)]
    fn field_at(
        &self,
        file: FileId,
        offset: u32,
    ) -> Option<((u32, u32), Vec<(String, Type, bool)>, Vec<Declared>)> {
        let m = self.module(file)?;
        let (range, record) = tree::innermost(m.typing.fields.iter(), offset)?;
        let label = &self.text(file)[range.0 as usize..range.1 as usize];
        let mut fields = Vec::new();
        self.record_fields_info(file, record, &mut fields, 0);
        let declared = if let Ok((module, name)) = self.owner_at(m, range, record, label) {
            self.declared_in(&module, &name, label)
                .into_iter()
                .collect()
        } else {
            let mut labels: Vec<&str> = fields.iter().map(|(l, _, _)| l.as_str()).collect();
            sort_strs(&mut labels);
            self.field_of(file, offset, record, label, &labels)
        };
        Some((range, fields, declared))
    }

    /// The field `label` the alias `name` of `module` writes.
    fn declared_in(&self, module: &str, name: &str, label: &str) -> Option<Declared> {
        let source = self.source(module)?;
        let decl = (source.tree.nodes()).find(|d| {
            d.kind == K::TypeDecl && tree::name_of(d, K::Con, &source.text) == Some(name)
        })?;
        let record = alias_record(decl)?;
        let field = declared_field(&source.tree, &source.text, name, label)?;
        Some(written(module, &[decl, record, field], field, &source.text))
    }

    /// A field in a record type as written: `{ name : String }`.
    fn declared_field(&self, file: FileId, offset: u32) -> Option<(String, (u32, u32))> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let at = path.iter().rposition(|n| n.kind == K::RecordTypeField)?;
        let field = path[at];
        let label = field.child_tokens().find(|t| t.kind == K::Ident)?;
        if !(label.start <= offset && offset <= label.end) {
            return None;
        }
        let declared = written(m.name.as_str(), &path[..=at], field, text);
        let name = label.text(text);
        let hover = describe(
            name,
            &declared.written,
            Some(&declared),
            declared.optional,
            true,
        );
        Some((hover, (label.start, label.end)))
    }

    /// The fields of a record type, through transparent aliases, the local
    /// ones of `file` too.
    pub(super) fn record_fields(
        &self,
        file: FileId,
        ty: &Type,
        out: &mut Vec<(String, Type)>,
        depth: u32,
    ) {
        let mut info = Vec::new();
        self.record_fields_info(file, ty, &mut info, depth);
        out.extend(info.into_iter().map(|(l, t, _)| (l, t)));
    }

    /// The fields of a record type with whether each field is optional
    /// (`field? : T`), through transparent aliases, the local ones of `file`
    /// too.
    pub(super) fn record_fields_info(
        &self,
        file: FileId,
        ty: &Type,
        out: &mut Vec<(String, Type, bool)>,
        depth: u32,
    ) {
        let mut ty = ty;
        while let Type::Captured { ty: inner, .. } | Type::Bounded { ty: inner, .. } = ty {
            ty = inner;
        }
        match ty {
            Type::Record(row) => {
                out.extend(
                    row.entries.iter().map(|(l, t)| {
                        (l.to_string(), field_payload(t).clone(), row.is_optional(l))
                    }),
                );
            }
            Type::App { .. } | Type::Con { .. } if depth < 8 => {
                if let Some(record) = stored_record(ty) {
                    self.record_fields_info(file, record, out, depth + 1);
                } else if let Some(body) = self.expand_alias(file, ty) {
                    self.record_fields_info(file, &body, out, depth + 1);
                }
            }
            _ => {}
        }
    }

    /// `ty` with the transparent alias at its head, the local ones of
    /// `file` too, replaced by its body.
    pub(super) fn expand_alias(&self, file: FileId, ty: &Type) -> Option<Type> {
        let (Type::Con { module, name }, args) = ty.spine() else {
            return None;
        };
        let m = self.module(file)?;
        let local = (m.name == *module).then(|| m.typing.aliases.get(name.as_str()));
        let (params, body) = match local.flatten() {
            Some((params, body)) => (params, body),
            None => match &self
                .interface(module)?
                .find(Namespace::Type, name)?
                .definition
                .as_ref()?
                .form
            {
                Form::Alias { params, body, .. } => (params, body),
                _ => return None,
            },
        };
        let subst: Vec<(String, Type)> = params
            .iter()
            .cloned()
            .zip(args.into_iter().cloned())
            .collect();
        Some(body.substitute(&subst))
    }

    /// Where the field `label` of `record` is written. An alias names its
    /// declaration; a record a function takes is the one its signature
    /// writes; otherwise a record type with the same labels in a module the
    /// file refers to.
    fn field_of(
        &self,
        file: FileId,
        offset: u32,
        record: &Type,
        label: &str,
        labels: &[&str],
    ) -> Vec<Declared> {
        let Some(m) = self.module(file) else {
            return Vec::new();
        };
        if let (Type::Con { module, name }, _) = record.spine() {
            let Some(source) = self.source(module) else {
                return Vec::new();
            };
            let decl = source.tree.nodes().find(|d| {
                d.kind == K::TypeDecl && tree::name_of(d, K::Con, &source.text) == Some(name)
            });
            return (decl.and_then(|decl| find_field(module, decl, label, labels, &source.text)))
                .into_iter()
                .collect();
        }
        // `div { class_name = … }`: the record of the function applied
        let path = tree::path_to(&m.tree, offset);
        let callee = path
            .iter()
            .rev()
            .find(|n| n.kind == K::AppExpr)
            .and_then(|app| app.nodes().next())
            .and_then(|head| match m.typing.names.get(&head.range())? {
                Ref::Value { module, name } => Some((module.clone(), name.clone())),
                _ => None,
            });
        if let Some((module, name)) = callee
            && let Some(source) = self.source(&module)
            && let Some(sig) = source.tree.nodes().find(|d| {
                d.kind == K::Signature && tree::name_of(d, K::Ident, &source.text) == Some(&name)
            })
            && let Some(found) = find_field(&module, sig, label, labels, &source.text)
        {
            return vec![found];
        }
        // records with these labels: each is a candidate, none is evidence
        let mut found = Vec::new();
        for m in &self.analysis.modules {
            let text = self.text(m.file);
            for decl in m.tree.nodes() {
                found.extend(find_field(&m.name, decl, label, labels, text));
            }
        }
        let mut others: Vec<&String> = Vec::new();
        for r in m.typing.names.values() {
            if let Ref::Value { module, .. } = r
                && self.analysis.module(module).is_none()
                && !others.contains(&module)
            {
                others.push(module);
            }
        }
        for module in others {
            let Some(source) = self.source(module) else {
                continue;
            };
            for decl in source.tree.nodes() {
                found.extend(find_field(module, decl, label, labels, &source.text));
            }
        }
        found
    }
}

/// The field `label` of a record type in `decl` with exactly `labels`.
fn find_field(
    module: &str,
    decl: &Node,
    label: &str,
    labels: &[&str],
    text: &str,
) -> Option<Declared> {
    fn walk<'n>(
        path: &mut Vec<&'n Node>,
        node: &'n Node,
        label: &str,
        labels: &[&str],
        text: &str,
    ) -> Option<Vec<&'n Node>> {
        path.push(node);
        if node.kind == K::RecordType {
            let fields: Vec<&Node> = node
                .nodes()
                .filter(|n| n.kind == K::RecordTypeField)
                .collect();
            let mut names: Vec<&str> = fields
                .iter()
                .filter_map(|f| tree::name_of(f, K::Ident, text))
                .collect();
            sort_strs(&mut names);
            if names == labels
                && let Some(field) = fields
                    .iter()
                    .find(|f| tree::name_of(f, K::Ident, text) == Some(label))
            {
                path.push(field);
                return Some(path.clone());
            }
        }
        for child in node.nodes() {
            if let Some(found) = walk(path, child, label, labels, text) {
                return Some(found);
            }
        }
        path.pop();
        None
    }
    let path = walk(&mut Vec::new(), decl, label, labels, text)?;
    let field = *path.last()?;
    Some(written(module, &path[..path.len()], field, text))
}

/// A written field: its type as the source writes it, its comment, and the
/// innermost declaration or constructor around it.
fn written(module: &str, path: &[&Node], field: &Node, text: &str) -> Declared {
    let written = field
        .nodes()
        .find(|n| n.kind != K::Attribute)
        .map_or_else(String::new, |t| {
            t.text(text)
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
        });
    let doc = path
        .iter()
        .rev()
        .nth(1)
        .and_then(|parent| doc::leading_doc(parent, field, text));
    let label = field
        .child_tokens()
        .find(|t| t.kind == K::Ident)
        .map_or_else(|| field.range(), |t| (t.start, t.end));
    let owner = path.iter().rev().find_map(|n| match n.kind {
        K::Variant | K::TypeDecl => tree::name_of(n, K::Con, text),
        K::Signature => tree::name_of(n, K::Ident, text),
        K::ForeignDecl | K::ForeignEntry => foreign_words(n).1.map(|t| t.text(text)),
        _ => None,
    });
    Declared {
        module: module.to_owned(),
        label,
        owner: owner.map(str::to_owned),
        written,
        optional: field.has_token(K::Question),
        mode: fields::mode_token(field).map_or_else(String::new, |t| format!("{} ", t.text(text))),
        doc,
    }
}

fn describe(
    label: &str,
    ty: &str,
    declared: Option<&Declared>,
    optional: bool,
    as_declaration: bool,
) -> String {
    let mode = declared.map_or("", |d| d.mode.as_str());
    let mut out = if optional && as_declaration {
        format!("```flick\n{mode}{label}? : {ty}\n```")
    } else {
        format!("```flick\n{mode}{label} : {ty}\n```")
    };
    if let Some(d) = declared {
        if let Some(doc) = &d.doc {
            out.push_str("\n\n");
            out.push_str(doc);
        }
        out.push_str("\n\n");
        let kind = if optional { "optional field" } else { "field" };
        match &d.owner {
            Some(owner) => _ = write!(out, "{kind} of `{owner}` from `{}`", d.module),
            None => _ = write!(out, "from `{}`", d.module),
        }
        if optional {
            out.push_str(" (defaults to `None` when omitted)");
        }
    } else if optional {
        out.push_str("\n\noptional field (defaults to `None` when omitted)");
    }
    out
}

#[cfg(test)]
#[path = "fields_tests.rs"]
mod tests;
