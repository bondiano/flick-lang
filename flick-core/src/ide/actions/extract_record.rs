//! Group selected record type fields under a fresh field and a transparent alias.

use std::collections::HashSet;

use super::super::{Ide, tree};
use super::define_type::free_parameters;
use super::lexical::pick_fresh_name;
use super::{Action, edit, to_u32};
use crate::diagnostics::apply_fixes;
use crate::source::FileId;
use crate::syntax::cst::{Node, Token};
use crate::syntax::kind::{SyntaxKind as K, keyword};

#[cfg(test)]
mod tests;

impl Ide<'_> {
    pub(super) fn extract_record(&self, file: FileId, start: u32, end: u32) -> Option<Action> {
        let text = self.text(file);
        let selection = text.get(start as usize..end as usize)?;
        let trimmed = selection.trim();
        let body = trimmed.strip_suffix(';').unwrap_or(trimmed).trim_end();
        if body.is_empty() {
            return None;
        }
        let start = start + to_u32(selection.len() - selection.trim_start().len());
        let end = start + to_u32(body.len());
        let module = self.module(file)?;
        let path = tree::path_to(&module.tree, start);
        let decl = *path.iter().find(|n| n.kind == K::TypeDecl)?;
        let record = *path.iter().rev().find(|n| n.kind == K::RecordType)?;
        if path.iter().any(|n| n.kind == K::InlineModuleDecl) {
            return None;
        }

        let fields: Vec<_> = record
            .nodes()
            .filter(|n| n.kind == K::RecordTypeField)
            .collect();
        let selected = selected_fields(record, &fields, start, end)?;
        let labels = selected
            .iter()
            .map(|f| label(f))
            .collect::<Option<Vec<_>>>()?;
        let names: Vec<_> = labels.iter().map(|t| t.text(text)).collect();
        let (base, inner) = split_names(&names);
        let taken = fields
            .iter()
            .filter_map(|f| label(f))
            .map(|t| t.text(text).to_owned())
            .collect();
        let field = pick_fresh_name(base, &taken);
        let types = self.in_scope(module).types.keys().cloned().collect();
        let alias = pick_fresh_name(&type_name(base), &types);
        let (params, args) = parameters(decl, selected, text)?;
        let newline = if text.contains("\r\n") { "\r\n" } else { "\n" };
        let moved: Vec<_> = selected
            .iter()
            .zip(labels)
            .zip(inner)
            .map(|((node, token), name)| {
                let (s, e) = node.range();
                let before = &text[s as usize..token.start as usize];
                let after = &text[token.end as usize..e as usize];
                format!("{before}{name}{after}")
            })
            .collect();
        let record = if body.contains('\n') {
            let line = format!("{newline}  ");
            format!("{{{line}{}{newline}}}", moved.join(&line))
        } else {
            format!("{{ {} }}", moved.join("; "))
        };
        let at = decl.range().1;
        // Don't split a trailing comment off the declaration.
        if !text[at as usize..].split('\n').next()?.trim().is_empty() {
            return None;
        }
        let declaration = format!("{newline}{newline}type alias {alias}{params} = {record}");
        let edits = vec![
            edit(file, start, end, format!("{field} : {alias}{args}")),
            edit(file, at, at, declaration),
        ];
        // Moving fields changes the record's shape. Existing constructors
        // or field accesses in this module can make the rewrite invalid.
        let candidate = apply_fixes(text, vec![edits.as_slice()]);
        self.candidate_checks(file, &candidate, None)
            .then(|| Action {
                title: format!("extract record `{alias}`"),
                kind: "refactor.extract",
                edits,
            })
    }
}

fn selected_fields<'a>(
    record: &Node,
    fields: &'a [&'a Node],
    start: u32,
    end: u32,
) -> Option<&'a [&'a Node]> {
    let first = fields.iter().position(|f| f.range().0 == start)?;
    let last = fields.iter().position(|f| f.range().1 == end)?;
    if first >= last {
        return None;
    }
    // A comment between siblings can describe either of them. Leave it
    // attached to the original field rather than guessing which to move.
    let left = fields[..first]
        .last()
        .map_or(record.range().0, |f| f.range().1);
    let right = fields
        .get(last + 1)
        .map_or(record.range().1, |f| f.range().0);
    if record
        .tokens()
        .iter()
        .any(|t| t.kind.is_comment() && t.start >= left && t.end <= right)
    {
        return None;
    }
    let selected = &fields[first..=last];
    if selected
        .iter()
        .any(|f| f.nodes().any(|n| n.kind == K::Attribute))
    {
        return None;
    }
    Some(selected)
}

fn label(field: &Node) -> Option<Token> {
    field.child_tokens().find(|t| t.kind == K::Ident)
}

fn parameters(decl: &Node, fields: &[&Node], text: &str) -> Option<(String, String)> {
    let mut free = Vec::new();
    for field in fields {
        free_parameters(field, text, &mut Vec::new(), &mut free);
    }
    let mut params = String::new();
    let mut args = String::new();
    for param in decl.nodes().filter(|n| n.kind == K::TypeParam) {
        let name = tree::name_of(param, K::Ident, text)?;
        if free.contains(&name) {
            let (from, to) = param.range();
            params.push(' ');
            params.push_str(&text[from as usize..to as usize]);
            args.push(' ');
            args.push_str(name);
        }
    }
    Some((params, args))
}

fn type_name(field: &str) -> String {
    let mut name = String::new();
    for part in field.split('_') {
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            name.extend(first.to_uppercase());
            name.push_str(chars.as_str());
        }
    }
    name
}

/// Split on a shared word boundary, so `author_name` and `author_url`
/// become `author` with `name` and `url`. Also accept `authorName`.
fn split_names<'a>(names: &[&'a str]) -> (&'a str, Vec<String>) {
    let first = names[0];
    for (at, ch) in first.char_indices().rev() {
        if at == 0 || (ch != '_' && !ch.is_ascii_uppercase()) {
            continue;
        }
        let base = &first[..at];
        let prefix = &first[..at + usize::from(ch == '_')];
        if keyword(base).is_some() || !base.starts_with(|c: char| c.is_ascii_lowercase()) {
            continue;
        }
        let inner = names
            .iter()
            .map(|name| {
                let rest = name.strip_prefix(prefix)?;
                let initial = rest.as_bytes().first()?;
                if !initial.is_ascii_alphabetic() || (ch != '_' && !initial.is_ascii_uppercase()) {
                    return None;
                }
                let mut label = rest.to_owned();
                if rest.bytes().all(|c| c.is_ascii_uppercase()) {
                    label.make_ascii_lowercase();
                } else {
                    label.get_mut(..1)?.make_ascii_lowercase();
                }
                keyword(&label)
                    .is_none_or(K::is_record_label)
                    .then_some(label)
            })
            .collect::<Option<Vec<_>>>();
        if let Some(inner) = inner
            && inner.iter().collect::<HashSet<_>>().len() == inner.len()
        {
            return (base, inner);
        }
    }
    ("details", names.iter().map(|s| (*s).to_owned()).collect())
}
