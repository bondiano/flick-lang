//! The record a path from a placeholder reads: `_.`, `_1.address.` or
//! `_2.` in a section, closed or not. The function the section's place
//! expects gives each parameter its type, a later argument included, as in
//! `List.map (_.name) users`, before the section's own uses narrow it; the
//! field of each step written after the placeholder follows.

use std::collections::BTreeSet;

use super::Ide;
use super::complete::{Completion, CompletionKind, item};
use super::hints::strip;
use super::paths::option_item;
use super::tree;
use crate::sort::filled;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::{self, placeholder_index};
use crate::types::{Type, show_type};

impl Ide<'_> {
    /// The record the `.` at `offset` reads when the path before it starts
    /// at a placeholder; `None` when it does not, or the place expects no
    /// function.
    pub(super) fn placeholder_receiver(&self, file: FileId, offset: u32) -> Option<Type> {
        let text = &self.sources.get(file).text;
        let before = &text[..offset as usize];
        let start = before
            .trim_end_matches(|c: char| c.is_alphanumeric() || matches!(c, '_' | '.' | '?' | '\''))
            .len();
        let mut steps = before[start..].split('.');
        let root = steps.next()?;
        let index = if root == "_" {
            1
        } else {
            placeholder_index(root)?
        };
        let mut ty = self.placeholder_type(file, &before[..start], index)?;
        // after an optional step, the path reads inside the `Option`
        let mut inside = false;
        for step in steps {
            let label = step.strip_prefix('?').inspect(|_| inside = true);
            if inside {
                ty = option_item(&ty).unwrap_or(ty);
            }
            let mut fields = Vec::new();
            self.record_fields(file, &ty, &mut fields, 0);
            let label = label.unwrap_or(step);
            ty = fields.into_iter().find(|(l, _)| l == label)?.1;
        }
        // a `.?` here reads inside the `Option` too
        if inside || text[offset as usize..].starts_with(".?") {
            ty = option_item(&ty).unwrap_or(ty);
        }
        Some(ty)
    }
}

impl Ide<'_> {
    /// The type of parameter `index` of the section that `before`, the text
    /// up to a placeholder, leaves open: the function its place expects.
    fn placeholder_type(&self, file: FileId, before: &str, index: u32) -> Option<Type> {
        let open = opening(before, '(')?;
        let expected = self.expected(file, open)?;
        expected.types().iter().find_map(|t| parameter(t, index))
    }

    /// The nested record type reached by a dotted update path prefix inside a
    /// record spread (`{ ...state; user.` or `{ ...state; user.address.`).
    pub(super) fn update_path_receiver(&self, file: FileId, offset: u32) -> Option<Type> {
        let m = self.module(file)?;
        let text = &self.sources.get(file).text;
        let before = &text[..offset as usize];
        let path_start = before
            .trim_end_matches(|c: char| c.is_alphanumeric() || c == '_' || c == '.')
            .len();
        let prefix = &before[path_start..];
        if prefix.is_empty() || prefix.starts_with('.') || prefix.ends_with('.') {
            return None;
        }
        let before_prefix = &before[..path_start];
        let entry_boundary = before_prefix.trim_end_matches([' ', '\t']);
        if !(entry_boundary.ends_with(';') || entry_boundary.ends_with('\n'))
            || entry_boundary.trim_end().ends_with('=')
        {
            return None;
        }
        let brace = opening(before_prefix, '{')? as usize;
        let inside = &before_prefix[brace + 1..];
        let spread_trimmed = inside.trim_start();
        let after_dots = spread_trimmed.strip_prefix("...")?;
        let spread_start = brace + 1 + (inside.len() - spread_trimmed.len()) + 3;
        let spread_end_rel = after_dots.find([';', '\n']).unwrap_or(after_dots.len());
        let spread_slice = &after_dots[..spread_end_rel];
        let spread_expr = spread_slice.trim();
        if spread_expr.is_empty() {
            return None;
        }
        let spread_expr_start =
            spread_start + (spread_slice.len() - spread_slice.trim_start().len());
        let spread_expr_end = spread_expr_start + spread_expr.len();
        let mut ty = match spread_expr {
            "_" => self.placeholder_type(file, &text[..spread_expr_start], 1),
            _ if spread_expr.starts_with('_')
                && spread_expr[1..].chars().all(|c| c.is_ascii_digit()) =>
            {
                self.placeholder_type(
                    file,
                    &text[..spread_expr_start],
                    placeholder_index(spread_expr)?,
                )
            }
            _ => {
                let start = u32::try_from(spread_expr_start).ok()?;
                let end = u32::try_from(spread_expr_end).ok()?;
                m.typing.types.get(&(start, end)).cloned().or_else(|| {
                    m.typing
                        .types
                        .iter()
                        .filter(|(r, _)| r.0 >= start && r.1 == end)
                        .max_by_key(|(r, _)| r.1 - r.0)
                        .map(|(_, t)| t.clone())
                })
            }
        }?;
        for seg in prefix.split('.') {
            let mut fields = Vec::new();
            self.record_fields(file, &ty, &mut fields, 0);
            ty = fields.into_iter().find(|(l, _)| l == seg)?.1;
        }
        Some(ty)
    }

    /// All labels of a projection read the same input. A label being
    /// edited can still complete to itself, but its siblings are taken.
    pub(super) fn projection_fields(&self, file: FileId, offset: u32) -> Option<Vec<Completion>> {
        let m = self.module(file)?;
        let text = self.text(file);
        let brace = opening(&text[..offset as usize], '{')?;
        if !text[..brace as usize].ends_with('.') {
            return None;
        }
        let path = tree::path_to(&m.tree, brace);
        let projection = path.iter().find(|n| n.kind == K::ProjectionExpr)?;
        let written = filled(
            projection
                .nodes()
                .filter_map(Node::record_field_label)
                .filter(|t| !(t.start <= offset && offset <= t.end))
                .map(|t| t.text(text)),
        );
        let mut fields = Vec::new();
        if let Some(record) = m
            .typing
            .types
            .get(&projection.range())
            .and_then(|ty| parameter(ty, 1))
        {
            self.record_fields_info(file, &record, &mut fields, 0);
        }
        // An empty or unfinished projection may have no inferred type yet.
        if fields.is_empty()
            && let Some(record) = self.expected_parameter(file, projection.range().0)
        {
            self.record_fields_info(file, &record, &mut fields, 0);
        }
        Some(record_field_completions(fields, &written))
    }

    /// The labels a record update `{ ...r; ` may set at `offset`, its root
    /// a placeholder or a name: the fields of `r`'s record not yet written.
    pub(super) fn update_fields(&self, file: FileId, offset: u32) -> Option<Vec<Completion>> {
        let m = self.module(file)?;
        let text = &self.sources.get(file).text;
        let before = &text[..offset as usize];
        let label_start = before.trim_end_matches(|c: char| c.is_alphanumeric() || c == '_');
        if !label_start.trim_end().ends_with(';') {
            return None;
        }
        let brace = opening(label_start, '{')? as usize;
        let inside = &label_start[brace + 1..];
        let spread = inside.trim_start().strip_prefix("...")?;
        let root_len = spread.find(|c: char| !(c.is_alphanumeric() || c == '_'))?;
        let root = &spread[..root_len];
        let root_at = label_start.len() - spread.len();
        let record = match root {
            "_" => self.placeholder_type(file, &text[..root_at], 1),
            _ if root.starts_with('_') => {
                self.placeholder_type(file, &text[..root_at], placeholder_index(root)?)
            }
            _ => {
                let at = u32::try_from(root_at).ok()?;
                (m.typing
                    .types
                    .get(&(at, at + u32::try_from(root_len).ok()?)))
                .cloned()
            }
        }?;
        let written = written_labels(&spread[root_len..], &[';']);
        let mut fields = Vec::new();
        self.record_fields_info(file, &record, &mut fields, 0);
        Some(record_field_completions(fields, &written))
    }

    /// The labels a record literal `{ ` or `{ a = 1; ` may set at `offset`
    /// when its place expects a record type: missing required fields first,
    /// followed by missing optional fields marked `(optional)`.
    pub(super) fn record_literal_fields(
        &self,
        file: FileId,
        offset: u32,
    ) -> Option<Vec<Completion>> {
        let m = self.module(file)?;
        let text = &self.sources.get(file).text;
        let before = &text[..offset as usize];
        let label_start = before.trim_end_matches(|c: char| c.is_alphanumeric() || c == '_');
        let line_trimmed = label_start.trim_end_matches([' ', '\t']);
        let at_entry_start = if line_trimmed.ends_with('{') || line_trimmed.ends_with(';') {
            true
        } else if line_trimmed.ends_with('\n') {
            let prev = line_trimmed.trim_end();
            !prev.ends_with('=')
                && !prev.ends_with(':')
                && !prev.ends_with("->")
                && !prev.ends_with('|')
        } else {
            false
        };
        if !at_entry_start {
            return None;
        }
        let brace = opening(label_start, '{')?;
        let path = tree::path_to(&m.tree, brace);
        if path.iter().any(|n| {
            matches!(
                n.kind,
                K::RecordType
                    | K::EffectAnnot
                    | K::TypeDecl
                    | K::DoExpr
                    | K::TaskExpr
                    | K::LazyExpr
                    | K::ScopeExpr
                    | K::MutExpr
                    | K::PluginExpr
            )
        }) {
            return None;
        }
        let inside = &label_start[brace as usize + 1..];
        if inside.trim_start().starts_with("...") {
            return None;
        }
        let mut expected = self.around_types(file, brace);
        if expected.is_empty() {
            expected = self
                .expected(file, brace)
                .map_or_default(|e| e.types().to_vec());
        }
        let mut fields = Vec::new();
        for ty in expected {
            self.record_fields_info(file, &ty, &mut fields, 0);
            if !fields.is_empty() {
                break;
            }
        }
        if fields.is_empty() {
            return None;
        }
        let written = written_labels(inside, &[';', '\n']);
        Some(record_field_completions(fields, &written))
    }

    /// The placeholders a section may take at `offset`, where a word starting
    /// with `_` is being written: each index the section uses, then the next
    /// one, so no index is skipped.
    pub(super) fn placeholder_names(&self, file: FileId, offset: u32) -> Option<Vec<Completion>> {
        let text = &self.sources.get(file).text;
        // the word around `offset`: an editor asks at its start or its end
        let ident = |c: char| c.is_alphanumeric() || c == '_';
        let at = offset as usize;
        let start = text[..at].trim_end_matches(ident).len();
        let end = at
            + text[at..]
                .find(|c: char| !ident(c))
                .unwrap_or(text.len() - at);
        let word = &text[start..end];
        if !word.starts_with('_') || word[1..].contains(|c: char| !c.is_ascii_digit()) {
            return None;
        }
        let section = &text[..start];
        let open = opening(section, '(')? as usize;
        let inner = &section[open..];
        let (tokens, _) = lexer::lex(inner, FileId::default());
        let used: BTreeSet<u32> = filled(
            (tokens.iter())
                .filter_map(|t| placeholder_index(&inner[t.start as usize..t.end as usize])),
        );
        let next = used.last().map_or(1, |last| last + 1);
        let typed = |index| {
            let ty = self.placeholder_type(file, section, index);
            ty.map(|t| show_type(&t))
        };
        Some(
            (used.iter().copied())
                .map(|i| (i, "used"))
                .chain([(next, "the next parameter")])
                .map(|(i, what)| {
                    let mut c = item(&format!("_{i}"), CompletionKind::Local, typed(i));
                    c.documentation = Some(format!("parameter {i} of the section, {what}"));
                    c
                })
                .collect(),
        )
    }
}

/// The labels the entries of a record literal set: `a = 1`, or `a` alone.
fn written_labels<'a>(entries: &'a str, separators: &[char]) -> BTreeSet<&'a str> {
    filled(entries.split(separators).filter_map(|entry| {
        if let Some((label, _)) = entry.split_once('=') {
            Some(label.trim())
        } else {
            let trimmed = entry.trim();
            (!trimmed.is_empty() && trimmed.chars().all(|c| c.is_alphanumeric() || c == '_'))
                .then_some(trimmed)
        }
    }))
}

/// Formats record field completions with required fields ordered ahead of
/// optional fields (which are annotated as `(optional)`).
fn record_field_completions(
    fields: Vec<(String, Type, bool)>,
    written: &BTreeSet<&str>,
) -> Vec<Completion> {
    let mut items: Vec<Completion> = fields
        .into_iter()
        .filter(|(label, _, _)| !written.contains(label.as_str()))
        .map(|(label, ty, optional)| {
            let detail = if optional {
                format!("{} (optional)", show_type(&ty))
            } else {
                show_type(&ty)
            };
            let mut c = item(&label, CompletionKind::Field, Some(detail));
            if optional {
                c.sort = 1;
            }
            c
        })
        .collect();
    items.sort_by(|a, b| a.sort.cmp(&b.sort).then_with(|| a.label.cmp(&b.label)));
    items
}

/// Parameter `index`, counted from 1, of the function type `ty`.
fn parameter(ty: &Type, index: u32) -> Option<Type> {
    let mut ty = strip(ty);
    for _ in 1..index {
        let Type::Fun { result, .. } = ty else {
            return None;
        };
        ty = strip(result);
    }
    match ty {
        Type::Fun { param, .. } => Some((**param).clone()),
        _ => None,
    }
}

/// The offset of the innermost `open` that `before` leaves open. A section
/// `(` is found through the records and lists it holds open, which own no
/// placeholders; a record `{` is the innermost bracket left open.
fn opening(before: &str, open: char) -> Option<u32> {
    let mut depth = 0_u32;
    for (at, c) in before.char_indices().rev() {
        match c {
            ')' | '}' | ']' => depth += 1,
            '(' | '{' | '[' if depth > 0 => depth -= 1,
            c if c == open => return u32::try_from(at).ok(),
            '{' | '[' if open == '(' => {}
            '(' | '{' | '[' => return None,
            _ => {}
        }
    }
    None
}
