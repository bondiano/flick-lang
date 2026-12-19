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
use crate::source::FileId;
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
        let written: BTreeSet<&str> = (spread[root_len..].split(';'))
            .filter_map(|field| {
                if let Some((label, _)) = field.split_once('=') {
                    Some(label.trim())
                } else {
                    let trimmed = field.trim();
                    (!trimmed.is_empty()
                        && trimmed.chars().all(|c| c.is_alphanumeric() || c == '_'))
                    .then_some(trimmed)
                }
            })
            .collect();
        let mut fields = Vec::new();
        self.record_fields(file, &record, &mut fields, 0);
        Some(
            (fields.into_iter())
                .filter(|(label, _)| !written.contains(label.as_str()))
                .map(|(label, t)| item(&label, CompletionKind::Field, Some(show_type(&t))))
                .collect(),
        )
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
        let used: BTreeSet<u32> = (tokens.iter())
            .filter_map(|t| placeholder_index(&inner[t.start as usize..t.end as usize]))
            .collect();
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
