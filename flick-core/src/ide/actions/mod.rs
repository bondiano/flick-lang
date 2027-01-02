//! Code actions that rewrite code without a diagnostic asking for it:
//! adding a signature, matching on a variable, qualifying a name,
//! extracting or inlining a variable, and keeping one in a `Ref`.

mod accessor;
mod alternatives;
mod branches;
mod callback;
mod catch_try;
mod checked;
mod collapse_match;
mod defer;
mod define_type;
mod extract;
mod extract_function;
mod extract_record;
mod function_clauses;
mod let_else;
mod lexical;
mod match_on;
mod optional_path;
mod orelse;
mod pipeline;
mod qualify;
mod result_block;
mod section;
mod signature;
mod to_ref;
mod unreachable;
mod unwrap;

use std::borrow::Cow;

use super::Ide;
use crate::diagnostics::{Diagnostic, Edit};
use crate::source::{FileId, SourceMap, Span};
use crate::types;

type AnalyzeEdit<'a> = dyn FnMut(&str) -> Option<(SourceMap, Vec<Diagnostic>)> + 'a;

/// A rewrite: what it does, its LSP kind and its edits.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Action {
    pub title: String,
    pub kind: &'static str,
    pub edits: Vec<Edit>,
}

impl Ide<'_> {
    /// The rewrites offered for the range `start..end` of `file`.
    pub fn actions(&self, file: FileId, start: u32, end: u32) -> Vec<Action> {
        self.collect_actions(file, start, end, None)
    }

    /// Check alternative clause rewrites against a fresh analysis of this
    /// project's sources with the candidate replacing the edited document.
    pub fn actions_with_analysis(
        &self,
        file: FileId,
        start: u32,
        end: u32,
        check: &mut AnalyzeEdit<'_>,
    ) -> Vec<Action> {
        self.collect_actions(file, start, end, Some(check))
    }

    fn collect_actions(
        &self,
        file: FileId,
        start: u32,
        end: u32,
        check: Option<&mut AnalyzeEdit<'_>>,
    ) -> Vec<Action> {
        let text = &self.sources.get(file).text;
        let start = super::complete::clamp_offset(text, start);
        let end = super::complete::clamp_offset(text, end).max(start);
        let mut out: Vec<Action> = Vec::new();
        #[cfg(not(slim))]
        out.extend(self.scaffold_laws(file, start));
        out.extend(self.add_signature(file, start));
        out.extend(self.infer_todo_signature(file, start));
        out.extend(self.missing_type_actions(file, start));
        out.extend(self.let_else_actions(file, start));
        out.extend(self.match_on(file, start));
        out.extend(self.expand_wildcard(file, start));
        out.extend(self.merge_arms(file, start));
        out.extend(self.collapse_match(file, start));
        out.extend(self.split_arm(file, start));
        out.extend(self.remove_unreachable_arm(file, start));
        out.extend(self.function_clauses(file, start, end, check));
        out.extend(self.expand_orelse(file, start));
        out.extend(self.fold_match_to_orelse(file, start));
        out.extend(self.qualify(file, start));
        out.extend(self.extract(file, start, end));
        out.extend(self.extract_function(file, start, end));
        out.extend(self.extract_record(file, start, end));
        out.extend(self.to_use(file, start));
        out.extend(self.to_callback(file, start));
        out.extend(self.to_pipeline(file, start));
        out.extend(self.to_call(file, start));
        out.extend(self.inline(file, start));
        out.extend(self.to_ref(file, start));
        out.extend(self.defer_actions(file, start));
        out.extend(self.result_block(file, start));
        out.extend(self.unwrap_actions(file, start));
        out.extend(self.catch_to_try(file, start));
        out.extend(self.try_to_catch(file, start));
        out.extend(self.to_accessor(file, start));
        out.extend(self.to_function(file, start));
        out.extend(self.shorten_to_section(file, start));
        out.extend(self.expand_section(file, start));
        out.extend(self.expand_nested(file, start));
        out.extend(self.number_placeholder(file, start));
        out.extend(self.to_composition(file, start));
        out.extend(self.reverse_composition(file, start));
        out.extend(self.swap_parameters(file, start));
        out.extend(self.wrap_hole(file, start));
        out.extend(self.bind_capture(file, start, end));
        out.extend(self.expand_optional_path(file, start));
        out.extend(self.to_optional_step(file, start));
        out.extend(self.to_plain_step(file, start));
        for action in &mut out {
            let edits = action.edits.iter_mut().map(|e| &mut e.replacement);
            for text in edits.chain([&mut action.title]) {
                if let Cow::Owned(path) = types::written(text) {
                    *text = path;
                }
            }
        }
        out
    }
}

/// The offset of the start of the line `offset` is on.
fn line_start(text: &str, offset: u32) -> u32 {
    text[..offset as usize]
        .rfind('\n')
        .map_or(0, |i| to_u32(i + 1))
}

/// The whitespace that starts the line `offset` is on.
fn indent_at(text: &str, offset: u32) -> &str {
    let line = &text[line_start(text, offset) as usize..];
    &line[..line.len() - line.trim_start_matches(' ').len()]
}

/// Whether only spaces come before `offset` on its line.
fn starts_line(text: &str, offset: u32) -> bool {
    text[line_start(text, offset) as usize..offset as usize]
        .chars()
        .all(|c| c == ' ')
}

fn edit(file: FileId, start: u32, end: u32, replacement: impl Into<String>) -> Edit {
    Edit {
        span: Span::new(file, start, end),
        replacement: replacement.into(),
    }
}

fn to_u32(n: usize) -> u32 {
    u32::try_from(n).expect("source offsets fit in u32")
}

#[cfg(test)]
mod accessor_tests;
#[cfg(test)]
mod alternatives_tests;
#[cfg(test)]
mod extract_tests;
#[cfg(test)]
mod function_clauses_tests;
#[cfg(test)]
mod grouped_import_tests;
#[cfg(test)]
mod lexical_tests;
#[cfg(test)]
mod optional_path_tests;
#[cfg(test)]
mod orelse_tests;
#[cfg(test)]
mod result_block_tests;
#[cfg(test)]
mod section_tests;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod to_ref_tests;
