//! `:fix` and `:fix!` support for [`Session`]: collects safe fixes from the
//! last failed phrase, formats a readable diff, and lists unsafe fixes without
//! ever applying them automatically.

use std::cmp::Reverse;
use std::collections::BTreeSet;
use std::fmt::Write as _;

use super::Session;

use crate::diagnostics::{Diagnostic, Edit};
use crate::source::FileId;

const ANSI_RED: &str = "\x1b[31m";
const ANSI_GREEN: &str = "\x1b[32m";
const ANSI_DIM: &str = "\x1b[2m";
const ANSI_RESET: &str = "\x1b[0m";

/// The most recent phrase that failed checking in a [`Session`].
#[derive(Debug, Clone)]
pub struct FailedPhrase {
    pub input: String,
    pub file: FileId,
    pub diagnostics: Vec<Diagnostic>,
}

/// An unsafe suggested fix that `:fix` / `:fix!` reports but never auto-applies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnsafeFixNote {
    pub code: String,
    pub message: String,
}

/// Computed fix plan for the most recent failed phrase.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixPlan {
    pub original: String,
    /// Rewritten phrase after applying non-overlapping safe fixes, when at least
    /// one safe fix changes the phrase.
    pub rewritten: Option<String>,
    /// Descriptions of safe fixes that were applied.
    pub applied_safe: Vec<String>,
    /// Unsafe fixes present on the diagnostics (never applied automatically).
    pub unsafe_fixes: Vec<UnsafeFixNote>,
}

impl Session {
    /// Returns the most recent failed phrase recorded by this session, if any.
    #[must_use]
    pub fn last_failed(&self) -> Option<&FailedPhrase> {
        self.last_failed.as_ref()
    }

    /// Computes the [`FixPlan`] for the most recent failed phrase, returning
    /// `None` if there is no pending failed phrase.
    #[must_use]
    pub fn plan_last_fix(&self) -> Option<FixPlan> {
        let failed = self.last_failed.as_ref()?;
        Some(build_fix_plan(failed))
    }

    pub(super) fn record_failed(&mut self, input: &str, file: FileId, diagnostics: &[Diagnostic]) {
        self.last_failed = Some(FailedPhrase {
            input: input.to_owned(),
            file,
            diagnostics: diagnostics.to_vec(),
        });
    }

    pub(super) fn clear_failed(&mut self) {
        self.last_failed = None;
    }
}

fn build_fix_plan(failed: &FailedPhrase) -> FixPlan {
    let mut safe_candidates: Vec<(&str, &[Edit])> = Vec::new();
    let mut unsafe_fixes: Vec<UnsafeFixNote> = Vec::new();
    let mut seen_unsafe: BTreeSet<(String, String)> = BTreeSet::new();

    for diag in &failed.diagnostics {
        let code = diag.code.to_string();
        for fix in &diag.fixes {
            if fix.edits.is_empty() {
                continue;
            }
            if fix.safe {
                if edits_valid_for(&fix.edits, failed.file, &failed.input) {
                    safe_candidates.push((fix.message.as_str(), &fix.edits));
                }
            } else if seen_unsafe.insert((code.clone(), fix.message.clone())) {
                unsafe_fixes.push(UnsafeFixNote {
                    code: code.clone(),
                    message: fix.message.clone(),
                });
            }
        }
    }

    let (applied_safe, edits) = select_non_overlapping(&safe_candidates);
    let rewritten = if edits.is_empty() {
        None
    } else {
        let mut next = failed.input.clone();
        for edit in edits {
            next.replace_range(edit.span.range(), &edit.replacement);
        }
        (next != failed.input).then_some(next)
    };

    FixPlan {
        original: failed.input.clone(),
        rewritten,
        applied_safe,
        unsafe_fixes,
    }
}

fn edits_valid_for(edits: &[Edit], file: FileId, text: &str) -> bool {
    edits.iter().all(|e| {
        let start = e.span.start as usize;
        let end = e.span.end as usize;
        e.span.file == file
            && start <= end
            && end <= text.len()
            && text.is_char_boundary(start)
            && text.is_char_boundary(end)
    })
}

/// Selects non-overlapping safe fixes whole-or-nothing and returns their edits
/// sorted last-first for safe in-place `replace_range` application.
fn select_non_overlapping<'a>(fixes: &[(&str, &'a [Edit])]) -> (Vec<String>, Vec<&'a Edit>) {
    let overlaps = |a: &Edit, b: &Edit| {
        (a.span.start < b.span.end && b.span.start < a.span.end)
            || (a.span.start == b.span.start && a.span.end == b.span.end)
    };
    let mut applied_messages = Vec::new();
    let mut taken: Vec<&'a Edit> = Vec::new();
    for &(message, edits) in fixes {
        if !edits.iter().any(|e| taken.iter().any(|t| overlaps(e, t))) {
            applied_messages.push(message.to_owned());
            taken.extend(edits);
        }
    }
    taken.sort_by_key(|e| Reverse((e.span.start, e.span.end)));
    (applied_messages, taken)
}

/// Formats a readable line-by-line diff between `original` and `rewritten`.
#[must_use]
pub fn format_fix_diff(original: &str, rewritten: &str, color: bool) -> String {
    let old_lines: Vec<&str> = original.lines().collect();
    let new_lines: Vec<&str> = rewritten.lines().collect();

    let mut prefix = 0usize;
    while prefix < old_lines.len()
        && prefix < new_lines.len()
        && old_lines[prefix] == new_lines[prefix]
    {
        prefix += 1;
    }

    let mut suffix = 0usize;
    while suffix < old_lines.len().saturating_sub(prefix)
        && suffix < new_lines.len().saturating_sub(prefix)
        && old_lines[old_lines.len() - 1 - suffix] == new_lines[new_lines.len() - 1 - suffix]
    {
        suffix += 1;
    }

    let mut out = String::new();
    for line in &old_lines[..prefix] {
        push_diff_line(&mut out, ' ', line, color);
    }
    for line in &old_lines[prefix..old_lines.len() - suffix] {
        push_diff_line(&mut out, '-', line, color);
    }
    for line in &new_lines[prefix..new_lines.len() - suffix] {
        push_diff_line(&mut out, '+', line, color);
    }
    for line in &old_lines[old_lines.len() - suffix..] {
        push_diff_line(&mut out, ' ', line, color);
    }
    if out.ends_with('\n') {
        out.pop();
    }
    out
}

fn push_diff_line(out: &mut String, sigil: char, line: &str, color: bool) {
    if !color {
        let _ = writeln!(out, "{sigil} {line}");
        return;
    }
    let ansi = match sigil {
        '-' => ANSI_RED,
        '+' => ANSI_GREEN,
        _ => ANSI_DIM,
    };
    let _ = writeln!(out, "{ansi}{sigil} {line}{ANSI_RESET}");
}

/// Formats a complete human-readable report for [`FixPlan`], including the diff
/// when safe fixes apply and any unsafe fixes that were intentionally skipped.
#[must_use]
pub fn format_fix_report(plan: &FixPlan, color: bool) -> String {
    let mut out = String::new();
    if let Some(rewritten) = plan.rewritten.as_deref() {
        for msg in &plan.applied_safe {
            let _ = writeln!(out, "safe fix: {msg}");
        }
        out.push_str(&format_fix_diff(&plan.original, rewritten, color));
        if !plan.unsafe_fixes.is_empty() {
            out.push('\n');
            append_unsafe_list(&mut out, &plan.unsafe_fixes);
        }
    } else if !plan.unsafe_fixes.is_empty() {
        out.push_str("no safe fixes available for the last failed phrase (nothing changed)\n");
        append_unsafe_list(&mut out, &plan.unsafe_fixes);
    } else {
        out.push_str("no fixes available for the last failed phrase (nothing changed)");
    }
    out
}

fn append_unsafe_list(out: &mut String, unsafe_fixes: &[UnsafeFixNote]) {
    out.push_str("unsafe fixes (not applied):");
    for note in unsafe_fixes {
        let _ = write!(out, "\n  [{}] {}", note.code, note.message);
    }
}
