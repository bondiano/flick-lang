//! The text of a promotion: the destination module with the selected name
//! exposed, the imports and the moved declarations added, and the unified
//! diff that shows it. Nothing else in the file changes.

use std::fmt::Write as _;

use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::parse;

/// Lines of context a hunk shows around a change.
const CONTEXT: usize = 2;

/// The lines from `at`, `removed` of them, replaced with `added`.
struct Edit {
    at: usize,
    removed: usize,
    added: Vec<String>,
}

/// The modules the file `text` imports.
pub(super) fn imported_modules(text: &str) -> Vec<String> {
    let parsed = parse(text, FileId::default());
    let path = |node: &Node| {
        let path = node.nodes().find(|n| n.kind == K::ModulePath)?;
        Some(path.text(text).trim().to_owned())
    };
    (parsed.tree.nodes())
        .filter(|n| n.kind == K::ImportDecl)
        .filter_map(path)
        .collect()
}

/// `original` with `exposed` added to an explicit exposing list, `imports`
/// after its last import and each of `blocks` at its end; and the diff of
/// the file at `shown` that makes it.
pub(super) fn promoted_text(
    original: &str,
    shown: &str,
    exposed: &str,
    imports: &[String],
    blocks: &[&str],
) -> (String, String) {
    let parsed = parse(original, FileId::default());
    let lines: Vec<&str> = original.split('\n').collect();
    let count = lines.len() - usize::from(original.ends_with('\n'));
    let line_of = |offset: u32| original[..offset as usize].matches('\n').count();
    let mut edits = Vec::new();
    let header = parsed.tree.nodes().find(|n| n.kind == K::ModuleHeader);
    if let Some((offset, text)) = header.and_then(|h| exposing_insert(h, exposed)) {
        let at = line_of(offset);
        let start: usize = lines[..at].iter().map(|l| l.len() + 1).sum();
        let column = offset as usize - start;
        let line = lines[at];
        let changed = format!("{}{text}{}", &line[..column], &line[column..]);
        edits.push(Edit {
            at,
            removed: 1,
            added: vec![changed],
        });
    }
    if !imports.is_empty() {
        let last_import = (parsed.tree.nodes())
            .filter(|n| n.kind == K::ImportDecl)
            .map(|n| n.range().1)
            .max();
        let (at, mut added) = match (last_import, header) {
            (Some(end), _) => (line_of(end - 1) + 1, Vec::new()),
            (None, Some(header)) => (line_of(header.range().1 - 1) + 1, vec![String::new()]),
            (None, None) => (0, Vec::new()),
        };
        added.extend(imports.iter().cloned());
        edits.push(Edit {
            at,
            removed: 0,
            added,
        });
    }
    let mut added = Vec::new();
    for block in blocks {
        added.push(String::new());
        added.extend(block.lines().map(str::to_owned));
    }
    edits.push(Edit {
        at: count,
        removed: 0,
        added,
    });
    let diff = unified(shown, &lines, count, &edits);
    let mut proposed: Vec<String> = lines.iter().map(|l| (*l).to_owned()).collect();
    for edit in edits.iter().rev() {
        let end = edit.at + edit.removed;
        proposed.splice(edit.at..end, edit.added.iter().cloned());
    }
    (proposed.join("\n"), diff)
}

/// Where the module header's exposing list takes `exposed`, and the text it
/// takes there; `None` when it exposes everything.
fn exposing_insert(header: &Node, exposed: &str) -> Option<(u32, String)> {
    let Some(exposing) = header.nodes().find(|n| n.kind == K::Exposing) else {
        let path = header.nodes().find(|n| n.kind == K::ModulePath)?;
        return Some((path.range().1, format!(" exposing ({exposed})")));
    };
    if exposing.tokens().iter().any(|t| t.kind == K::DotDot) {
        return None;
    }
    if let Some(item) = exposing.nodes().filter(|n| n.kind == K::ExposeItem).last() {
        return Some((item.range().1, format!(", {exposed}")));
    }
    let open = (exposing.tokens().into_iter()).find(|t| t.kind == K::LParen)?;
    Some((open.end, exposed.to_owned()))
}

/// The edits, sorted and apart, as unified diff hunks of `count` lines.
fn unified(shown: &str, lines: &[&str], count: usize, edits: &[Edit]) -> String {
    let mut out = format!("--- {shown}\n+++ {shown} (promoted)\n");
    let mut delta = 0isize;
    let mut first = 0;
    while first < edits.len() {
        let start = edits[first].at.saturating_sub(CONTEXT);
        let reach = |e: &Edit| (e.at + e.removed + CONTEXT).min(count);
        let (mut last, mut end) = (first, reach(&edits[first]));
        while last + 1 < edits.len() && edits[last + 1].at.saturating_sub(CONTEXT) <= end {
            last += 1;
            end = end.max(reach(&edits[last]));
        }
        let (mut body, mut old, mut new) = (String::new(), 0, 0);
        let mut line = start;
        for edit in &edits[first..=last] {
            for context in &lines[line..edit.at] {
                let _ = writeln!(body, " {context}");
            }
            for removed in &lines[edit.at..edit.at + edit.removed] {
                let _ = writeln!(body, "-{removed}");
            }
            for added in &edit.added {
                let _ = writeln!(body, "+{added}");
            }
            old += edit.at - line + edit.removed;
            new += edit.at - line + edit.added.len();
            line = edit.at + edit.removed;
        }
        for context in &lines[line..end.max(line)] {
            let _ = writeln!(body, " {context}");
        }
        old += end.max(line) - line;
        new += end.max(line) - line;
        let new_start = start.cast_signed() + delta;
        let one = |at: isize, len: usize| if len == 0 { at } else { at + 1 };
        let _ = writeln!(
            out,
            "@@ -{},{old} +{},{new} @@",
            one(start.cast_signed(), old),
            one(new_start, new)
        );
        out.push_str(&body);
        for edit in &edits[first..=last] {
            delta += edit.added.len().cast_signed() - edit.removed.cast_signed();
        }
        first = last + 1;
    }
    out
}
