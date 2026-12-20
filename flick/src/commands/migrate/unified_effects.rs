//! `flick migrate unified-effects`: idempotent migration to unified pure/empty-row
//! arrows (`a ->{} b == a -> b`) and sealed `Alloc ⊆ State ⊆ IO` effects (`#2279`).
//!
//! Pass 1 iteratively runs type checking over an in-memory overlay and applies
//! safe `FLICK-E001`/`FLICK-E002` fixes (adding `Alloc`/`State`/`IO`/`Async`/`Host.*`)
//! plus `FLICK-F001` non-empty effect row fixes on `foreign` declarations until
//! convergence. Pass 2 strips any remaining redundant empty effect annotations
//! (`->{}`, `->{none}`, `->{none; none}`) from arrow types.

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Diagnostic, Edit, Severity, codes};
use flick_core::project::{self, Host, Project};
use flick_core::source::{FileId, SourceMap};
use flick_core::syntax;
use flick_core::syntax::cst::{Element, Node};
use flick_core::syntax::kind::SyntaxKind as K;

use super::unified_effects_report::{human_report, json_report, write_plans};
use super::unified_effects_stdlib::rewrite_deprecated_stdlib_effects;
use crate::args::UnifiedEffectsArguments;
use crate::command::Outcome;
use crate::lsp::snapshot;
use crate::sources::{self, FsHost};

const MAX_ITERATIONS: usize = 12;

pub(super) struct FilePlan {
    pub(super) path: PathBuf,
    pub(super) shown: String,
    pub(super) original: String,
    pub(super) migrated: String,
    pub(super) edits_applied: usize,
    pub(super) empty_arrows_stripped: usize,
}

pub(crate) fn run(options: &UnifiedEffectsArguments, project: Option<&str>) -> Outcome {
    let mut outcome = Outcome::default();
    let host = FsHost::new();
    let (project, roots) =
        match super::super::check::select(&host, &mut outcome.sources, project, &options.paths) {
            Ok(selected) => selected,
            Err(d) => {
                outcome.diagnostics.push(d);
                return outcome;
            }
        };
    let mut paths: Vec<String> = roots
        .iter()
        .map(|r| r.to_string_lossy().into_owned())
        .collect();
    if options.paths.is_empty()
        && let Some(p) = &project
    {
        let skip = sources::skip_dirs(Some(p));
        sources::companions_skipping(&p.source_root().to_string_lossy(), &skip, &mut paths);
    }
    let mut files: Vec<(PathBuf, String)> = Vec::new();
    for path in paths {
        match fs::read_to_string(&path) {
            Ok(text) => files.push((PathBuf::from(path), text)),
            Err(err) => outcome.diagnostics.push(Diagnostic::new(
                codes::P001,
                Severity::Error,
                format!("cannot read `{path}`: {err}"),
            )),
        }
    }
    let (plans, remaining) = plan(&files, project.as_ref(), |p| host.display(p));
    let written = if options.write {
        write_plans(&plans, &mut outcome)
    } else {
        Vec::new()
    };
    let report = if options.json {
        json_report(&host, &plans, &written, &remaining)
    } else {
        human_report(&plans, &written, &remaining, options.write)
    };
    let _ = io::stdout().lock().write_all(report.as_bytes());
    outcome
}

#[allow(clippy::too_many_lines)]
fn plan(
    files: &[(PathBuf, String)],
    project: Option<&Project>,
    shown: impl Fn(&Path) -> String,
) -> (Vec<FilePlan>, Vec<String>) {
    let mut docs: HashMap<PathBuf, String> =
        files.iter().map(|(p, t)| (p.clone(), t.clone())).collect();
    let mut edit_counts: HashMap<PathBuf, usize> = HashMap::new();
    let roots: Vec<PathBuf> = files.iter().map(|(p, _)| p.clone()).collect();
    let path_by_display: HashMap<String, PathBuf> = files
        .iter()
        .map(|(p, _)| (p.display().to_string(), p.clone()))
        .collect();

    // Pass 1: iterative fixed-point application of safe effect fixes and F001 IO rows.
    for _ in 0..MAX_ITERATIONS {
        let overlay = snapshot::overlay(&docs);
        let mut sources = SourceMap::default();
        let diagnostics = project::check(&overlay, &mut sources, project, &roots);
        let mut per_file: BTreeMap<PathBuf, Vec<(u32, u32, String)>> = BTreeMap::new();

        for diag in &diagnostics {
            if diag.severity != Severity::Error {
                continue;
            }
            if matches!(diag.code, codes::E001 | codes::E002) {
                for fix in &diag.fixes {
                    if !fix.safe || fix.edits.is_empty() {
                        continue;
                    }
                    collect_edits(&fix.edits, &sources, &path_by_display, &mut per_file);
                    break;
                }
            } else if diag.code == codes::F001
                && diag.message.contains("needs an effect row")
                && let Some(span) = diag.span
                && let Some(path) = path_by_display.get(&sources.get(span.file).path)
                && let Some(text) = docs.get(path)
                && let Some(edit) = foreign_io_edit(text, span.start)
            {
                per_file.entry(path.clone()).or_default().push(edit);
            }
        }

        let mut changed = false;
        for (path, edits) in per_file {
            if let Some(current) = docs.get(&path)
                && let Some((updated, applied)) = apply_non_overlapping(current, edits)
                && updated != *current
            {
                docs.insert(path.clone(), updated);
                *edit_counts.entry(path).or_insert(0) += applied;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Pass 2: strip redundant empty arrow effect annotations (`->{}`, `->{none}`),
    // simplify redundant sealed effects inside rows (`{IO, Alloc}` -> `{IO}`),
    // and Pass 3: rewrite deprecated stdlib `*_effect` aliases to unified names (`#2283`).
    let mut stripped_counts: HashMap<PathBuf, usize> = HashMap::new();
    for (path, _) in files {
        if let Some(current) = docs.get(path).cloned() {
            let simplified = simplify_redundant_sealed_rows(&current);
            let (stripped, count) = strip_empty_effect_annots(&simplified);
            let (rewritten, alias_edits) = rewrite_deprecated_stdlib_effects(&stripped);
            if rewritten != current {
                docs.insert(path.clone(), rewritten);
            }
            if count > 0 {
                stripped_counts.insert(path.clone(), count);
            }
            if alias_edits > 0 {
                *edit_counts.entry(path.clone()).or_insert(0) += alias_edits;
            }
        }
    }

    // Final check for remaining unified-effects diagnostics needing manual attention.
    let overlay = snapshot::overlay(&docs);
    let mut final_sources = SourceMap::default();
    let final_diags = project::check(&overlay, &mut final_sources, project, &roots);
    let remaining: Vec<String> = final_diags
        .iter()
        .filter(|d| {
            d.severity == Severity::Error
                && matches!(d.code, codes::E001 | codes::E002 | codes::F001)
        })
        .map(|d| {
            let loc = d
                .span
                .map_or_default(|s| format!("{}:{}: ", final_sources.get(s.file).path, s.start));
            format!("{loc}{} {}", d.code, d.message)
        })
        .collect();

    let plans = files
        .iter()
        .filter_map(|(path, original)| {
            let migrated = docs.get(path)?.clone();
            if migrated == *original {
                return None;
            }
            Some(FilePlan {
                path: path.clone(),
                shown: shown(path),
                original: original.clone(),
                migrated,
                edits_applied: edit_counts.get(path).copied().unwrap_or(0),
                empty_arrows_stripped: stripped_counts.get(path).copied().unwrap_or(0),
            })
        })
        .collect();

    (plans, remaining)
}

fn collect_edits(
    edits: &[Edit],
    sources: &SourceMap,
    path_by_display: &HashMap<String, PathBuf>,
    per_file: &mut BTreeMap<PathBuf, Vec<(u32, u32, String)>>,
) {
    for edit in edits {
        let file_path = &sources.get(edit.span.file).path;
        if let Some(path) = path_by_display.get(file_path) {
            per_file.entry(path.clone()).or_default().push((
                edit.span.start,
                edit.span.end,
                edit.replacement.clone(),
            ));
        }
    }
}

fn apply_non_overlapping(
    text: &str,
    mut edits: Vec<(u32, u32, String)>,
) -> Option<(String, usize)> {
    edits.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    edits.dedup();
    let mut accepted: Vec<(u32, u32, String)> = Vec::new();
    let mut last_end = 0u32;
    for edit in edits {
        if edit.0 < last_end && !(edit.0 == last_end && edit.0 == edit.1) {
            continue;
        }
        if let Some(prev) = accepted.last()
            && prev.0 == edit.0
            && prev.1 == edit.1
        {
            continue;
        }
        if edit.0 == edit.1 && inserts_existing_service(text, edit.0 as usize, &edit.2) {
            continue;
        }
        last_end = edit.1;
        accepted.push(edit);
    }
    if accepted.is_empty() {
        return None;
    }
    let mut out = text.to_owned();
    for (start, end, rep) in accepted.iter().rev() {
        let (s, e) = (*start as usize, *end as usize);
        if s <= e && e <= out.len() {
            out.replace_range(s..e, rep);
        }
    }
    Some((out, accepted.len()))
}

fn inserts_existing_service(text: &str, pos: usize, replacement: &str) -> bool {
    let added: Vec<&str> = replacement
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    if added.is_empty() || pos > text.len() {
        return false;
    }
    let Some(open) = text[..pos].rfind('{') else {
        return false;
    };
    if text[open + 1..pos].contains('}') {
        return false;
    }
    let Some(rel_close) = text[pos..].find('}') else {
        return false;
    };
    let inside = &text[open + 1..pos + rel_close];
    let services = inside.split([';', '|']).next().unwrap_or("");
    let existing: Vec<&str> = services
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    added.iter().all(|svc| existing.contains(svc))
}

/// Finds the signature preceding a `foreign` declaration at `foreign_start`
/// and produces an edit adding `IO` to its final arrow.
fn foreign_io_edit(text: &str, foreign_start: u32) -> Option<(u32, u32, String)> {
    let parsed = syntax::parse(text, FileId::default());
    let sig = find_preceding_sig(&parsed.tree, foreign_start)?;
    let arrow = final_arrow_node(sig)?;
    if let Some(annot) = arrow.nodes().find(|n| n.kind == K::EffectAnnot) {
        let (start, end) = annot.range();
        return Some((start, end, "{IO}".to_owned()));
    }
    let arrow_tok = arrow.child_tokens().find(|t| t.kind == K::Arrow)?;
    Some((arrow_tok.start, arrow_tok.end, "->{IO}".to_owned()))
}

fn find_preceding_sig(root: &Node, foreign_start: u32) -> Option<&Node> {
    fn walk<'a>(node: &'a Node, target: u32, best: &mut Option<&'a Node>) {
        let children: Vec<&Node> = node.nodes().collect();
        for (i, child) in children.iter().enumerate() {
            if child.kind == K::ForeignDecl && child.range().0 == target {
                if let Some(prev) = i.checked_sub(1).and_then(|idx| children.get(idx))
                    && prev.kind == K::Signature
                {
                    *best = Some(prev);
                }
                return;
            }
            if child.range().0 <= target && target <= child.range().1 {
                walk(child, target, best);
            }
        }
    }
    let mut best: Option<&Node> = None;
    walk(root, foreign_start, &mut best);
    best
}

fn final_arrow_node(sig: &Node) -> Option<&Node> {
    let mut cur = sig.nodes().find(|n| !matches!(n.kind, K::Attribute))?;
    loop {
        match cur.kind {
            K::ForallType | K::ConstrainedType | K::ParenType | K::CaptureType => {
                cur = cur.nodes().last()?;
            }
            K::ArrowType | K::FunType => {
                let next = cur.nodes().filter(|n| n.kind != K::EffectAnnot).last()?;
                if matches!(
                    next.kind,
                    K::ArrowType | K::FunType | K::ParenType | K::ForallType | K::ConstrainedType
                ) && let Some(deeper) = final_arrow_node_from(next)
                {
                    return Some(deeper);
                }
                return Some(cur);
            }
            _ => return None,
        }
    }
}

fn final_arrow_node_from(node: &Node) -> Option<&Node> {
    let mut cur = node;
    loop {
        match cur.kind {
            K::ForallType | K::ConstrainedType | K::ParenType | K::CaptureType => {
                cur = cur.nodes().last()?;
            }
            K::ArrowType | K::FunType => {
                let next = cur.nodes().filter(|n| n.kind != K::EffectAnnot).last()?;
                if let Some(deeper) = final_arrow_node_from(next) {
                    return Some(deeper);
                }
                return Some(cur);
            }
            _ => return None,
        }
    }
}

fn simplify_redundant_sealed_rows(text: &str) -> String {
    let parsed = syntax::parse(text, FileId::default());
    let mut edits: Vec<(u32, u32, String)> = Vec::new();
    collect_sealed_row_edits(&parsed.tree, text, &mut edits);
    match apply_non_overlapping(text, edits) {
        Some((updated, _)) => updated,
        None => text.to_owned(),
    }
}

fn collect_sealed_row_edits(node: &Node, text: &str, edits: &mut Vec<(u32, u32, String)>) {
    if node.kind == K::Row && !node.tokens().iter().any(|t| t.kind.is_comment()) {
        let items: Vec<(u8, String)> = node
            .nodes()
            .map(|child| {
                let s = child.text(text).trim().to_owned();
                let lvl = match s.as_str() {
                    "Alloc" | "Prelude.Alloc" => 1,
                    "State" | "Prelude.State" => 2,
                    "IO" | "Prelude.IO" => 3,
                    _ => 0,
                };
                (lvl, s)
            })
            .collect();
        let max_lvl = items.iter().map(|(l, _)| *l).max().unwrap_or(0);
        let has_redundant = max_lvl > 1 && items.iter().any(|(l, _)| *l > 0 && *l < max_lvl);
        if has_redundant
            && !node
                .nodes()
                .any(|n| matches!(n.kind, K::RowOmit | K::RowSpread))
        {
            let mut kept: Vec<String> = Vec::new();
            let mut tail: Option<String> = None;
            for child in node.nodes() {
                if child.kind == K::RowTail {
                    tail = Some(child.text(text).trim().to_owned());
                    continue;
                }
                let s = child.text(text).trim().to_owned();
                let lvl = match s.as_str() {
                    "Alloc" | "Prelude.Alloc" => 1,
                    "State" | "Prelude.State" => 2,
                    "IO" | "Prelude.IO" => 3,
                    _ => 0,
                };
                if (lvl == 0 || lvl == max_lvl) && !kept.contains(&s) {
                    kept.push(s);
                }
            }
            let mut rendered = kept.join(", ");
            if let Some(t) = tail {
                if !rendered.is_empty() {
                    rendered.push(' ');
                }
                rendered.push_str(&t);
            }
            let (start, end) = node.range();
            edits.push((start, end, rendered));
            return;
        }
    }
    for child in node.nodes() {
        collect_sealed_row_edits(child, text, edits);
    }
}

fn strip_empty_effect_annots(text: &str) -> (String, usize) {
    let parsed = syntax::parse(text, FileId::default());
    let mut ranges = Vec::new();
    collect_empty_annots(&parsed.tree, text, &mut ranges);
    if ranges.is_empty() {
        return (text.to_owned(), 0);
    }
    ranges.sort_by_key(|(s, _)| *s);
    let mut out = text.to_owned();
    for &(start, end) in ranges.iter().rev() {
        out.replace_range(start as usize..end as usize, "");
    }
    (out, ranges.len())
}

fn collect_empty_annots(node: &Node, text: &str, out: &mut Vec<(u32, u32)>) {
    if matches!(node.kind, K::ArrowType | K::FunType) {
        for child in node.nodes() {
            if child.kind == K::EffectAnnot && is_empty_effect_annot(child, text) {
                out.push(child.range());
            }
        }
    }
    for child in node.nodes() {
        collect_empty_annots(child, text, out);
    }
}

fn is_empty_effect_annot(node: &Node, text: &str) -> bool {
    if node.tokens().iter().any(|t| t.kind.is_comment()) {
        return false;
    }
    let has_rows = node.nodes().any(|n| n.kind == K::Row);
    if !has_rows {
        return node.children.iter().all(|c| match c {
            Element::Token(t) => {
                matches!(
                    t.kind,
                    K::LBrace | K::RBrace | K::Semi | K::Whitespace | K::Newline
                )
            }
            Element::Node(_) => false,
        });
    }
    node.nodes()
        .all(|n| n.kind == K::Row && is_empty_row(n, text))
}

fn is_empty_row(row: &Node, text: &str) -> bool {
    let meaningful: Vec<_> = row
        .children
        .iter()
        .filter(|c| !matches!(c, Element::Token(t) if matches!(t.kind, K::Whitespace | K::Newline)))
        .collect();
    if meaningful.is_empty() {
        return true;
    }
    matches!(
        meaningful.as_slice(),
        [Element::Token(t)] if t.kind == K::Ident && t.text(text) == "none"
    ) || matches!(
        meaningful.as_slice(),
        [Element::Node(n)] if n.text(text).trim() == "none"
    )
}
