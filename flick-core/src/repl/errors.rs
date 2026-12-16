//! Input-mapped REPL diagnostic placement, cross-phrase definition labels,
//! note collapsing, and human rendering.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use super::Session;
use super::render::{Layout, Name, Space};

use crate::diagnostics::{Diagnostic, Related, Severity, codes, render as diag_render};
use crate::resolve::declarations;
use crate::source::{FileId, SourceMap, Span};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::{parse, parse_repl_phrase};
use crate::types::{let_parts, show_signature};

/// Maximum cross-phrase definition labels attached to one diagnostic.
const MAX_DEF_LABELS_PER_DIAG: usize = 2;

/// Renders REPL diagnostics against `sources`, collapsing repeated identical
/// notes without truncating long diagnostics.
#[must_use]
pub fn render_diagnostics(sources: &SourceMap, diagnostics: &[Diagnostic], color: bool) -> String {
    let normalized = collapse_repeated_notes(diagnostics);
    diag_render::render_human(sources, &normalized, color)
}

type SpanKey = (FileId, u32, u32);

fn span_key(span: Span) -> SpanKey {
    (span.file, span.start, span.end)
}

/// Collapses repeated identical notes and duplicate related labels while
/// preserving diagnostic codes, primary spans, messages, and all edit fixes.
#[must_use]
pub fn collapse_repeated_notes(diagnostics: &[Diagnostic]) -> Vec<Diagnostic> {
    let mut out: Vec<Diagnostic> = Vec::with_capacity(diagnostics.len());
    let mut note_indices: BTreeMap<(String, Option<SpanKey>, String), (usize, usize)> =
        BTreeMap::new();
    let mut seen_help_notes: BTreeSet<String> = BTreeSet::new();

    for diag in diagnostics {
        if diag.severity == Severity::Note && diag.fixes.is_empty() && diag.related.is_empty() {
            let key = (
                diag.code.to_string(),
                diag.span.map(span_key),
                diag.message.clone(),
            );
            if let Some((idx, count)) = note_indices.get_mut(&key) {
                *count += 1;
                out[*idx].message = format!("{} (repeated {} times)", diag.message, *count);
                continue;
            }
            let idx = out.len();
            note_indices.insert(key, (idx, 1));
            out.push(diag.clone());
            continue;
        }

        let mut cleaned = diag.clone();

        // Deduplicate identical related labels within the same diagnostic.
        let mut seen_related: BTreeSet<(SpanKey, String)> = BTreeSet::new();
        cleaned
            .related
            .retain(|r| seen_related.insert((span_key(r.span), r.message.clone())));

        // Collapse repeated identical edit-less help notes across the batch,
        // while leaving every fix that carries source edits untouched.
        cleaned.fixes.retain(|fix| {
            if !fix.edits.is_empty() {
                return true;
            }
            seen_help_notes.insert(fix.message.clone())
        });

        out.push(cleaned);
    }

    out
}

/// Collects definition spans of all user-written declarations in `input`
/// (placed directly in `file`, `<repl:N>`).
pub(super) fn collect_def_spans(
    tree: &Node,
    input: &str,
    file: FileId,
    expression: bool,
) -> BTreeMap<Name, Span> {
    let mut spans = BTreeMap::new();
    if expression {
        let end = u32::try_from(input.len()).unwrap_or(0);
        spans.insert((Space::Value, "it".to_owned()), Span::new(file, 0, end));
        return spans;
    }
    for decl in declarations(tree, input, file) {
        let key = (Space::of(decl.namespace), decl.name);
        spans.entry(key).or_insert(decl.span);
    }
    for (name, span) in declared_modules(tree, input, file) {
        spans.entry((Space::Module, name)).or_insert(span);
    }
    spans
}

/// The modules a phrase declares at its top level, by their local names.
pub(super) fn declared_modules(tree: &Node, input: &str, file: FileId) -> Vec<(String, Span)> {
    (tree.nodes())
        .filter(|n| matches!(n.kind, K::InlineModuleDecl | K::ModuleApplyDecl))
        .filter_map(|n| match n.child_tokens().find(|t| t.kind == K::Con) {
            Some(t) => Some((t.text(input).to_owned(), Span::new(file, t.start, t.end))),
            None => (n.nodes().find(|p| p.kind == K::ModulePath)).map(|p| {
                let (start, end) = p.range();
                let name = p.text(input).split_whitespace().collect();
                (name, Span::new(file, start, end))
            }),
        })
        .collect()
}

impl Session {
    /// An error inside a function declaration can prevent signature inference.
    /// Keep the inner error (which can itself be T013) and let `signed` handle
    /// the other functions.
    pub(super) fn suppress_signature_cascades(
        &self,
        path: &Path,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let mut broken: Vec<_> = diagnostics
            .iter()
            .filter(|d| d.code == codes::T004 && d.fixes.is_empty())
            .filter_map(|d| d.span)
            .collect();
        if broken.is_empty() {
            return;
        }
        let Some(module) = self.file_of(path) else {
            return;
        };
        let text = &self.sources.get(module).text;
        broken.retain(|&decl| {
            decl.file == module
                && is_complete_let(text, decl)
                && diagnostics.iter().any(|d| {
                    d.severity == Severity::Error
                        && d.span.is_some_and(|s| {
                            s.file == module
                                && decl.start <= s.start
                                && s.end <= decl.end
                                && s != decl
                        })
                })
        });
        diagnostics.retain(|d| {
            !matches!(d.code, codes::T004 | codes::T013)
                || d.span.is_none_or(|span| !broken.contains(&span))
        });
    }

    /// Translates `span` from either the current phrase module or any earlier
    /// phrase module into its corresponding `<repl:N>` input file. Returns
    /// `None` if `span` falls in generated REPL wrapper code so `Repl/P<n>.fl`
    /// paths never leak into user diagnostics.
    pub(super) fn place_span_any(
        &self,
        span: Span,
        current_module: FileId,
        current_layout: &Layout,
        current_input: FileId,
    ) -> Option<Span> {
        if span.file == current_module {
            return current_layout.place(span, current_input);
        }
        if let Some((earlier_input, earlier_layout)) = self.module_layouts.get(&span.file) {
            return earlier_layout.place(span, *earlier_input);
        }
        let path = &self.sources.get(span.file).path;
        if is_generated_repl_path(path) {
            return None;
        }
        Some(span)
    }

    /// Attaches `<repl:K>` definition labels to error diagnostics in `file`
    /// that reference functions or values defined in earlier REPL phrases.
    pub(super) fn attach_definition_labels(
        &self,
        diagnostics: &mut [Diagnostic],
        input: &str,
        file: FileId,
        expression: bool,
    ) {
        if self.phrases.is_empty()
            || !diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error && d.code != codes::T024)
        {
            return;
        }

        let (tree, probe_layout) = if expression {
            let layout = Layout::expression("", input, None);
            let parsed = parse(&layout.text, file);
            (parsed.tree, Some(layout))
        } else {
            let parsed = parse_repl_phrase(input, file);
            (parsed.tree, None)
        };
        let text = probe_layout.as_ref().map_or(input, |l| l.text.as_str());

        for diag in diagnostics.iter_mut() {
            if diag.severity != Severity::Error || diag.code == codes::T024 {
                continue;
            }
            let Some(err_span) = diag.span else {
                continue;
            };
            if err_span.file != file {
                continue;
            }
            let names = referenced_names_for_error(
                &tree,
                text,
                probe_layout.as_ref(),
                file,
                (err_span.start, err_span.end),
            );
            let mut attached = 0usize;
            for name in names {
                if attached >= MAX_DEF_LABELS_PER_DIAG {
                    break;
                }
                let Some((def_span, label)) = self.earlier_definition_label(&name) else {
                    continue;
                };
                if def_span.file == file {
                    continue;
                }
                if diag.related.iter().any(|r| r.span == def_span) {
                    continue;
                }
                diag.related.push(Related {
                    span: def_span,
                    message: label,
                });
                attached += 1;
            }
        }
    }

    fn earlier_definition_label(&self, raw_name: &str) -> Option<(Span, String)> {
        let short = raw_name.rsplit('.').next().unwrap_or(raw_name);
        for space in [Space::Value, Space::Con] {
            let Some((phrase_idx, source_mod)) = self.scope.names.get(&(space, short.to_owned()))
            else {
                continue;
            };
            let phrase = self.phrases.get(*phrase_idx)?;
            if phrase.module != *source_mod {
                continue;
            }
            let def_span = *phrase.def_spans.get(&(space, short.to_owned()))?;
            let scheme = phrase
                .names
                .iter()
                .find(|e| e.entity.name == short && Space::of(e.entity.namespace) == space)
                .and_then(|e| e.scheme.as_ref());
            let label = match scheme {
                Some(ty) => format!("`{short}` defined here as `{}`", show_signature(ty)),
                None => format!("`{short}` defined here"),
            };
            return Some((def_span, label));
        }
        None
    }
}

fn is_generated_repl_path(path: &str) -> bool {
    path.starts_with("Repl/") || path.starts_with("/repl/Repl/")
}

/// Finds candidate names referenced by the call or expression around
/// `err_range` (in `file` coordinates), ordered from innermost enclosing call
/// head outward, then direct `NameExpr`s overlapping `err_range`.
fn referenced_names_for_error(
    root: &Node,
    text: &str,
    probe_layout: Option<&Layout>,
    file: FileId,
    err_range: (u32, u32),
) -> Vec<String> {
    let mut chain: Vec<&Node> = Vec::new();
    collect_enclosing_chain(root, probe_layout, file, err_range, &mut chain);

    let mut out = Vec::new();
    let mut push_unique = |name: String| {
        if !name.is_empty() && !out.contains(&name) {
            out.push(name);
        }
    };

    // Walk innermost to outermost through enclosing calls and pipes.
    for node in chain.iter().rev() {
        match node.kind {
            K::AppExpr => {
                if let Some(head) = node.nodes().next()
                    && head.kind == K::NameExpr
                {
                    push_unique(name_expr_text(head, text));
                }
            }
            K::BinExpr => {
                let op = node
                    .child_tokens()
                    .find(|t| matches!(t.kind, K::PipeGt | K::LtPipe));
                if let Some(op_tok) = op {
                    let mut operands = node.nodes();
                    let lhs = operands.next();
                    let rhs = operands.next();
                    let callee = if op_tok.kind == K::PipeGt { rhs } else { lhs };
                    if let Some(callee) = callee {
                        if callee.kind == K::NameExpr {
                            push_unique(name_expr_text(callee, text));
                        } else if callee.kind == K::AppExpr
                            && let Some(head) = callee.nodes().next()
                            && head.kind == K::NameExpr
                        {
                            push_unique(name_expr_text(head, text));
                        }
                    }
                }
            }
            K::NameExpr => {
                push_unique(name_expr_text(node, text));
            }
            _ => {}
        }
    }

    // Also inspect any `NameExpr` directly inside the error span (e.g. `f 1 2`).
    if let Some(deepest) = chain.last() {
        collect_inner_names(deepest, text, &mut push_unique);
    }

    out
}

fn map_node_range(node: &Node, probe_layout: Option<&Layout>, file: FileId) -> Option<(u32, u32)> {
    let (start, end) = node.range();
    match probe_layout {
        Some(layout) => layout
            .place(Span::new(file, start, end), file)
            .map(|s| (s.start, s.end)),
        None => Some((start, end)),
    }
}

fn collect_enclosing_chain<'a>(
    node: &'a Node,
    probe_layout: Option<&Layout>,
    file: FileId,
    target: (u32, u32),
    out: &mut Vec<&'a Node>,
) {
    let contains_target = map_node_range(node, probe_layout, file)
        .is_some_and(|(s, e)| s <= target.0 && target.1 <= e);
    if contains_target {
        out.push(node);
    }
    for child in node.nodes() {
        if contains_target || probe_layout.is_some() {
            collect_enclosing_chain(child, probe_layout, file, target, out);
        }
    }
}

fn collect_inner_names(node: &Node, text: &str, push: &mut impl FnMut(String)) {
    if node.kind == K::NameExpr {
        push(name_expr_text(node, text));
        return;
    }
    if node.kind == K::AppExpr
        && let Some(head) = node.nodes().next()
        && head.kind == K::NameExpr
    {
        push(name_expr_text(head, text));
    }
}

fn name_expr_text(node: &Node, text: &str) -> String {
    let (start, end) = node.range();
    text.get(start as usize..end as usize)
        .unwrap_or("")
        .trim()
        .to_owned()
}

/// T004 also marks foreign declarations and native override headers.
/// Only a complete `let` declaration can drop cascade signature errors
/// caused by an inner error in its parameters or body.
fn is_complete_let(text: &str, decl: Span) -> bool {
    let Some(source) = text.get(decl.range()) else {
        return false;
    };
    let parsed = parse_repl_phrase(source, decl.file);
    parsed
        .tree
        .nodes()
        .find(|n| n.kind == K::LetDecl)
        .is_some_and(|binding| let_parts(binding, source).body.is_some())
}
