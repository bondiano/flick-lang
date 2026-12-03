//! An ordinary function whose whole body matches its parameters, written as clauses.

mod rows;
mod section;

use rows::argument_rows;
use std::collections::HashSet;

use super::super::{Ide, locals, tree};
use super::{Action, AnalyzeEdit, edit, indent_at};
use crate::diagnostics::{Diagnostic, Edit, Severity, codes};
use crate::project::Analyzed;
use crate::source::{FileId, SourceMap, Span};
use crate::syntax::cst::{Node, Token};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::patterns;
use crate::types::{Range, let_parts};

impl Ide<'_> {
    pub(super) fn function_clauses(
        &self,
        file: FileId,
        start: u32,
        end: u32,
        mut check: Option<&mut AnalyzeEdit<'_>>,
    ) -> Option<Action> {
        let module = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&module.tree, start);
        let owner = *path.iter().rev().find(|node| {
            matches!(
                node.kind,
                K::LetDecl | K::FunExpr | K::ClauseFunExpr | K::SectionExpr
            )
        })?;
        if end > owner.range().1 {
            return None;
        }
        let mut fun = Function::from(owner, text)?;
        let matched = unparen(fun.body, K::ParenExpr)?;
        if matched.kind != K::MatchExpr || has_syntax_error(matched) {
            return None;
        }
        let mut children = matched.nodes();
        let subject = unparen(children.next()?, K::ParenExpr)?;
        let arms: Vec<_> = children.collect();
        let first = *arms.first()?;
        if arms.iter().any(|arm| {
            arm.kind != K::MatchArm
                || !arm.has_token(K::Pipe)
                || !arm.has_token(K::Arrow)
                || !arm
                    .nodes()
                    .any(|n| n.kind == K::Block && n.nodes().next().is_some())
        }) {
            return None;
        }
        let with = matched.child_tokens().find(|tok| tok.kind == K::WithKw)?;

        if start > with.end {
            return None;
        }
        if check.is_none()
            && (module.inline
                || module.expansion.is_some()
                || !module.editing.is_empty()
                || needs_project_context(&module.tree))
        {
            return None;
        }
        if fun.node.kind == K::SectionExpr {
            let header = edit(file, fun.start, with.end, fun.header(text, with, first)?);
            let changes = self.section_rows(file, &fun, subject, &arms, header)?;
            return self.checked_clauses(file, matched, changes, &mut check);
        }
        let binders = subject_binders(module, subject, text)?;
        fun.keep_capture_stages(module)?;

        let mut rewrite = |fun: &Function<'_>| {
            let header = edit(file, fun.start, with.end, fun.header(text, with, first)?);
            let changes = argument_rows(fun, module, text, &binders, &arms, header)?;
            self.checked_clauses(file, matched, changes, &mut check)
        };
        rewrite(&fun).or_else(|| {
            // A signature may constrain the captures of the partial application,
            // or give a leading parameter a higher-rank type. Preserve that prefix.
            let prefix = fun.params.iter().position(|p| {
                binders
                    .iter()
                    .any(|b| p.range().0 <= b.0 && b.1 <= p.range().1)
            })?;
            if prefix == 0 {
                return None;
            }
            fun.keep_prefix(prefix);
            rewrite(&fun)
        })
    }

    fn checked_clauses(
        &self,
        file: FileId,
        matched: &Node,
        changes: Vec<Edit>,
        check: &mut Option<&mut AnalyzeEdit<'_>>,
    ) -> Option<Action> {
        let header = changes.first()?;
        let keyword = header.span.start + super::to_u32(header.replacement.find("fun")?);
        let mut candidate = self.text(file).to_owned();
        for change in changes.iter().rev() {
            candidate.replace_range(
                change.span.start as usize..change.span.end as usize,
                &change.replacement,
            );
        }
        let was_incomplete = self.analysis.diagnostics.iter().any(|d| {
            d.severity == Severity::Error
                && d.code == codes::T009
                && d.span
                    .is_some_and(|s| s.file == file && s.start == matched.range().0)
        });
        let source = self.sources.get(file);
        let mut missing_preserved = !was_incomplete;
        let mut previous: Vec<_> = self
            .analysis
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        let mut accepts = |sources: &SourceMap, d: &Diagnostic| {
            if d.severity != Severity::Error {
                return true;
            }
            let Some(span) = d.span else {
                return false;
            };
            let path = &sources.get(span.file).path;
            let old = if *path == source.path {
                if !missing_preserved
                    && d.code == codes::T009
                    && (span.start, span.end) == (keyword, keyword + 3)
                {
                    missing_preserved = true;
                    return true;
                }
                let Some(old) = original_site(span, &changes) else {
                    return false;
                };
                old
            } else {
                span
            };
            let prior = previous.iter().position(|prior| {
                prior.code == d.code
                    && prior.message == d.message
                    && prior.span.is_some_and(|s| {
                        self.sources.get(s.file).path == *path
                            && s.start == old.start
                            && s.end == old.end
                    })
            });
            if let Some(i) = prior {
                previous.swap_remove(i);
            }
            prior.is_some()
        };
        let valid = if let Some(analyze) = check.as_deref_mut() {
            let (sources, diagnostics) = analyze(&candidate)?;
            sources
                .files()
                .any(|f| f.path == source.path && f.text == candidate)
                && diagnostics.iter().all(|d| accepts(&sources, d))
        } else {
            self.check_edit(file, &candidate, &mut |d| accepts(self.sources, d))
        };
        if !valid || !missing_preserved {
            return None;
        }
        Some(Action {
            title: "Convert match to function clauses".into(),
            kind: "refactor.rewrite",
            edits: changes,
        })
    }
}

/// Translate a diagnostic on unchanged text back to its original location.
fn original_site(span: Span, edits: &[Edit]) -> Option<Span> {
    let (mut original, mut rewritten) = (0, 0);
    for edit in edits {
        let unchanged = edit.span.start - original;
        if span.end <= rewritten + unchanged {
            break;
        }
        rewritten += unchanged;
        let next = rewritten + super::to_u32(edit.replacement.len());
        if span.start < next {
            return None;
        }
        original = edit.span.end;
        rewritten = next;
    }
    Some(Span::new(
        span.file,
        original + (span.start - rewritten),
        original + (span.end - rewritten),
    ))
}

/// A declaration keeps its name, modifiers and separately written signature.
struct Function<'a> {
    node: &'a Node,
    start: u32,
    params: Vec<&'a Node>,
    body: &'a Node,
    retained: bool,
}

impl<'a> Function<'a> {
    fn from(node: &'a Node, text: &str) -> Option<Self> {
        let (start, params, block) = match node.kind {
            K::SectionExpr => {
                let body = only_child(node)?;
                return Some(Self {
                    node,
                    start: body.range().0,
                    params: Vec::new(),
                    retained: false,
                    body,
                });
            }
            K::FunExpr if node.has_token(K::Arrow) => (
                node.range().0,
                node.nodes()
                    .filter(|n| patterns::is_pattern(n.kind))
                    .collect(),
                node.nodes().find(|n| n.kind == K::Block)?,
            ),
            K::LetDecl if node.has_token(K::Eq) => {
                let parts = let_parts(node, text);
                parts.name?;
                if parts.fallback.is_some() || node.nodes().any(|n| n.kind == K::Contract) {
                    return None;
                }
                let block = parts.body?;
                if parts.params.is_empty() {
                    let nested = unparen(only_child(block)?, K::ParenExpr)?;
                    return matches!(nested.kind, K::FunExpr | K::SectionExpr)
                        .then(|| Self::from(nested, text))?;
                }
                if parts.header.is_some() {
                    return None;
                }
                (parts.pattern?.range().1, parts.params, block)
            }
            _ => return None,
        };
        let body = only_child(block)?;
        (!params.is_empty()).then_some(Self {
            node,
            start,
            params,
            retained: false,
            body,
        })
    }

    // Clause dispatch reads all arguments in the final stage. An unused
    // earlier argument must stay unused, and an earlier destructuring stage
    // may deliberately keep just one field alive in its partial application.
    fn keep_capture_stages(&mut self, module: &Analyzed) -> Option<()> {
        let earlier = self.params.len().saturating_sub(1);
        let from = self.body.range().0;
        let to = self.body.range().1;
        let used: HashSet<_> = module
            .typing
            .binders
            .iter()
            .filter(|(site, _)| from <= site.0 && site.1 <= to)
            .map(|(_, binding)| *binding)
            .collect();
        if let Some(i) = self.params[..earlier]
            .iter()
            .rposition(|param| param.kind != K::VarPat || !used.contains(&param.range()))
        {
            self.keep_prefix(i + 1);
        }
        // Repeated bindings across alternatives do not have a single source site.
        if self
            .params
            .iter()
            .any(|p| p.tokens().iter().any(|t| t.kind == K::Pipe))
        {
            return None;
        }
        Some(())
    }

    fn keep_prefix(&mut self, count: usize) {
        self.start = self.params[count - 1].range().1;
        self.params.drain(..count);
        self.retained = true;
    }

    fn header(&self, text: &str, with: Token, first: &Node) -> Option<String> {
        let mut out = if self.node.kind == K::LetDecl {
            " = ".to_owned()
        } else if self.retained {
            " -> ".to_owned()
        } else {
            String::new()
        };
        let mut body = self.body;
        while body.kind == K::ParenExpr {
            out.push('(');
            body = only_child(body)?;
        }
        out.push_str("fun");
        // Header comments stay in their written order before the first row.
        // Comments inside a moved parameter cannot be copied into every arm.
        let tokens = self.node.tokens();
        let mut comments = tokens
            .iter()
            .filter(|t| t.kind.is_comment() && self.start <= t.start && t.end <= with.end)
            .peekable();
        if comments.peek().is_some() {
            let indent = indent_at(text, first.range().0);
            for comment in comments {
                if self
                    .params
                    .iter()
                    .any(|p| p.range().0 < comment.start && comment.end < p.range().1)
                {
                    return None;
                }
                out.push('\n');
                out.push_str(indent);
                out.push_str(comment.text(text));
            }
            if !text[with.end as usize..first.range().0 as usize].starts_with('\n') {
                out.push('\n');
                out.push_str(indent);
            }
        }
        Some(out)
    }
}

/// A standalone module check cannot expand embedded blocks or reconstruct
/// the lexical interfaces of nested or applied modules.
fn needs_project_context(node: &Node) -> bool {
    matches!(
        node.kind,
        K::PluginExpr | K::PluginDecl | K::InlineModuleDecl | K::ModuleApplyDecl
    ) || node.nodes().any(needs_project_context)
}

fn has_syntax_error(node: &Node) -> bool {
    node.kind == K::Error || node.nodes().any(has_syntax_error)
}

fn only_child(node: &Node) -> Option<&Node> {
    let mut children = node.nodes();
    let child = children.next()?;
    children.next().is_none().then_some(child)
}

fn unparen(mut node: &Node, parens: K) -> Option<&Node> {
    while node.kind == parens {
        node = only_child(node)?;
    }
    Some(node)
}

/// A label in a field access or record literal can have the same spelling
/// as a local. Only a name expression can read that local.
fn read_binding(root: &Node, token: Token, text: &str) -> Option<Range> {
    let path = tree::path_to(root, token.start);
    let name = path.last()?;
    (name.kind == K::NameExpr && name.range() == (token.start, token.end))
        .then(|| locals::binder(root, token.start, token.text(text), text))?
}

/// Each subject must be a distinct, already evaluated argument binding.
fn subject_binders(module: &Analyzed, subject: &Node, text: &str) -> Option<Vec<Range>> {
    let bind = |subject| {
        let name = unparen(subject, K::ParenExpr)?;
        (name.kind == K::NameExpr).then_some(())?;
        module
            .typing
            .binders
            .get(&name.range())
            .copied()
            .or_else(|| {
                let (start, end) = name.range();
                locals::binder(
                    &module.tree,
                    start,
                    &text[start as usize..end as usize],
                    text,
                )
            })
    };
    if subject.kind != K::TupleExpr {
        return Some(vec![bind(subject)?]);
    }
    let binders: Vec<_> = subject.nodes().map(bind).collect::<Option<_>>()?;
    let unique: HashSet<_> = binders.iter().collect();
    (binders.len() > 1 && unique.len() == binders.len()).then_some(binders)
}
