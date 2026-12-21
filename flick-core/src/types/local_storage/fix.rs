//! Safe `FLICK-E001` fix wrapping a pure function's body in `mut { … }` (`#2197`).
//!
//! When a local-state `FLICK-E001` fires inside a top-level or local function
//! whose declared signature ends in a bare pure arrow `->` (never `->{}`,
//! `->{mut s}`, another row, or an unannotated function), we construct the
//! whole-body `mut { … }` wrap and shadow-check the rewritten module. The fix
//! is attached as safe only when the wrapped function checks with zero errors
//! and introduces no new errors elsewhere in the module.

use std::collections::{HashMap, HashSet};

use crate::diagnostics::{Code, Edit, Severity, apply_fixes, codes};
use crate::iface::Interface;
use crate::resolve::{Module, NO_GENERATED, module_syntax, resolve};
use crate::source::{FileId, Span};
use crate::syntax::cst::{Element, Node};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::parse;
use crate::types::bindings::{LetParts, let_parts, signature_name};
use crate::types::{BuiltinCheckMode, Checker, StaticContext, run_in_mode};

type VerifiedFix = Option<(String, Vec<Edit>)>;
type DiagKey = (Code, Option<(FileId, u32, u32)>);

struct Candidate<'n> {
    name: String,
    decl: &'n Node,
    sig: &'n Node,
    edits: Vec<Edit>,
}

impl<'a> Checker<'a> {
    /// Attaches safe whole-body `mut { … }` fixes to local-state `FLICK-E001`
    /// diagnostics where the wrapped function is verified to check cleanly.
    pub(in crate::types) fn attach_e001_mut_fixes(
        &mut self,
        module: &Module<'a>,
        imported: &dyn Fn(&str) -> Option<Interface>,
        context: StaticContext<'a>,
    ) {
        if self.mode != BuiltinCheckMode::Full {
            return;
        }
        let e001_indices: Vec<usize> = self
            .diagnostics
            .iter()
            .enumerate()
            .filter_map(|(idx, d)| {
                let span = d.span?;
                (d.code == codes::E001
                    && span.file == self.file
                    && span.start < self.generated
                    && !d.fixes.iter().any(|f| f.safe)
                    && (d.message.contains("requires local state") || d.message.contains("`mut ")))
                .then_some(idx)
            })
            .collect();
        if e001_indices.is_empty() {
            return;
        }

        let mut verified: HashMap<(u32, u32), VerifiedFix> = HashMap::new();
        for idx in e001_indices {
            let Some(span) = self.diagnostics[idx].span else {
                continue;
            };
            let Some(cand) = self.mut_wrap_candidate(module.tree, span) else {
                continue;
            };
            let key = cand.decl.range();
            let outcome = verified
                .entry(key)
                .or_insert_with(|| {
                    self.verify_mut_wrap(&cand, module, imported, context)
                        .then(|| {
                            (
                                format!("wrap the body of `{}` in a `mut` block", cand.name),
                                cand.edits,
                            )
                        })
                })
                .clone();
            if let Some((title, edits)) = outcome {
                let d = self.diagnostics[idx].clone();
                self.diagnostics[idx] = d.with_safe_fix(|| (title, edits));
            }
        }
    }

    fn mut_wrap_candidate(&self, root: &'a Node, span: Span) -> Option<Candidate<'a>> {
        let chain = enclosing_nodes(root, span.start, span.end);
        for (pos, &node) in chain.iter().enumerate().rev() {
            if node.kind != K::LetDecl {
                continue;
            }
            let parts = let_parts(node, self.text);
            if parts.params.is_empty() {
                continue;
            }
            if node.range().0 >= self.generated
                || parts.fallback.is_some()
                || has_error(node)
                || parts.body.is_none()
            {
                return None;
            }
            let sig = self
                .signature_for_let(node)
                .filter(|s| signature_name(s, self.text) == parts.name.as_deref());
            match sig {
                None => {
                    let is_top_level = !chain[..pos].iter().any(|n| n.kind == K::LetDecl);
                    if is_top_level {
                        return None;
                    }
                }
                Some(sig) => {
                    let arrow = self.binding_stage_arrow(sig, node)?;
                    // Explicit `->{}`, `->{none}`, `->{mut s}`, or any effect row is declined.
                    if arrow.nodes().any(|n| n.kind == K::EffectAnnot) {
                        return None;
                    }
                    let name = parts.name.clone()?;
                    let edits = self.wrap_body_edits(node, &parts)?;
                    return Some(Candidate {
                        name,
                        decl: node,
                        sig,
                        edits,
                    });
                }
            }
        }
        None
    }

    fn wrap_body_edits(&self, decl: &Node, parts: &LetParts<'_>) -> Option<Vec<Edit>> {
        let body = parts.body?;
        let mut stmts = body.nodes();
        let first_stmt = stmts.next()?;
        if stmts.next().is_none() && first_stmt.kind == K::MutExpr {
            return None;
        }
        let eq = decl.child_tokens().find(|t| t.kind == K::Eq)?;
        let body_start = first_non_trivia_start(body)?;
        let last_end = last_non_trivia_end(body)?;
        if eq.end > body_start || last_end <= body_start {
            return None;
        }
        let between = &self.text[eq.end as usize..body_start as usize];
        let let_indent = indent_at(self.text, decl.range().0);
        let body_slice = &self.text[body_start as usize..last_end as usize];
        if between.contains('\n') {
            let close_at = trailing_comment_line_end(self.text, last_end);
            Some(vec![
                Edit {
                    span: Span::new(self.file, eq.end, eq.end),
                    replacement: " mut {".to_owned(),
                },
                Edit {
                    span: Span::new(self.file, close_at, close_at),
                    replacement: format!("\n{let_indent}}}"),
                },
            ])
        } else if !body_slice.contains('\n') && !has_comment_in(body, body_start, last_end) {
            Some(vec![
                Edit {
                    span: Span::new(self.file, body_start, body_start),
                    replacement: "mut { ".to_owned(),
                },
                Edit {
                    span: Span::new(self.file, last_end, last_end),
                    replacement: " }".to_owned(),
                },
            ])
        } else {
            let close_at = trailing_comment_line_end(self.text, last_end);
            let raw = &self.text[eq.end as usize..close_at as usize];
            let formatted = reindent_block(raw, &format!("{let_indent}  "));
            Some(vec![Edit {
                span: Span::new(self.file, eq.end, close_at),
                replacement: format!(" mut {{\n{formatted}\n{let_indent}}}"),
            }])
        }
    }

    fn verify_mut_wrap(
        &self,
        cand: &Candidate<'_>,
        module: &Module<'_>,
        imported: &dyn Fn(&str) -> Option<Interface>,
        context: StaticContext<'_>,
    ) -> bool {
        let candidate_text = apply_fixes(module.text, vec![cand.edits.as_slice()]);
        let Ok(delta) = i64::try_from(candidate_text.len())
            .and_then(|new_len| i64::try_from(module.text.len()).map(|old_len| new_len - old_len))
        else {
            return false;
        };
        let orig_start = cand.sig.range().0.min(cand.decl.range().0);
        let orig_end = cand.decl.range().1;
        let Ok(new_end) = u32::try_from(i64::from(orig_end) + delta) else {
            return false;
        };
        let new_generated = if module.generated == NO_GENERATED || orig_end >= module.generated {
            module.generated
        } else {
            let Ok(shifted) = u32::try_from(i64::from(module.generated) + delta) else {
                return false;
            };
            shifted
        };

        let parsed = parse(&candidate_text, module.file);
        if parsed
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
        {
            return false;
        }
        let tree = parsed.tree;
        let mut syntax = module_syntax(&tree, &candidate_text, module.file);
        syntax.implicit.clone_from(&module.syntax.implicit);
        syntax.packages.clone_from(&module.syntax.packages);
        syntax.bodiless.clone_from(&module.syntax.bodiless);
        let cand_module = Module {
            name: module.name,
            file: module.file,
            text: &candidate_text,
            tree: &tree,
            syntax: &syntax,
            generated: new_generated,
        };
        let (mut cand_iface, resolve_diags) = resolve(&cand_module, imported);
        if resolve_diags.iter().any(|d| {
            d.severity == Severity::Error
                && overlaps_range(d.span, module.file, orig_start, new_end)
        }) {
            return false;
        }
        let probe_context = StaticContext {
            skip_ir_types: true,
            ..context
        };
        let (cand_diags, _, _) = run_in_mode(
            &cand_module,
            imported,
            self.env.builtins(),
            self.options,
            &mut cand_iface,
            probe_context,
            BuiltinCheckMode::FixProbe,
        );

        let orig_outside: HashSet<DiagKey> = self
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .filter(|d| !overlaps_range(d.span, module.file, orig_start, orig_end))
            .map(|d| (d.code, d.span.map(|s| (s.file, s.start, s.end))))
            .collect();

        cand_diags
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .all(|d| {
                if overlaps_range(d.span, module.file, orig_start, new_end) {
                    return false;
                }
                let mapped = d.span.map(|s| {
                    if s.file == module.file && s.start >= new_end {
                        let start = u32::try_from(i64::from(s.start) - delta).unwrap_or(s.start);
                        let end = u32::try_from(i64::from(s.end) - delta).unwrap_or(s.end);
                        (s.file, start, end)
                    } else {
                        (s.file, s.start, s.end)
                    }
                });
                orig_outside.contains(&(d.code, mapped))
            })
    }
}

fn overlaps_range(span: Option<Span>, file: FileId, start: u32, end: u32) -> bool {
    span.is_some_and(|s| s.file == file && s.start < end && s.end > start)
}

fn enclosing_nodes(root: &Node, start: u32, end: u32) -> Vec<&Node> {
    let mut out = Vec::new();
    let mut cur = root;
    loop {
        out.push(cur);
        let next = cur.nodes().find(|child| {
            let (cs, ce) = child.range();
            cs <= start && end <= ce
        });
        match next {
            Some(child) => cur = child,
            None => break,
        }
    }
    out
}

fn first_non_trivia_start(node: &Node) -> Option<u32> {
    for child in &node.children {
        match child {
            Element::Token(t) if !t.kind.is_trivia() => return Some(t.start),
            Element::Node(n) => {
                if let Some(start) = first_non_trivia_start(n) {
                    return Some(start);
                }
            }
            Element::Token(_) => {}
        }
    }
    None
}

fn last_non_trivia_end(node: &Node) -> Option<u32> {
    for child in node.children.iter().rev() {
        match child {
            Element::Token(t) if !t.kind.is_trivia() => return Some(t.end),
            Element::Node(n) => {
                if let Some(end) = last_non_trivia_end(n) {
                    return Some(end);
                }
            }
            Element::Token(_) => {}
        }
    }
    None
}

fn trailing_comment_line_end(text: &str, offset: u32) -> u32 {
    let rest = &text[offset as usize..];
    let line_end = rest.find('\n').unwrap_or(rest.len());
    let tail = rest[..line_end].trim_end_matches('\r');
    if tail.trim_start().starts_with("//") {
        offset + u32::try_from(tail.len()).unwrap_or(0)
    } else {
        offset
    }
}

fn indent_at(text: &str, offset: u32) -> &str {
    let line_start = text[..offset as usize].rfind('\n').map_or(0, |i| i + 1);
    let line = &text[line_start..];
    let spaces = line.len() - line.trim_start_matches(' ').len();
    &line[..spaces]
}

fn has_error(node: &Node) -> bool {
    node.kind == K::Error || node.nodes().any(has_error)
}

fn has_comment_in(node: &Node, start: u32, end: u32) -> bool {
    for child in &node.children {
        match child {
            Element::Token(t) if t.kind.is_comment() && t.start >= start && t.end <= end => {
                return true;
            }
            Element::Node(n)
                if n.range().1 >= start && n.range().0 <= end && has_comment_in(n, start, end) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn reindent_block(raw: &str, target_indent: &str) -> String {
    let lines: Vec<&str> = raw.lines().collect();
    let first = lines.iter().position(|l| !l.trim().is_empty());
    let last = lines.iter().rposition(|l| !l.trim().is_empty());
    let (Some(first), Some(last)) = (first, last) else {
        return String::new();
    };
    let slice = &lines[first..=last];
    let starts_inline = first == 0 && !raw.starts_with('\n') && !raw.starts_with("\r\n");
    let common = slice
        .iter()
        .enumerate()
        .filter(|&(i, l)| !(l.trim().is_empty() || starts_inline && i == 0))
        .map(|(_, l)| l.len() - l.trim_start_matches(' ').len())
        .min()
        .unwrap_or(0);
    let mut out = Vec::with_capacity(slice.len());
    for (i, line) in slice.iter().enumerate() {
        let trimmed_end = line.trim_end();
        if trimmed_end.is_empty() {
            out.push(String::new());
        } else if starts_inline && i == 0 {
            out.push(format!("{target_indent}{}", trimmed_end.trim_start()));
        } else {
            let strip = common.min(trimmed_end.len() - trimmed_end.trim_start_matches(' ').len());
            out.push(format!("{target_indent}{}", &trimmed_end[strip..]));
        }
    }
    out.join("\n")
}
