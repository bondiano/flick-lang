//! CST scanning for expression-position `_` typed holes and their lexically
//! enclosing local variable names.

use std::collections::{BTreeSet, HashSet};

use super::holes_unify::{clean_hole_type, collect_type_vars};
use super::let_bang::is_internal_binding;
use super::render::Layout;

use crate::diagnostics::codes;
use crate::sort::sort_unstable_dyn;
use crate::source::{FileId, Span};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::patterns::{self, is_pattern};
use crate::syntax::{parse, parse_repl_phrase};
use crate::types::{Binder, Type, section_holes};

/// One expression-position `_` hole found in a REPL phrase.
#[derive(Debug, Clone)]
pub(super) struct HoleSite {
    pub(super) span: Span,
    /// Lexically in-scope local variable names at this hole, innermost first.
    pub(super) locals: Vec<String>,
}

/// Finds all expression-position `_` holes in `input` (ignoring wildcard
/// patterns `_` and type holes `_` in annotations/signatures).
pub(super) fn find_expression_holes(input: &str, file: FileId, expression: bool) -> Vec<HoleSite> {
    let (tree, diags, probe_layout) = if expression {
        let layout = Layout::expression("", input, None);
        let parsed = parse(&layout.text, file);
        (parsed.tree, parsed.diagnostics, Some(layout))
    } else {
        let parsed = parse_repl_phrase(input, file);
        (parsed.tree, parsed.diagnostics, None)
    };
    let text = probe_layout.as_ref().map_or(input, |l| l.text.as_str());

    let mut raw_ranges: Vec<(u32, u32)> = Vec::new();
    collect_hole_expr_ranges(&tree, &mut raw_ranges);
    // a `_` a section owns is its parameter, not a hole to fill
    let mut owned = HashSet::new();
    collect_section_holes(&tree, text, &mut owned);
    raw_ranges.retain(|range| !owned.contains(range));
    for diag in &diags {
        if matches!(diag.code, codes::S017 | codes::S018)
            && let Some(span) = diag.span
        {
            raw_ranges.push((span.start, span.end));
        }
    }

    raw_ranges.sort_unstable();
    raw_ranges.dedup();

    let mut sites = Vec::new();
    let mut seen_input: BTreeSet<(u32, u32)> = BTreeSet::new();
    for (start, end) in raw_ranges {
        let mapped = match probe_layout.as_ref() {
            Some(layout) => layout.place(Span::new(file, start, end), file),
            None => Some(Span::new(file, start, end)),
        };
        let Some(input_span) = mapped else {
            continue;
        };
        if !seen_input.insert((input_span.start, input_span.end)) {
            continue;
        }
        let locals = collect_locals_at(&tree, text, start);
        sites.push(HoleSite {
            span: input_span,
            locals,
        });
    }
    sort_unstable_dyn(&mut sites, &mut |a, b| {
        (a.span.start, a.span.end).cmp(&(b.span.start, b.span.end))
    });
    sites
}

/// Returns `true` when `input` consists exclusively of non-`let!` `let`
/// declarations that can be wrapped inside a probe block.
pub(super) fn is_let_only_decl_phrase(input: &str, file: FileId) -> bool {
    let parsed = parse_repl_phrase(input, file);
    let mut count = 0usize;
    for node in parsed.tree.nodes() {
        if node.kind != K::LetDecl || node.has_token(K::Bang) {
            return false;
        }
        count += 1;
    }
    count > 0
}

fn collect_hole_expr_ranges(node: &Node, out: &mut Vec<(u32, u32)>) {
    if node.kind == K::PluginDecl {
        return;
    }
    if node.kind == K::HoleExpr {
        out.push(node.range());
        return;
    }
    for child in node.nodes() {
        collect_hole_expr_ranges(child, out);
    }
}

fn collect_section_holes(node: &Node, text: &str, out: &mut HashSet<(u32, u32)>) {
    if node.kind == K::SectionExpr {
        out.extend(
            section_holes(node, text)
                .into_iter()
                .map(|(range, _)| range),
        );
    } else if node.kind == K::ParenExpr {
        // Parenthesized partial application like `(show _)` or `(f a _)` is an
        // explicit one-argument lambda section, not a REPL typed hole.
        let mut inner = node.nodes();
        if let (Some(app), None) = (inner.next(), inner.next())
            && app.kind == K::AppExpr
        {
            let mut found = None;
            let mut count = 0usize;
            for arg in app.nodes().skip(1) {
                if arg.kind == K::HoleExpr {
                    found = Some(arg.range());
                    count += 1;
                }
            }
            if count == 1
                && let Some(range) = found
            {
                out.insert(range);
            }
        }
    }
    for child in node.nodes() {
        collect_section_holes(child, text, out);
    }
}

fn collect_locals_at(root: &Node, text: &str, offset: u32) -> Vec<String> {
    let mut path = Vec::new();
    build_path(root, offset, &mut path);
    let mut binders = Vec::new();
    for pair in path.windows(2) {
        let (scope, child) = (pair[0], pair[1]);
        let child_start = child.range().0;
        let before = |n: &&Node| n.range().1 <= child_start;
        match scope.kind {
            K::Block => {
                for stmt in scope.nodes().filter(before) {
                    if matches!(stmt.kind, K::LetDecl | K::BindStmt) {
                        collect_let_binders(stmt, text, &mut binders);
                    } else if stmt.kind == K::BindGroup {
                        for bind in stmt.nodes() {
                            collect_let_binders(bind, text, &mut binders);
                        }
                    }
                }
            }
            K::LetDecl => {
                let let_patterns: Vec<&Node> = scope
                    .nodes()
                    .flat_map(|n| {
                        if n.kind == K::Params {
                            n.nodes().collect()
                        } else {
                            vec![n]
                        }
                    })
                    .filter(|n| is_pattern(n.kind))
                    .collect();
                let in_head = let_patterns
                    .first()
                    .is_some_and(|p| p.range() == child.range());
                if !in_head {
                    if scope.has_token(K::RecKw) {
                        collect_let_binders(scope, text, &mut binders);
                    }
                    for pat in let_patterns.iter().skip(1).filter(|p| before(p)) {
                        collect_pattern_binders(pat, text, &mut binders);
                    }
                }
            }
            K::FunExpr | K::MatchArm => {
                for pat in scope.nodes().filter(|n| is_pattern(n.kind)).filter(before) {
                    collect_pattern_binders(pat, text, &mut binders);
                }
            }
            // the rest of a block after `use` sees its patterns
            K::UseStmt if child.kind == K::Block => {
                for pat in scope.nodes().filter(|n| is_pattern(n.kind)) {
                    collect_pattern_binders(pat, text, &mut binders);
                }
            }
            K::ForExpr
                if scope
                    .nodes()
                    .next()
                    .is_some_and(|c| c.range() != child.range()) =>
            {
                for clause in scope.nodes().take(1).flat_map(Node::nodes) {
                    if matches!(clause.kind, K::LetDecl | K::BindStmt) {
                        collect_let_binders(clause, text, &mut binders);
                    } else if clause.kind == K::BindGroup {
                        for bind in clause.nodes() {
                            collect_let_binders(bind, text, &mut binders);
                        }
                    }
                }
            }
            K::ScopeExpr => {
                if let Some(tok) = scope.child_tokens().find(|t| t.kind == K::Ident)
                    && tok.end <= child_start
                {
                    binders.push(tok.text(text).to_owned());
                }
            }
            _ => {}
        }
    }
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for name in binders.into_iter().rev() {
        if name != "_" && !is_internal_binding(&name) && name != "it" && seen.insert(name.clone()) {
            out.push(name);
        }
    }
    out
}

fn build_path<'a>(node: &'a Node, offset: u32, out: &mut Vec<&'a Node>) {
    let (start, end) = node.range();
    if offset < start || offset > end {
        return;
    }
    out.push(node);
    for child in node.nodes() {
        let (cs, ce) = child.range();
        if cs <= offset && offset <= ce {
            build_path(child, offset, out);
            return;
        }
    }
}

fn collect_let_binders(decl: &Node, text: &str, out: &mut Vec<String>) {
    if let Some(first) = decl.nodes().find(|n| is_pattern(n.kind)) {
        collect_pattern_binders(first, text, out);
    }
}

fn collect_pattern_binders(pat: &Node, text: &str, out: &mut Vec<String>) {
    let mut toks = Vec::new();
    patterns::binders(pat, &mut toks);
    for tok in toks {
        out.push(tok.text(text).to_owned());
    }
}

/// Peels the first `count` function parameters off a probe binding's scheme,
/// preserving any class constraints relevant to each parameter's type vars.
pub(super) fn peel_probe_params(scheme: &Type, count: usize) -> Option<Vec<Type>> {
    let (vars, constraints, mut cur) = match scheme {
        Type::Forall {
            vars,
            constraints,
            body,
        } => (vars.as_slice(), constraints.as_slice(), body.as_ref()),
        other => (&[][..], &[][..], other),
    };
    let mut params = Vec::with_capacity(count);
    for _ in 0..count {
        let stripped = match cur {
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => ty.as_ref(),
            other => other,
        };
        let Type::Fun { param, result, .. } = stripped else {
            return None;
        };
        let clean = clean_hole_type(param);
        let wrapped = reattach_relevant_constraints(&clean, vars, constraints);
        params.push(wrapped);
        cur = result.as_ref();
    }
    Some(params)
}

fn reattach_relevant_constraints(ty: &Type, vars: &[Binder], constraints: &[Type]) -> Type {
    let mut used = BTreeSet::new();
    collect_type_vars(ty, &mut used);
    let relevant_constraints: Vec<Type> = constraints
        .iter()
        .filter(|c| {
            let mut cvars = BTreeSet::new();
            collect_type_vars(c, &mut cvars);
            !cvars.is_empty() && cvars.is_subset(&used)
        })
        .cloned()
        .collect();
    if relevant_constraints.is_empty() {
        return ty.clone();
    }
    let relevant_vars: Vec<Binder> = vars
        .iter()
        .filter(|b| used.contains(&b.name))
        .cloned()
        .collect();
    Type::Forall {
        vars: relevant_vars,
        constraints: relevant_constraints,
        body: Box::new(ty.clone()),
    }
}

pub(super) fn apply_replacements(input: &str, replacements: &[(u32, u32, String)]) -> String {
    let (out, _) = apply_replacements_tracked(input, replacements);
    out
}

pub(super) fn apply_replacements_tracked(
    input: &str,
    replacements: &[(u32, u32, String)],
) -> (String, Vec<(u32, u32)>) {
    let mut out = String::with_capacity(input.len() + replacements.len() * 12);
    let mut ranges = Vec::with_capacity(replacements.len());
    let mut cursor = 0usize;
    for (start, end, text) in replacements {
        let s = *start as usize;
        let e = *end as usize;
        if s >= cursor && e <= input.len() {
            out.push_str(&input[cursor..s]);
            let new_start = u32::try_from(out.len()).unwrap_or(0);
            out.push_str(text);
            let new_end = u32::try_from(out.len()).unwrap_or(0);
            ranges.push((new_start, new_end));
            cursor = e;
        } else {
            ranges.push((0, 0));
        }
    }
    out.push_str(&input[cursor..]);
    (out, ranges)
}

pub(super) fn extract_t024_type(message: &str) -> Option<&str> {
    let rest = message.strip_prefix("`_` is `")?;
    rest.strip_suffix('`')
}

#[cfg(test)]
mod tests {
    use super::find_expression_holes;
    use crate::source::FileId;

    #[test]
    fn a_section_owns_its_holes_and_a_bare_hole_is_typed() {
        let file = FileId::default();
        assert!(find_expression_holes("(_ + 1)", file, true).is_empty());
        assert!(find_expression_holes("(_2 - _1)", file, true).is_empty());
        assert_eq!(find_expression_holes("_ + 1", file, true).len(), 1);
        assert_eq!(find_expression_holes("f (_ + 1) _", file, true).len(), 1);
    }
}
