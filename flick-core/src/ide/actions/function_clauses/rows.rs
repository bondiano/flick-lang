//! Substitute each matched binder inside its original argument pattern.
use super::{Analyzed, Edit, Function, K, Node, Range, Token, edit, read_binding, unparen};
use crate::syntax::patterns;
use std::collections::HashSet;

pub(super) fn argument_rows(
    fun: &Function<'_>,
    module: &Analyzed,
    text: &str,
    binders: &[Range],
    arms: &[&Node],
    header: Edit,
) -> Option<Vec<Edit>> {
    let rows = pattern_rows(fun.node, module, text, &fun.params, binders, arms)?;
    let mut changes = vec![header];
    for (arm, columns) in arms.iter().zip(rows) {
        let (start, end) = arm.nodes().next()?.range();
        if text[start as usize..end as usize] != columns {
            changes.push(edit(module.file, start, end, columns));
        }
    }
    Some(changes)
}

/// Substitute the inner patterns into either function parameters or an outer arm.
pub(in super::super) fn pattern_rows(
    owner: &Node,
    module: &Analyzed,
    text: &str,
    params: &[&Node],
    binders: &[Range],
    arms: &[&Node],
) -> Option<Vec<String>> {
    // Look up uses by binder, so shadowed names, interpolation and nested closures
    // all follow the same resolution as the original program.
    let mut parameter_names = Vec::new();
    for param in params {
        patterns::binders(param, &mut parameter_names);
    }
    let parameters: HashSet<_> = parameter_names.iter().map(|t| (t.start, t.end)).collect();
    if !binders.iter().all(|b| parameters.contains(b)) {
        return None;
    }
    let (from, to) = (arms.first()?.range().0, arms.last()?.range().1);
    let references: Vec<_> = module
        .typing
        .binders
        .iter()
        .filter(|(site, binder)| site.0 >= from && site.1 <= to && parameters.contains(binder))
        .collect();

    let mut rows = Vec::with_capacity(arms.len());
    for arm in arms {
        let pattern = arm
            .nodes()
            .next()
            .filter(|n| patterns::is_pattern(n.kind))?;
        let pieces = row_pieces(pattern, binders.len())?;
        let end = pattern.range().1;
        let mut used: HashSet<_> = references
            .iter()
            .filter(|(site, _)| site.0 >= end && site.1 <= arm.range().1)
            .map(|(_, binder)| **binder)
            .collect();
        // Punned record parameters have no checker binding site. The lexical
        // lookup also handles locally shadowed names in partially checked files.
        for token in arm
            .tokens()
            .into_iter()
            .filter(|t| t.kind == K::Ident && t.start >= end)
        {
            if parameter_names
                .iter()
                .any(|p| p.text(text) == token.text(text))
                && let Some(binding) = read_binding(owner, token, text)
            {
                used.insert(binding);
            }
        }
        let mut arm_names = Vec::new();
        patterns::binders(pattern, &mut arm_names);
        let row = Row {
            text,
            binders,
            pieces: &pieces,
            used: &used,
            arm_names: &arm_names,
            keep_alias: owner.kind == K::MatchArm,
        };
        let columns: Option<Vec<_>> = params.iter().map(|param| row.column(param)).collect();
        rows.push(columns?.join(", "));
    }
    Some(rows)
}

/// A tuple of arguments is flattened only when the arm can be separated into
/// columns. In particular, two correlated tuple alternatives remain a match.
fn row_pieces(pattern: &Node, count: usize) -> Option<Vec<Option<&Node>>> {
    if count == 1 {
        return Some(vec![Some(pattern)]);
    }
    let inner = unparen(pattern, K::ParenPat)?;
    let pieces: Vec<_> = match inner.kind {
        K::WildcardPat => vec![None; count],
        K::TuplePat => inner.nodes().map(Some).collect(),
        _ => return None,
    };
    if pieces.len() != count
        || pattern.tokens().iter().any(|t| {
            t.kind.is_comment()
                && !pieces
                    .iter()
                    .flatten()
                    .any(|p| p.range().0 <= t.start && t.end <= p.range().1)
        })
    {
        return None;
    }
    Some(pieces)
}

struct Row<'a> {
    text: &'a str,
    binders: &'a [Range],
    pieces: &'a [Option<&'a Node>],
    used: &'a HashSet<Range>,
    arm_names: &'a [Token],
    keep_alias: bool,
}

impl Row<'_> {
    fn column(&self, param: &Node) -> Option<String> {
        let mut out = String::new();
        let mut cursor = param.range().0;
        self.substitute(param, None, &mut cursor, &mut out)?;
        out.push_str(&self.text[cursor as usize..param.range().1 as usize]);
        Some(out)
    }

    fn substitute(
        &self,
        node: &Node,
        parent: Option<K>,
        cursor: &mut u32,
        out: &mut String,
    ) -> Option<()> {
        if let Some(name) = patterns::binder(node) {
            let range = (name.start, name.end);
            let original = name.text(self.text);
            let matched = self.binders.iter().position(|b| *b == range);
            let pattern = matched.and_then(|index| self.pieces[index]);
            let alias = matched.is_some() && self.used.contains(&range);
            let piece = if matched.is_some() {
                if alias {
                    if pattern.is_none_or(|p| p.kind == K::WildcardPat) {
                        return Some(());
                    }
                    // Converting an argument to clauses still requires its
                    // original name to be unused in a non-wildcard branch.
                    if !self.keep_alias {
                        return None;
                    }
                }
                pattern.map_or("_", |p| {
                    &self.text[p.range().0 as usize..p.range().1 as usize]
                })
            } else if self.arm_names.iter().any(|t| t.text(self.text) == original)
                || !self.used.contains(&range)
            {
                "_"
            } else {
                return Some(());
            };
            out.push_str(&self.text[*cursor as usize..name.start as usize]);
            if node.kind == K::RecordPatField {
                out.push_str(original);
                out.push_str(" = ");
            }
            let group = parent == Some(K::ConPat)
                && piece != "_"
                && pattern.is_some_and(|p| {
                    alias
                        || matches!(p.kind, K::OrPat | K::AsPat)
                        || (p.kind == K::ConPat && p.nodes().next().is_some())
                });
            if group {
                out.push('(');
            }
            if alias && pattern.is_some_and(|p| p.kind == K::OrPat) {
                out.push('(');
                out.push_str(piece);
                out.push(')');
            } else {
                out.push_str(piece);
            }
            if alias {
                out.push_str(" as ");
                out.push_str(original);
            }
            if group {
                out.push(')');
            }
            *cursor = name.end;
        }
        for child in node.nodes().filter(|n| patterns::is_part(n.kind)) {
            self.substitute(child, Some(node.kind), cursor, out)?;
        }
        Some(())
    }
}
