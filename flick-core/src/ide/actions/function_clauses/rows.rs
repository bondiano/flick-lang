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
    let file = module.file;
    // Look up uses by binder, so shadowed names, interpolation and nested closures
    // all follow the same resolution as the original program.
    let mut parameter_names = Vec::new();
    for param in &fun.params {
        patterns::binders(param, &mut parameter_names);
    }
    let parameters: HashSet<_> = parameter_names.iter().map(|t| (t.start, t.end)).collect();
    if !binders.iter().all(|b| parameters.contains(b)) {
        return None;
    }
    let references: Vec<_> = module
        .typing
        .binders
        .iter()
        .filter(|(site, binder)| {
            site.0 >= fun.body.range().0
                && site.1 <= fun.body.range().1
                && parameters.contains(binder)
        })
        .collect();

    let mut changes = vec![header];
    for arm in arms {
        let pattern = arm
            .nodes()
            .next()
            .filter(|n| patterns::is_pattern(n.kind))?;
        let pieces = row_pieces(pattern, binders.len())?;
        let (start, end) = pattern.range();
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
                && let Some(binding) = read_binding(fun.node, token, text)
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
        };
        let columns: Option<Vec<_>> = fun.params.iter().map(|param| row.column(param)).collect();
        let columns = columns?.join(", ");
        if text[start as usize..end as usize] != columns {
            changes.push(edit(file, start, end, columns));
        }
    }
    Some(changes)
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
            let piece = if matched.is_some() {
                let pat = pattern;
                let wild = pat.is_none_or(|p| p.kind == K::WildcardPat);
                // Flick has no as-pattern: a constructor match cannot also retain the
                // entire argument for a guard or a body that still references it.
                if self.used.contains(&range) {
                    if !wild {
                        return None;
                    }
                    return Some(());
                }
                pat.map_or("_", |p| {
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
                    matches!(p.kind, K::OrPat | K::AsPat)
                        || (p.kind == K::ConPat && p.nodes().next().is_some())
                });
            if group {
                out.push('(');
            }
            out.push_str(piece);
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
