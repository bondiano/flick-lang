//! A match owned by a section, including numbered arguments used by its rows.

use super::{Function, Ide, K, Node};
use crate::diagnostics::Edit;
use crate::ide::{locals, sections};
use crate::source::FileId;
use crate::types::{section_arity, section_holes};

impl Ide<'_> {
    pub(super) fn section_rows(
        &self,
        file: FileId,
        fun: &Function<'_>,
        subject: &Node,
        arms: &[&Node],
        header: Edit,
    ) -> Option<Vec<Edit>> {
        let text = self.text(file);
        let holes = section_holes(fun.node, text);
        // Parentheses forming a tuple section own their holes independently.
        let &(_, matched) = holes.iter().find(|(range, _)| *range == subject.range())?;
        let arity = section_arity(&holes);
        let mut taken: Vec<_> = self
            .complete_names(file, fun.start, None)
            .into_iter()
            .map(|c| c.label)
            .collect();
        taken.extend(
            fun.node
                .tokens()
                .iter()
                .filter(|t| t.kind == K::Ident)
                .map(|t| t.text(text).to_owned()),
        );
        let names = sections::fresh(&taken, arity);
        let mut edits = vec![header];
        for &arm in arms {
            let pattern = arm.nodes().next()?;
            let (start, end) = pattern.range();
            let original = &text[start as usize..end as usize];
            let mut columns = vec!["_"; arity];
            columns[matched as usize - 1] = original;
            let mut reads = Vec::new();
            for &(site, index) in holes
                .iter()
                .filter(|(site, _)| end <= site.0 && site.1 <= arm.range().1)
            {
                let column = index as usize - 1;
                let name = match (index == matched, pattern.kind) {
                    (false, _) | (true, K::WildcardPat) => &names[column],
                    // An arm binder can name the whole argument if this use still sees it.
                    (true, K::VarPat)
                        if locals::binder(arm, site.0, original, text) == Some(pattern.range()) =>
                    {
                        original
                    }
                    _ => return None,
                };
                columns[column] = name;
                reads.push(super::edit(file, site.0, site.1, name));
            }
            let row = columns.join(", ");
            if row != original {
                edits.push(super::edit(file, start, end, row));
            }
            edits.extend(reads);
        }
        Some(edits)
    }
}
