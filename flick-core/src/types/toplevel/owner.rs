//! Which top-level declaration a place of a module belongs to.

use crate::source::Span;
use crate::syntax::cst::Node;
use crate::types::Checker;

/// A node at the top level, and the declaration its places belong to.
pub(super) struct Extent {
    range: (u32, u32),
    /// What of the user's code its parts hold, in order and apart from each
    /// other: a generated node may range from the user's code to its own.
    user: Vec<(u32, u32)>,
    owner: (u32, u32),
}

impl Extent {
    fn of(node: &Node, owner: (u32, u32), generated: u32) -> Self {
        let mut parts = Vec::new();
        user_parts(node, generated, &mut parts);
        parts.sort_unstable();
        let mut user: Vec<(u32, u32)> = Vec::new();
        for (start, end) in parts {
            match user.last_mut() {
                Some(last) if start <= last.1 => last.1 = last.1.max(end),
                _ => user.push((start, end)),
            }
        }
        Self {
            range: node.range(),
            user,
            owner,
        }
    }

    fn has_user_code_at(&self, offset: u32) -> bool {
        let after = self.user.partition_point(|(start, _)| *start <= offset);
        after > 0 && offset < self.user[after - 1].1
    }
}

/// Whether a node of the user's code under `node`, before `generated`,
/// holds `offset`; a generated node may range from the user's code to its own.
pub(super) fn covers(node: &Node, offset: u32, generated: u32) -> bool {
    node.nodes().any(|n| {
        let (start, end) = n.range();
        (start <= offset && offset < end && end <= generated) || covers(n, offset, generated)
    })
}

/// The ranges of the nodes under `node` that end before `generated`.
fn user_parts(node: &Node, generated: u32, parts: &mut Vec<(u32, u32)>) {
    for part in node.nodes() {
        let range = part.range();
        if range.1 <= generated && range.0 < range.1 {
            parts.push(range);
        }
        user_parts(part, generated, parts);
    }
}

impl Checker<'_> {
    /// The top-level declaration containing `span`: a paired signature and
    /// definition share one owner, and any other top-level declaration (such
    /// as a `class`, `instance`, or `type` declaration) owns only itself.
    pub(in crate::types) fn owner_of(&self, span: Span) -> Option<(u32, u32)> {
        let extents = self.top.extents.get_or_init(|| {
            let items = self.top.items.iter().flat_map(|item| {
                let owner = item.decl.range();
                item.sig
                    .into_iter()
                    .chain([item.decl])
                    .map(move |node| (node, owner))
            });
            let others = self.root.into_iter().flat_map(Node::nodes);
            (items.chain(others.map(|node| (node, node.range()))))
                .map(|(node, owner)| Extent::of(node, owner, self.generated))
                .collect()
        });
        let holds = |extent: &&Extent| {
            let (start, end) = extent.range;
            (start <= span.start && span.end <= end)
                || (span.start < self.generated && extent.has_user_code_at(span.start))
        };
        extents.iter().find(holds).map(|extent| extent.owner)
    }
}

#[cfg(test)]
mod tests {
    use super::{Extent, covers};
    use crate::source::FileId;
    use crate::syntax::parse;

    #[test]
    fn user_code_is_where_a_node_before_the_generated_code_holds_it() {
        let text = "module A\n\nf : Int -> Int\nlet f x =\n  let y = x + 1\n  (y, [y, 2]) |> snd |> length\n\ntype T = A Int | B\n";
        let tree = parse(text, FileId::default()).tree;
        let end = u32::try_from(text.len()).expect("a short text");
        for generated in 0..=end {
            for node in tree.nodes() {
                let extent = Extent::of(node, (0, 0), generated);
                for offset in 0..end {
                    assert_eq!(
                        extent.has_user_code_at(offset),
                        covers(node, offset, generated),
                        "{offset} of {generated} in {:?}",
                        node.range()
                    );
                }
            }
        }
    }
}
