//! Navigation for debugging expressions. A keyword here has occurrences,
//! but there is no declaration to rename or jump to.

use super::rename::Occurrence;
use super::{Highlight, HighlightKind, Ide, tree};
use crate::source::FileId;
use crate::syntax::cst::{Node, Token};
use crate::syntax::kind::SyntaxKind as K;

fn keyword(node: &Node) -> Option<Token> {
    let kind = match node.kind {
        K::TodoExpr => K::TodoKw,
        K::PrefixExpr => K::EchoKw,
        _ => return None,
    };
    node.child_tokens().find(|t| t.kind == kind)
}

fn selected(root: &Node, offset: u32) -> Option<K> {
    tree::path_to(root, offset)
        .into_iter()
        .filter_map(keyword)
        .find(|t| t.start <= offset && offset <= t.end)
        .map(|t| t.kind)
}

fn visit(node: &Node, kind: K, found: &mut impl FnMut(Token)) {
    if let Some(t) = keyword(node).filter(|t| t.kind == kind) {
        found(t);
    }
    for child in node.nodes() {
        visit(child, kind, found);
    }
}

impl Ide<'_> {
    /// All expression occurrences of the selected debug keyword in the
    /// analyzed package. Include open buffers and skip dependency sources.
    pub fn debug_references(&self, file: FileId, offset: u32) -> Option<Vec<Occurrence>> {
        let current = self.module(file)?;
        let kind = selected(&current.tree, offset)?;
        let mut out = Vec::new();
        for m in &self.analysis.modules {
            if m.package == current.package {
                visit(&m.tree, kind, &mut |t| {
                    out.push((m.file, (t.start, t.end)));
                });
            }
        }
        // Inline modules can share a source file with their parent.
        out.sort_unstable();
        out.dedup();
        Some(out)
    }

    pub(super) fn debug_highlights(&self, file: FileId, offset: u32) -> Option<Vec<Highlight>> {
        let tree = &self.module(file)?.tree;
        let kind = selected(tree, offset)?;
        let mut out = Vec::new();
        visit(tree, kind, &mut |t| {
            out.push(Highlight {
                start: t.start,
                end: t.end,
                kind: HighlightKind::Text,
            });
        });
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::fixture_of;
    use super::HighlightKind;

    #[test]
    fn only_expression_keywords_link_and_only_the_current_document_lights_up() {
        let main = r#"module App.Main exposing (..)

import App.Other

// todo echo
pending : todo
let pending = "todo echo 𝄞"

run : Int -> Int
let run n =
  if n > 0 then echo (n |> echo) else todo "echo"

next : Int
let next = todo "later"
"#;
        let other = "module App.Other exposing (..)\n\nrun : Int -> Int\nlet run n = if n > 0 then echo n else todo\n";
        let f = fixture_of(&[("src/App/Other.fl", other), ("src/App/Main.fl", main)]);
        let ide = f.ide();
        let file = f.file("App.Main");
        for (marker, left, right, word) in [
            ("echo (", "echo (", "echo)", "echo"),
            ("todo \"", "todo \"", "todo \"later", "todo"),
        ] {
            let at = f.at("App.Main", marker, 0) + 1;
            let hits = ide.debug_references(file, at).expect("expression");
            let width = u32::try_from(word.len()).expect("keyword");
            let ranges = [left, right].map(|s| {
                let start = f.at("App.Main", s, 0);
                (start, start + width)
            });
            assert_eq!(hits.len(), 3, "{hits:?}");
            for range in ranges {
                assert!(hits.contains(&(file, range)));
            }
            let start = f.at("App.Other", word, 0);
            assert!(hits.contains(&(f.file("App.Other"), (start, start + width))));
            let highlights = ide.document_highlights(file, at);
            assert!(highlights.iter().all(|h| h.kind == HighlightKind::Text));
            assert_eq!(
                highlights
                    .iter()
                    .map(|h| (h.start, h.end))
                    .collect::<Vec<_>>(),
                ranges
            );
        }
        for marker in ["todo echo", "todo\nlet", "echo 𝄞", "echo\""] {
            let at = f.at("App.Main", marker, 0) + 1;
            assert!(ide.debug_references(file, at).is_none());
        }
    }
}
