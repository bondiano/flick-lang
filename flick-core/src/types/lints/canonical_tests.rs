use super::*;
use crate::syntax::parse;

fn find_first(node: &Node, kind: K) -> Option<&Node> {
    if node.kind == kind {
        return Some(node);
    }
    node.nodes().find_map(|child| find_first(child, kind))
}

#[test]
fn parent_of_returns_immediate_parent_even_when_ranges_match() {
    // `Block` has the exact same byte range as its single `SectionExpr` child.
    let src = "let f = (g _1 a)\n";
    let tree = parse(src, FileId::default()).tree;
    let section = find_first(&tree, K::SectionExpr).expect("section");
    let parent = parent_of(&tree, section).expect("parent");
    assert_eq!(parent.kind, K::Block);
    assert!(parent_of(&tree, &tree).is_none());

    // Direct argument, callee head, postfix field/question, and outer parens.
    for (src, target_kind, want_parent) in [
        ("let f = h (g _1 a) xs\n", K::SectionExpr, K::AppExpr),
        ("let f = (g _1 a) x\n", K::SectionExpr, K::AppExpr),
        ("let f = (g _1 a).x\n", K::SectionExpr, K::FieldExpr),
        ("let f = (g _1 a)?\n", K::SectionExpr, K::QuestionExpr),
        ("let f = h ((g _1 a)) xs\n", K::SectionExpr, K::ParenExpr),
        ("let f = x |> (g _1 a)\n", K::SectionExpr, K::BinExpr),
    ] {
        let tree = parse(src, FileId::default()).tree;
        let target = find_first(&tree, target_kind).expect(src);
        let parent = parent_of(&tree, target).expect(src);
        assert_eq!(parent.kind, want_parent, "{src}");
    }
}
