//! Semantic views of syntax sugar, shared by checking and lowering.
//! `use p … <- e` and the statements after it in its block mean
//! `e (fun p … -> statements)`. The passes that give a `use` statement a
//! meaning read it as that application, built here from its nodes; the
//! tree keeps the statement as written.

use super::cst::{Element, Node, Token};
use super::kind::SyntaxKind as K;
use super::patterns::is_pattern;

/// `.{ id; email }` means `({ id = _.id; email = _.email })`. Each read
/// uses the same section parameter. The invisible receiver has an empty
/// range at its label so that the field read itself spans just the label.
/// Keep `ProjectionField` distinct from a literal's `RecordField`: the
/// label belongs to the input record for navigation and renaming.
#[inline(never)]
pub fn on_projection_section<T>(node: &Node, walk: impl FnOnce(&Node) -> T) -> T {
    let mut section = Node {
        kind: K::SectionExpr,
        children: Vec::with_capacity(2),
    };
    let mut record = Node {
        kind: K::RecordExpr,
        children: Vec::with_capacity(node.children.len()),
    };
    for child in &node.children {
        match child {
            Element::Token(t) if t.kind == K::Dot => section.children.push(child.clone()),
            Element::Node(field) if field.kind == K::ProjectionField => {
                let start = field.range().0;
                let receiver = Node {
                    kind: K::HoleExpr,
                    children: vec![Element::Token(Token {
                        kind: K::Underscore,
                        start,
                        end: start,
                    })],
                };
                let mut read = field.clone();
                read.kind = K::FieldExpr;
                read.children.insert(0, Element::Node(receiver));
                record.children.push(Element::Node(Node {
                    kind: K::ProjectionField,
                    children: vec![Element::Node(read)],
                }));
            }
            _ => record.children.push(child.clone()),
        }
    }
    section.children.push(Element::Node(record));
    walk(&section)
}

/// The parts of a `UseStmt`.
pub struct UseParts<'n> {
    /// The `use` keyword.
    pub keyword: Option<Token>,
    pub patterns: Vec<&'n Node>,
    /// `e` after `<-`.
    pub value: Option<&'n Node>,
    /// The statements after the `use` in its block.
    pub body: Option<&'n Node>,
}

pub fn use_parts(node: &Node) -> UseParts<'_> {
    let arrow = node.child_tokens().find(|t| t.kind == K::LArrow);
    let after = |n: &Node| arrow.is_some_and(|a| n.range().0 >= a.end);
    UseParts {
        keyword: node.child_tokens().find(|t| t.kind == K::UseKw),
        patterns: node
            .nodes()
            .filter(|n| is_pattern(n.kind) && !after(n))
            .collect(),
        value: node.nodes().find(|n| n.kind != K::Block && after(n)),
        body: node.nodes().find(|n| n.kind == K::Block),
    }
}

/// The function a `use` statement passes: a `fun` of its patterns, or of
/// `()` without one, whose body is the statements after it. `<-` stands
/// for `->`, and for `()` without a pattern, so the function spans its
/// patterns and body: no node of the tree has that range, while the block
/// around a `use` may have the statement's. The `use` keyword, after the
/// patterns, tells the `use` it comes from.
pub fn use_function(node: &Node) -> Node {
    let parts = use_parts(node);
    let mut children = Vec::with_capacity(parts.patterns.len() + 3);
    let arrow = node
        .child_tokens()
        .find(|t| t.kind == K::LArrow)
        .map(Element::Token);
    if parts.patterns.is_empty() {
        children.push(Element::Node(Node {
            kind: K::UnitPat,
            children: arrow.into_iter().collect(),
        }));
        children.extend(parts.keyword.map(Element::Token));
    } else {
        children.extend(parts.patterns.iter().map(|&p| Element::Node(p.clone())));
        children.extend(parts.keyword.map(Element::Token));
        children.extend(arrow);
    }
    children.extend(parts.body.map(|b| Element::Node(b.clone())));
    Node {
        kind: K::FunExpr,
        children,
    }
}

/// `walk` over the application a `use` statement means, in a frame of its
/// own: the recursive walks that call it keep the node out of theirs, so
/// each level of nesting costs no more stack than before `use` existed.
#[inline(never)]
pub fn on_use_application<T>(node: &Node, walk: impl FnOnce(&Node) -> T) -> T {
    walk(&use_application(node))
}

/// `e (fun p … -> statements)` of a `use` statement: a call of `e`'s own
/// function with `e`'s arguments and then the function when `e` is a call,
/// as `f a (fun p -> …)` is written; else `e`, in parentheses unless it is
/// a name, a field or an accessor, applied to the function. A `use` the
/// parser rejected, without an expression or statements after it, is an
/// `Error` node, which means nothing more.
pub fn use_application(node: &Node) -> Node {
    let parts = use_parts(node);
    let (Some(value), Some(_)) = (
        parts.value,
        parts.body.filter(|b| b.nodes().next().is_some()),
    ) else {
        return Node {
            kind: K::Error,
            children: Vec::new(),
        };
    };
    let function = Element::Node(use_function(node));
    let call = value.kind == K::AppExpr
        && !value
            .nodes()
            .any(|n| matches!(n.kind, K::HoleExpr | K::Children));
    let mut children = if call {
        value.children.clone()
    } else if matches!(
        value.kind,
        K::NameExpr
            | K::FieldExpr
            | K::IndexExpr
            | K::AccessorExpr
            | K::ProjectionExpr
            | K::ParenExpr
    ) {
        vec![Element::Node(value.clone())]
    } else {
        vec![Element::Node(Node {
            kind: K::ParenExpr,
            children: vec![Element::Node(value.clone())],
        })]
    };
    children.push(function);
    Node {
        kind: K::AppExpr,
        children,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::SourceMap;
    use crate::syntax::parse;

    fn shape(node: &Node, src: &str) -> String {
        let parts: Vec<String> = node
            .children
            .iter()
            .filter_map(|c| match c {
                Element::Node(n) => Some(shape(n, src)),
                Element::Token(t) if t.kind.is_trivia() => None,
                Element::Token(t) => Some(t.text(src).to_owned()),
            })
            .collect();
        format!("({:?} {})", node.kind, parts.join(" "))
    }

    fn application(src: &str) -> (String, (u32, u32), (u32, u32)) {
        fn find(node: &Node) -> Option<&Node> {
            if node.kind == K::UseStmt {
                return Some(node);
            }
            node.nodes().find_map(find)
        }
        let mut map = SourceMap::default();
        let file = map.add("t.fl", src);
        let parsed = parse(src, file);
        let stmt = find(&parsed.tree).expect("a use");
        let app = use_application(stmt);
        let function = app.nodes().last().expect("the function").clone();
        assert!(function.has_token(K::UseKw), "it tells its `use`");
        (shape(&app, src), function.range(), stmt.range())
    }

    #[test]
    fn a_use_is_its_value_applied_to_a_function_of_the_rest() {
        let src = "let f r =\n  use c <- ScopedRef.use r\n  ping c\n";
        let (app, function, stmt) = application(src);
        assert_eq!(
            app,
            "(AppExpr (NameExpr ScopedRef . use) (NameExpr r) (FunExpr (VarPat c) use <- \
             (Block (AppExpr (NameExpr ping) (NameExpr c)))))"
        );
        let pattern = u32::try_from(src.find("c <-").expect("the pattern")).expect("small");
        assert_eq!(
            function,
            (pattern, stmt.1),
            "from the pattern to the end of the block"
        );
        let src = "let f g =\n  use <- g\n  1\n";
        let (app, function, stmt) = application(src);
        assert_eq!(
            app,
            "(AppExpr (NameExpr g) (FunExpr (UnitPat <-) use (Block (Literal 1))))"
        );
        let arrow = u32::try_from(src.find("<-").expect("the arrow")).expect("small");
        assert_eq!(
            function,
            (arrow, stmt.1),
            "from the arrow to the end of the block"
        );
        let (app, ..) = application("let f g x =\n  use a b <- x |> g\n  a\n");
        assert_eq!(
            app,
            "(AppExpr (ParenExpr (BinExpr (NameExpr x) |> (NameExpr g))) \
             (FunExpr (VarPat a) (VarPat b) use <- (Block (NameExpr a))))"
        );
        let (app, ..) = application("let f g =\n  use a <- g _ 1\n  a\n");
        assert!(
            app.starts_with("(AppExpr (ParenExpr (AppExpr (NameExpr g) (HoleExpr _)"),
            "{app}"
        );
    }

    #[test]
    fn a_rejected_use_means_nothing() {
        let src = "let f g =\n  use a <- g\n";
        let mut map = SourceMap::default();
        let file = map.add("t.fl", src);
        let parsed = parse(src, file);
        let stmt = parsed
            .tree
            .nodes()
            .next()
            .and_then(|d| d.nodes().last())
            .and_then(|b| b.nodes().next());
        let stmt = stmt.expect("the use");
        assert_eq!(stmt.kind, K::UseStmt);
        assert_eq!(use_application(stmt).kind, K::Error);
    }
}
