//! What a pattern is made of and what it binds: one reading of it for the
//! resolver, the checker and the editor.

use super::cst::{Node, Token};
use super::kind::SyntaxKind as K;

/// Whether a node of `kind` is a pattern.
pub fn is_pattern(kind: K) -> bool {
    (K::WildcardPat..=K::OrPat).contains(&kind)
}

/// Whether a node of `kind` is a pattern, a field of a record pattern, or a
/// list rest pattern (`...rest`), each of which holds or binds pattern names.
pub fn is_part(kind: K) -> bool {
    is_pattern(kind) || matches!(kind, K::RecordPatField | K::RestPat)
}

/// The name `node` itself binds: that of a variable pattern, or of a field a
/// record pattern names alone, `{ field }`.
pub fn binder(node: &Node) -> Option<Token> {
    let binds =
        node.kind == K::VarPat || (node.kind == K::RecordPatField && !node.has_token(K::Eq));
    binds
        .then(|| node.child_tokens().find(|t| t.kind == K::Ident))
        .flatten()
}

/// The names `pattern` binds, in source order. A type written inside it
/// binds none.
pub fn binders(pattern: &Node, out: &mut Vec<Token>) {
    if let Some(name) = binder(pattern) {
        out.push(name);
    }
    for part in pattern.nodes().filter(|n| is_part(n.kind)) {
        binders(part, out);
    }
}

/// Is the tuple pattern the unparenthesized list of positions of a clause?
pub fn column_group(pattern: &Node) -> bool {
    pattern.kind == K::TuplePat && !pattern.has_token(K::LParen)
}

/// Argument patterns of one clause. A tuple written with parentheses is
/// a single argument; only top-level commas introduce more positions.
pub fn clause_columns(arm: &Node) -> impl Iterator<Item = &Node> {
    let pattern = arm.nodes().next().filter(|n| is_pattern(n.kind));
    let group = pattern.filter(|n| column_group(n));
    pattern
        .filter(move |_| group.is_none())
        .into_iter()
        .chain(group.into_iter().flat_map(Node::nodes))
}

/// Source anchors for the implicit parameters of a clause function: the
/// first bar and the commas between the argument positions of its row.
pub fn clause_parameters(fun: &Node) -> impl Iterator<Item = Token> + '_ {
    let first = fun.nodes().find(|n| n.kind == K::MatchArm);
    let bar = first.and_then(|arm| arm.child_tokens().find(|t| t.kind == K::Pipe));
    let group = first
        .and_then(|arm| arm.nodes().next())
        .filter(|n| column_group(n));
    bar.into_iter().chain(
        group
            .into_iter()
            .flat_map(Node::child_tokens)
            .filter(|t| t.kind == K::Comma),
    )
}

/// Number of curried arguments declared by the first row.
pub fn clause_arity(fun: &Node) -> usize {
    clause_parameters(fun).count()
}
