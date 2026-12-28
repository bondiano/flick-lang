//! Where a local name is bound: the nearest parameter, pattern or `let`
//! before its use in the scopes around it.

use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::patterns::{self, is_pattern};

/// The nodes from `root` down to the innermost one containing `offset`.
pub fn path_to(root: &Node, offset: u32) -> Vec<&Node> {
    let mut out = vec![root];
    let mut node = root;
    while let Some(child) = node
        .nodes()
        .find(|n| n.range().0 <= offset && offset <= n.range().1)
    {
        out.push(child);
        node = child;
    }
    out
}

/// The variable patterns of `pattern`.
pub fn binders(pattern: &Node, out: &mut Vec<(String, (u32, u32))>, text: &str) {
    let mut names = Vec::new();
    patterns::binders(pattern, &mut names);
    out.extend(
        names
            .iter()
            .map(|t| (t.text(text).to_owned(), (t.start, t.end))),
    );
}

/// The names a `let` binds for the statements after it.
fn let_binders(decl: &Node, text: &str) -> Vec<(String, (u32, u32))> {
    let mut out = Vec::new();
    if let Some(first) = decl.nodes().find(|n| is_pattern(n.kind)) {
        binders(first, &mut out, text);
    }
    out
}

/// Every name in scope at `offset`, innermost last: what completion offers.
pub fn in_scope(root: &Node, offset: u32, text: &str) -> Vec<(String, (u32, u32))> {
    in_scope_with(root, offset, text, &|_| false)
}

/// Include inferred recursive functions when checked binding information is available.
#[allow(clippy::too_many_lines)]
pub fn in_scope_with(
    root: &Node,
    offset: u32,
    text: &str,
    recursive: &dyn Fn((u32, u32)) -> bool,
) -> Vec<(String, (u32, u32))> {
    let path = path_to(root, offset);
    let mut out = Vec::new();
    for pair in path.windows(2) {
        let (scope, child) = (pair[0], pair[1]);
        let before = |n: &&Node| n.range().1 <= child.range().0;
        match scope.kind {
            K::ScopeExpr | K::UnpackExpr => {
                let binder = if scope.kind == K::UnpackExpr {
                    scope
                        .child_tokens()
                        .skip_while(|t| t.kind != K::Comma)
                        .find(|t| t.kind == K::Ident)
                } else {
                    scope.child_tokens().find(|t| t.kind == K::Ident)
                };
                if let Some(t) = binder
                    && t.end <= child.range().0
                {
                    out.push((t.text(text).to_owned(), (t.start, t.end)));
                }
            }
            K::Block => {
                for statement in scope.nodes().filter(before) {
                    if matches!(statement.kind, K::LetDecl | K::BindStmt) {
                        out.extend(let_binders(statement, text));
                    } else if statement.kind == K::BindGroup {
                        for bind in statement.nodes() {
                            out.extend(let_binders(bind, text));
                        }
                    }
                }
            }
            K::LetDecl => {
                // the name, then the parameters of `let f x y =` under their `Params` node
                let patterns: Vec<&Node> = scope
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
                let own = patterns.first().is_some_and(|p| p.range() == child.range());
                if !own {
                    // a recursive local sees itself; its parameters follow its name
                    if scope.has_token(K::RecKw) || recursive(scope.range()) {
                        out.extend(let_binders(scope, text));
                    }
                    for p in patterns.iter().skip(1).filter(|p| before(p)) {
                        binders(p, &mut out, text);
                    }
                }
            }
            // the element or body of a `for` sees the names of all its clauses
            K::ForExpr
                if scope
                    .nodes()
                    .next()
                    .is_some_and(|c| c.range() != child.range()) =>
            {
                let clauses = scope.nodes().take(1).flat_map(Node::nodes);
                for clause in clauses {
                    if matches!(clause.kind, K::LetDecl | K::BindStmt) {
                        out.extend(let_binders(clause, text));
                    } else if clause.kind == K::BindGroup {
                        for bind in clause.nodes() {
                            out.extend(let_binders(bind, text));
                        }
                    }
                }
            }
            // the user's code of a plugin's block: its patterns and `let`s before
            // shortcut: what the code of `component` and `server fn` sees; ask the
            // checker's binders when a plugin's code scopes the user's otherwise
            K::PluginExpr | K::PluginDecl | K::PluginRest | K::PluginArgs => {
                for n in scope.nodes().filter(before) {
                    if is_pattern(n.kind) {
                        binders(n, &mut out, text);
                    } else if n.kind == K::LetDecl {
                        out.extend(let_binders(n, text));
                    }
                }
            }
            K::FunExpr | K::MatchArm | K::FunType | K::TypeArm => {
                for p in scope.nodes().filter(|n| is_pattern(n.kind)).filter(before) {
                    binders(p, &mut out, text);
                }
            }
            K::TypeLetDecl => {
                for p in scope
                    .nodes()
                    .filter(|n| n.kind == K::Params)
                    .flat_map(Node::nodes)
                    .filter(|n| is_pattern(n.kind))
                    .filter(before)
                {
                    binders(p, &mut out, text);
                }
            }
            K::TypeBlock => {
                for statement in scope
                    .nodes()
                    .filter(|n| n.kind == K::TypeLet)
                    .filter(before)
                {
                    out.extend(let_binders(statement, text));
                }
            }
            K::TypeLet => {
                let first_pat = scope.nodes().find(|n| is_pattern(n.kind));
                let own = first_pat.is_some_and(|p| p.range() == child.range());
                if !own {
                    for p in scope
                        .nodes()
                        .filter(|n| n.kind == K::Params)
                        .flat_map(Node::nodes)
                        .filter(|n| is_pattern(n.kind))
                        .filter(before)
                    {
                        binders(p, &mut out, text);
                    }
                }
            }
            // the rest of a block after `use` sees its patterns, its
            // expression none
            K::UseStmt if child.kind == K::Block => {
                for p in scope.nodes().filter(|n| is_pattern(n.kind)) {
                    binders(p, &mut out, text);
                }
            }
            _ => {}
        }
    }
    out
}

/// The binder of the local `name` used at `offset`.
pub fn binder(root: &Node, offset: u32, name: &str, text: &str) -> Option<(u32, u32)> {
    in_scope(root, offset, text)
        .into_iter()
        .rev()
        .find(|(n, _)| n == name)
        .map(|(_, r)| r)
}

/// The `unpack ... as K` module binder of `name` in scope at `offset`, if any.
#[cfg(feature = "ide")]
pub fn module_binder(root: &Node, offset: u32, name: &str, text: &str) -> Option<(u32, u32)> {
    let path = path_to(root, offset);
    let mut found = None;
    for pair in path.windows(2) {
        let (scope, child) = (pair[0], pair[1]);
        if scope.kind == K::UnpackExpr
            && let Some(t) = scope
                .child_tokens()
                .skip_while(|t| t.kind != K::AsKw)
                .find(|t| t.kind == K::Con)
            && t.end <= child.range().0
            && t.text(text) == name
        {
            found = Some((t.start, t.end));
        }
    }
    found
}
