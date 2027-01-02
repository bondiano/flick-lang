//! Top-level definitions of one module, duplicate definitions and cycles of
//! transparent type aliases.

use std::collections::{HashMap, VecDeque};

use super::syntax::TESTS;
use super::{Decl, Namespace};
use crate::diagnostics::{Diagnostic, codes};
use crate::source::{FileId, Span};
use crate::syntax::cst::{Node, Token, foreign_words};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal::string_value;
use crate::syntax::patterns::binders;

#[derive(Debug, Clone)]
pub(super) struct Def {
    pub namespace: Namespace,
    pub name: String,
    pub span: Span,
    /// Type of a constructor, class of a method, `kind` of a kind member.
    pub parent: Option<String>,
    pub decl: Decl,
    /// A signature; pairing with its definition is checked later.
    pub signature: bool,
    /// Why a `foreign blocked` value cannot be used.
    pub blocked: Option<String>,
}

pub(super) fn collect(tree: &Node, text: &str, file: FileId) -> Vec<Def> {
    let mut defs = Vec::new();
    for decl in tree.nodes() {
        declaration(decl, text, file, &mut defs);
    }
    let variants = super::specializations::variants(tree, text);
    if !variants.is_empty() {
        defs.retain(|d| {
            !variants
                .iter()
                .filter(|v| v.decl.kind != K::Attribute)
                .any(|v| {
                    v.signature.is_some_and(|s| d.span.start == s.start)
                        || d.span.start == v.binder.start
                })
        });
    }
    defs
}

#[allow(clippy::too_many_lines)]
fn declaration(decl: &Node, text: &str, file: FileId, defs: &mut Vec<Def>) {
    let decl_node = decl;
    let def = |namespace, token: Token, parent: Option<&str>, decl| Def {
        namespace,
        name: token.text(text).to_owned(),
        span: Span::new(file, token.start, token.end),
        parent: parent.map(str::to_owned),
        decl,
        signature: decl_node.kind == K::Signature,
        blocked: None,
    };
    let first = |kind: K| decl.child_tokens().find(|t| t.kind == kind);
    match decl.kind {
        K::Signature => {
            defs.extend(first(K::Ident).map(|t| def(Namespace::Value, t, None, Decl::Let)));
        }
        K::ForeignDecl => defs.extend(foreign(decl, text, def)),
        K::ForeignGroup => {
            for members in decl.nodes().filter(|n| n.kind == K::Members) {
                for member in members.nodes() {
                    if member.kind == K::ForeignEntry {
                        defs.extend(foreign(member, text, def));
                    }
                }
            }
        }
        K::LetDecl => {
            let mut names = Vec::new();
            match decl.nodes().next() {
                Some(name) if name.kind == K::VarPat => {
                    names.extend(name.child_tokens().find(|t| t.kind == K::Ident));
                }
                Some(pattern) => binders(pattern, &mut names),
                None => {}
            }
            defs.extend(
                names
                    .into_iter()
                    .map(|t| def(Namespace::Value, t, None, Decl::Let)),
            );
        }
        K::TypeLetDecl => {
            defs.extend(first(K::Con).map(|t| def(Namespace::Type, t, None, Decl::TypeLet)));
        }
        K::RecGroup => {
            for members in decl.nodes().filter(|n| n.kind == K::Members) {
                for member in members.nodes() {
                    declaration(member, text, file, defs);
                }
            }
        }
        K::TypeDecl
        | K::ModuleTypeDecl
        | K::KindDecl
        | K::ErrorDecl
        | K::ServiceDecl
        | K::ClassDecl => {
            let Some(name) = first(K::Con) else { return };
            let parent = name.text(text);
            let variants = members(decl, text, parent);
            // a constructor only generated code can name is the declaring
            // code's alone: the type leaves the module without it
            let sealed = variants.iter().any(|v| v.text(text).contains('$'));
            let form = match decl.kind {
                K::TypeDecl if sealed || decl.has_token(K::OpaqueKw) => Decl::Opaque,
                K::TypeDecl if !variants.is_empty() => Decl::Adt,
                K::TypeDecl if decl.has_token(K::Eq) => Decl::Alias,
                K::TypeDecl => Decl::Abstract,
                K::ModuleTypeDecl => Decl::ModuleType,
                K::KindDecl => Decl::Kind,
                K::ErrorDecl => Decl::Error,
                K::ServiceDecl => Decl::Service,
                _ => Decl::Class,
            };
            defs.push(def(Namespace::Type, name, None, form));
            // kind members are type-level names: `Js.Nullable NonNull a`
            let (member_space, member) = match decl.kind {
                K::KindDecl => (Namespace::Type, Decl::KindMember),
                _ => (Namespace::Constructor, Decl::Constructor),
            };
            // the constructor of an error is the error's own name, with or without fields
            if decl.kind == K::ErrorDecl {
                defs.push(def(
                    Namespace::Constructor,
                    name,
                    Some(parent),
                    Decl::Constructor,
                ));
            } else {
                for variant in variants {
                    defs.push(def(member_space, variant, Some(parent), member));
                }
            }
            let methods = decl
                .nodes()
                .filter(|n| n.kind == K::Members)
                .flat_map(Node::nodes);
            let mut declared = Vec::new();
            for sig in methods.filter(|n| decl.kind == K::ClassDecl && n.kind == K::Signature) {
                let method = sig.child_tokens().find(|t| t.kind == K::Ident);
                // a repeated signature is the method's default signature
                let method = method.filter(|t| {
                    let new = !declared.contains(&t.text(text));
                    declared.push(t.text(text));
                    new
                });
                defs.extend(method.map(|t| def(Namespace::Value, t, Some(parent), Decl::Method)));
            }
        }
        _ => {}
    }
}

/// The names of the variants of a declaration; a member of a kind named
/// like its kind is the kind's own entity.
fn members(decl: &Node, text: &str, parent: &str) -> Vec<Token> {
    decl.nodes()
        .filter(|n| n.kind == K::Variant)
        .filter_map(|v| v.child_tokens().find(|t| t.kind == K::Con))
        .filter(|t| decl.kind != K::KindDecl || t.text(text) != parent)
        .collect()
}

/// `foreign <mode> <name> …`; `foreign blocked <name> "<reason>"`.
fn foreign(
    decl: &Node,
    text: &str,
    def: impl Fn(Namespace, Token, Option<&str>, Decl) -> Def,
) -> Option<Def> {
    let (mode, name) = foreign_words(decl);
    let blocked = mode.is_some_and(|m| m.text(text) == "blocked");
    let def = def(Namespace::Value, name?, None, Decl::Foreign);
    if !blocked {
        return Some(def);
    }
    let reason = decl.child_tokens().find(|t| t.kind == K::String);
    Some(Def {
        decl: Decl::Blocked,
        blocked: Some(reason.map_or_default(|t| string_value(t.text(text)))),
        ..def
    })
}

/// A second definition of a name in the same namespace. `generated` is
/// where the code of plugins starts, and `tests` the first `suite` or `test`
/// block, whose code declares the module's `tests`.
pub(super) fn duplicates(defs: &[Def], generated: u32, tests: Option<Span>) -> Vec<Diagnostic> {
    let mut first: HashMap<(Namespace, &str, bool), &Def> = HashMap::new();
    let mut out = Vec::new();
    for def in defs {
        let key = (def.namespace, def.name.as_str(), def.signature);
        let by_hand = |d: &Def| d.span.start < generated;
        match first.get(&key) {
            // the blocks' `tests` and one written by hand
            Some(original)
                if def.name == TESTS
                    && def.namespace == Namespace::Value
                    && by_hand(def) != by_hand(original)
                    && let Some(blocks) = tests =>
            {
                let written = if by_hand(def) { def } else { original };
                out.push(
                    Diagnostic::error(
                        codes::R008,
                        "this module declares `tests` by hand and its `suite` and `test` blocks \
                         declare them too: move the hand-written tests into a block or drop the \
                         blocks",
                        written.span,
                    )
                    .with_related(blocks, "the blocks start here"),
                );
            }
            Some(original) => out.push(
                Diagnostic::error(
                    codes::R008,
                    format!("`{}` is defined more than once", def.name),
                    def.span,
                )
                .with_related(original.span, "first defined here"),
            ),
            None => {
                first.insert(key, def);
            }
        }
    }
    out
}

/// Drops the signatures of names that have a definition, which describes
/// the entity better (`foreign`, not `let`).
pub(super) fn defined(defs: Vec<Def>) -> Vec<Def> {
    let has_definition = |s: &Def| {
        defs.iter()
            .any(|d| !d.signature && d.namespace == s.namespace && d.name == s.name)
    };
    let keep: Vec<bool> = defs
        .iter()
        .map(|d| !d.signature || !has_definition(d))
        .collect();
    defs.into_iter()
        .zip(keep)
        .filter_map(|(d, k)| k.then_some(d))
        .collect()
}

/// Transparent aliases must be acyclic: `type alias A = List A` needs a nominal type.
pub(super) fn alias_cycles(tree: &Node, text: &str, file: FileId) -> Vec<Diagnostic> {
    let mut aliases: Vec<(String, Span, Vec<String>)> = Vec::new();
    for decl in tree.nodes().filter(|n| n.kind == K::TypeDecl) {
        let is_alias = decl.has_token(K::Eq)
            && !decl.has_token(K::OpaqueKw)
            && !decl.nodes().any(|n| n.kind == K::Variant);
        let Some(name) = decl.child_tokens().find(|t| t.kind == K::Con) else {
            continue;
        };
        if is_alias {
            let span = Span::new(file, name.start, name.end);
            aliases.push((name.text(text).to_owned(), span, alias_names(decl, text)));
        }
    }
    let index: HashMap<&str, usize> = aliases
        .iter()
        .enumerate()
        .map(|(i, a)| (a.0.as_str(), i))
        .collect();
    let edges: Vec<Vec<usize>> = aliases
        .iter()
        .map(|(_, _, refs)| {
            refs.iter()
                .filter_map(|r| index.get(r.as_str()).copied())
                .collect()
        })
        .collect();
    let mut out = Vec::new();
    for (cycle, chain) in cycles(&edges, &|i| &aliases[i].0) {
        let (name, span, _) = &aliases[cycle[0]];
        let mut diagnostic = Diagnostic::error(
            codes::R007,
            format!("type alias `{name}` is cyclic: {chain}"),
            *span,
        );
        for &i in cycle.iter().skip(1) {
            diagnostic = diagnostic.with_related(
                aliases[i].1,
                format!("`{}` is part of the cycle", aliases[i].0),
            );
        }
        out.push(diagnostic.with_fix(|| {
            (
                format!("make `{name}` a nominal type, e.g. `type {name} = {name} of …`"),
                Vec::new(),
            )
        }));
    }
    out
}

/// Unqualified capitalized names the body of an alias declaration refers to.
pub(crate) fn alias_names(decl: &Node, text: &str) -> Vec<String> {
    let mut names = Vec::new();
    for rhs in decl.nodes().filter(|n| n.kind != K::TypeParam) {
        type_names(rhs, text, &mut names);
    }
    names
}

/// Unqualified capitalized names a type refers to.
fn type_names(node: &Node, text: &str, out: &mut Vec<String>) {
    if node.kind == K::NameType && !node.has_token(K::Dot) {
        out.extend(
            node.child_tokens()
                .filter(|t| t.kind == K::Con)
                .map(|t| t.text(text).to_owned()),
        );
    }
    // the path of an endpoint, `Get (Articles None) …`, names constructors
    // of a route type, not the group `Articles`
    let endpoint = node.kind == K::AppType
        && node.nodes().next().is_some_and(|head| {
            head.kind == K::NameType
                && head
                    .child_tokens()
                    .filter(|t| t.kind == K::Con)
                    .last()
                    .is_some_and(|t| {
                        matches!(t.text(text), "Get" | "Post" | "Put" | "Patch" | "Delete")
                    })
        });
    for (i, child) in node.nodes().enumerate() {
        if !(endpoint && i == 1) {
            type_names(child, text, out);
        }
    }
}

/// The cycles of a graph, each node in one at most, with the names of its
/// nodes as `A -> B -> A`.
pub(crate) fn cycles<'a>(
    edges: &[Vec<usize>],
    name: &dyn Fn(usize) -> &'a str,
) -> Vec<(Vec<usize>, String)> {
    let mut found = Vec::new();
    let mut seen = vec![false; edges.len()];
    for start in 0..edges.len() {
        if seen[start] {
            continue;
        }
        if let Some(cycle) = shortest_cycle(start, edges) {
            let mut chain = String::new();
            for &i in &cycle {
                seen[i] = true;
                chain.push_str(name(i));
                chain.push_str(" -> ");
            }
            chain.push_str(name(start));
            found.push((cycle, chain));
        }
    }
    found
}

/// Nodes of the shortest path `start -> … -> start`, beginning with `start`.
pub(crate) fn shortest_cycle(start: usize, edges: &[Vec<usize>]) -> Option<Vec<usize>> {
    let mut previous: Vec<Option<usize>> = vec![None; edges.len()];
    let mut queue = VecDeque::from([start]);
    while let Some(node) = queue.pop_front() {
        for &next in &edges[node] {
            if next == start {
                let mut path = vec![node];
                while let Some(p) = previous[*path.last().expect("non-empty")] {
                    path.push(p);
                }
                path.reverse();
                return Some(path);
            }
            if previous[next].is_none() && next != start {
                previous[next] = Some(node);
                queue.push_back(next);
            }
        }
    }
    None
}

include!("module_cycles.rs");
