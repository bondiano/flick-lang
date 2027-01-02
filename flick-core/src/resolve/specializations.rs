//! A specialization implements a value declared elsewhere in the module.
//! Keep the original binder and signature spans for diagnostics, while
//! excluding both from the set of names visible to Flick programs.

use crate::syntax::attr::{SpecializeMode, specialize_mode};
use crate::syntax::cst::{Node, Token, foreign_specializations, foreign_words};
use crate::syntax::kind::SyntaxKind as K;

pub(crate) struct Variant<'a> {
    pub attribute: &'a Node,
    pub mode: SpecializeMode,
    pub signature: Option<Token>,
    pub binder: Token,
    /// The implementation's source location. An alternate host symbol
    /// occupies only its metadata line within the original declaration.
    pub decl: &'a Node,
}

pub(crate) fn variants<'a>(tree: &'a Node, text: &'a str) -> Vec<Variant<'a>> {
    let mut variants = Vec::new();
    if text.contains("specialize") {
        collect(tree, text, &mut variants);
    }
    variants
}

fn collect<'a>(node: &'a Node, text: &'a str, variants: &mut Vec<Variant<'a>>) {
    let mut pending = Vec::new();
    let mut signature = None;
    for child in node.nodes() {
        if matches!(child.kind, K::ForeignDecl | K::ForeignEntry)
            && let Some(binder) = foreign_words(child).1
        {
            variants.extend(
                foreign_specializations(child, text).map(|(attribute, mode, _)| Variant {
                    attribute,
                    mode,
                    signature: None,
                    binder,
                    decl: attribute,
                }),
            );
        }
        match child.kind {
            K::Attribute => {
                if let Some(mode) = specialize_mode(child, text) {
                    pending.push((child, mode));
                }
                continue;
            }
            K::Signature => {
                signature = child.child_tokens().find(|t| t.kind == K::Ident);
                continue;
            }
            K::ForeignGroup => {
                for members in child.nodes().filter(|n| n.kind == K::Members) {
                    collect(members, text, variants);
                }
            }
            _ if !pending.is_empty() => {
                let binder = match child.kind {
                    K::LetDecl => child
                        .nodes()
                        .next()
                        .filter(|n| n.kind == K::VarPat)
                        .and_then(|n| n.child_tokens().find(|t| t.kind == K::Ident)),
                    K::ForeignDecl | K::ForeignEntry => foreign_words(child).1,
                    _ => None,
                };
                if child.kind == K::ForeignEntry {
                    signature = binder;
                }
                if let Some(binder) = binder
                    && signature.is_none_or(|s| s.text(text) == binder.text(text))
                {
                    variants.extend(pending.drain(..).map(|(attribute, mode)| Variant {
                        attribute,
                        mode,
                        signature,
                        binder,
                        decl: child,
                    }));
                }
            }
            _ => {}
        }
        pending.clear();
        signature = None;
    }
}

/// Preserve the established linker names where available. A source-level
/// function with that spelling always keeps its own name.
pub(crate) fn fresh_name(
    owner: &str,
    mode: SpecializeMode,
    taken: impl Fn(&str) -> bool,
) -> String {
    let suffix = match mode {
        SpecializeMode::Pure => "pure",
        SpecializeMode::Sync => "sync",
    };
    let base = format!("{owner}_{suffix}");
    if !taken(&base) {
        return base;
    }
    let mut index = 1;
    loop {
        let candidate = format!("{base}__{index}");
        if !taken(&candidate) {
            return candidate;
        }
        index += 1;
    }
}
