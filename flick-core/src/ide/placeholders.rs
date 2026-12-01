//! Migrating names spelled `_1`, `_2`, … from before they became numbered
//! placeholders. Every such token gets one fresh name per spelling, so the
//! substituted project binds exactly as the legacy one did. Legacy input is
//! what that binding proves: a token that is a name position, or an
//! expression the substituted name resolves in, was a name; a free one in an
//! expression is a modern placeholder and keeps its spelling. An owner that
//! mixes both is ambiguous and is reported, never rewritten.

use std::collections::HashSet;

use super::{Ide, Symbol};
use crate::iface::Entity;
use crate::source::FileId;
use crate::syntax::cst::{Element, Node};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::placeholder_digits;
use crate::syntax::{lexer, parse};

/// One `_digits` token of a source, before and after the substitution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Spot {
    pub original: (u32, u32),
    pub renamed: (u32, u32),
    pub old: String,
    pub new: String,
    /// Whether the token is an expression, where it may be a placeholder.
    expression: bool,
    /// The innermost parentheses around an expression token: the owner a
    /// placeholder would have.
    owner: Option<(u32, u32)>,
}

/// A source with every `_digits` token replaced by its fresh name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Substituted {
    pub text: String,
    pub spots: Vec<Spot>,
}

/// What happens to one spot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Decision {
    /// A private legacy name: renamed.
    Rename,
    /// A free expression token: a modern placeholder, kept.
    Placeholder,
    /// A legacy name the module exposes: renaming it changes the API, so it
    /// is reported for explicit coordination instead.
    Public,
    /// An owner mixing legacy names and placeholders.
    Ambiguous,
}

/// A prefix such that `{prefix}_{digits}` names nothing in `texts`.
pub fn fresh_prefix<'a>(texts: impl IntoIterator<Item = &'a str>) -> String {
    let mut names = HashSet::new();
    for text in texts {
        let (tokens, _) = lexer::lex(text, FileId::default());
        names.extend(
            tokens
                .iter()
                .filter(|t| t.kind == K::Ident)
                .map(|t| &text[t.start as usize..t.end as usize]),
        );
    }
    // each name rules out at most one prefix, so one of these is free
    (1..=names.len() + 1)
        .map(|n| {
            if n == 1 {
                "legacy".to_owned()
            } else {
                format!("legacy{n}")
            }
        })
        .find(|prefix| {
            !names.iter().any(|name| {
                name.strip_prefix(prefix.as_str())
                    .is_some_and(|rest| rest.starts_with('_'))
            })
        })
        .expect("some prefix is free")
}

/// `text` with each `_digits` token replaced by `{prefix}_{digits}`. The
/// substituted text parses as the legacy one did, so the positions come
/// from its tree.
pub fn substitute(text: &str, prefix: &str) -> Substituted {
    let (tokens, _) = lexer::lex(text, FileId::default());
    let mut out = String::with_capacity(text.len());
    let mut spots = Vec::new();
    let mut at = 0;
    for token in tokens.iter().filter(|t| t.kind == K::Placeholder) {
        let (start, end) = (token.start as usize, token.end as usize);
        let old = &text[start..end];
        let digits = placeholder_digits(old).expect("a placeholder token");
        let new = format!("{prefix}_{digits}");
        out.push_str(&text[at..start]);
        let renamed_start = offset(out.len());
        out.push_str(&new);
        spots.push(Spot {
            original: (token.start, token.end),
            renamed: (renamed_start, offset(out.len())),
            old: old.to_owned(),
            new,
            expression: false,
            owner: None,
        });
        at = end;
    }
    out.push_str(&text[at..]);
    if !spots.is_empty() {
        let parsed = parse(&out, FileId::default());
        locate(&parsed.tree, None, &mut spots);
    }
    Substituted { text: out, spots }
}

fn offset(n: usize) -> u32 {
    u32::try_from(n).expect("source offsets fit in u32")
}

/// Marks the spots that are a name expression under `node`, with the
/// innermost parentheses around them.
fn locate(node: &Node, owner: Option<(u32, u32)>, spots: &mut [Spot]) {
    let owner = if node.kind == K::ParenExpr {
        Some(node.range())
    } else {
        owner
    };
    for child in &node.children {
        match child {
            Element::Node(n) => locate(n, owner, spots),
            Element::Token(t) if node.kind == K::NameExpr && t.kind == K::Ident => {
                if let Ok(i) = spots.binary_search_by_key(&t.start, |s| s.renamed.0) {
                    spots[i].expression = true;
                    spots[i].owner = owner;
                }
            }
            Element::Token(_) => {}
        }
    }
}

impl Ide<'_> {
    /// The decision for each spot of `file`, an analyzed file whose text is
    /// the substitution the spots describe.
    pub fn placeholder_decisions(&self, file: FileId, spots: &[Spot]) -> Vec<Decision> {
        let symbols: Vec<Option<Symbol>> = spots
            .iter()
            .map(|s| self.symbol_at(file, s.renamed.0).map(|(symbol, _)| symbol))
            .collect();
        let public: Vec<&Symbol> = symbols
            .iter()
            .flatten()
            .filter(|symbol| self.exposes(symbol))
            .collect();
        let mut decisions: Vec<Decision> = spots
            .iter()
            .zip(&symbols)
            .map(|(spot, symbol)| match symbol {
                Some(symbol) if public.contains(&symbol) => Decision::Public,
                None if spot.expression => Decision::Placeholder,
                _ => Decision::Rename,
            })
            .collect();
        // an owner mixing a legacy name and a placeholder is ambiguous, judged
        // on the resolved decisions, not the ones already marked
        let resolved = decisions.clone();
        for (i, spot) in spots.iter().enumerate() {
            let Some(owner) = spot.owner else { continue };
            let placeholder = resolved[i] == Decision::Placeholder;
            let mixed = spots.iter().zip(&resolved).any(|(s, &other)| {
                s.owner == Some(owner) && (other == Decision::Placeholder) != placeholder
            });
            if mixed {
                decisions[i] = Decision::Ambiguous;
            }
        }
        decisions
    }

    /// Whether the module declaring `symbol` exposes it, or the record it
    /// is a field of.
    fn exposes(&self, symbol: &Symbol) -> bool {
        let (module, name) = match symbol {
            Symbol::Entity(Entity { module, name, .. }) => (module, name),
            Symbol::Field { module, record, .. } => (module, record),
            _ => return false,
        };
        let Some(m) = self.analysis.module(module) else {
            return false;
        };
        let text = &self.sources.get(m.file).text;
        // `exposing (..)` exposes everything; `Shape(..)` only that type's constructors
        m.tree
            .nodes()
            .filter(|n| n.kind == K::ModuleHeader)
            .flat_map(|h| h.nodes().filter(|n| n.kind == K::Exposing))
            .any(|exposing| {
                exposing.has_token(K::DotDot)
                    || exposing.nodes().any(|item| {
                        item.child_tokens()
                            .find(|t| matches!(t.kind, K::Ident | K::Con))
                            .is_some_and(|t| t.text(text) == name)
                    })
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn substitution_renames_each_spelling_consistently() {
        let text = "let f _1 = _1 + g _1_value\nlet h = (_2 - x)\n";
        let s = substitute(text, "legacy");
        assert_eq!(
            s.text,
            "let f legacy_1 = legacy_1 + g _1_value\nlet h = (legacy_2 - x)\n"
        );
        let olds: Vec<_> = s
            .spots
            .iter()
            .map(|s| (s.old.as_str(), s.expression))
            .collect();
        assert_eq!(olds, [("_1", false), ("_1", true), ("_2", true)]);
        let (from, to) = s.spots[2].owner.expect("parenthesized");
        assert_eq!(&s.text[from as usize..to as usize], "(legacy_2 - x)");
        assert_eq!(s.spots[1].owner, None);
        assert!(
            substitute("let _1_value = value_1 _ _x1", "legacy")
                .spots
                .is_empty()
        );
        for spot in &s.spots {
            assert_eq!(
                &s.text[spot.renamed.0 as usize..spot.renamed.1 as usize],
                spot.new
            );
            assert_eq!(
                &text[spot.original.0 as usize..spot.original.1 as usize],
                spot.old
            );
        }
    }

    #[test]
    fn the_prefix_avoids_every_name() {
        assert_eq!(fresh_prefix(["let x = 1"]), "legacy");
        assert_eq!(
            fresh_prefix(["let legacy_1 = 1", "let y = legacy2_x"]),
            "legacy3"
        );
        assert_eq!(fresh_prefix(["let legacyx = 1"]), "legacy");
    }
}
