//! Shared extraction of `K::Attribute` CST nodes (`@name args...` and `@ns.name args...`).

use flick_ir::OptimizeMode;

use super::cst::{Node, Token};
use super::kind::SyntaxKind as K;

/// The parsed header of a `K::Attribute` node.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AttrParts<'a> {
    /// The attribute name without `@` (e.g. `"rename"` or `"meta.rename"`).
    pub name: &'a str,
    /// Trimmed argument slice following the name, empty when none.
    pub args: &'a str,
    /// Byte span covering `@name` (including `@` and optional `.segment`).
    pub name_span: (u32, u32),
    /// End byte offset of the name token(s).
    pub name_end: u32,
    /// Whether the name is namespaced (`@pkg.attr`).
    pub namespaced: bool,
}

/// Extracts the name, arguments, and `@name` span from a `K::Attribute` node.
#[must_use]
pub fn attr_parts<'a>(node: &Node, src: &'a str) -> Option<AttrParts<'a>> {
    let mut tokens = node.child_tokens();
    let at = tokens.next().filter(|t| t.kind == K::At)?;
    let first = tokens.next().filter(|t| t.kind == K::Ident)?;
    let (name_end, namespaced) = match (tokens.next(), tokens.next()) {
        (Some(dot), Some(second))
            if dot.kind == K::Dot
                && second.kind == K::Ident
                && dot.start == first.end
                && second.start == dot.end =>
        {
            (second.end, true)
        }
        _ => (first.end, false),
    };
    let name = &src[first.start as usize..name_end as usize];
    let (_, node_end) = node.range();
    let args = src[name_end as usize..node_end as usize].trim();
    Some(AttrParts {
        name,
        args,
        name_span: (at.start, name_end),
        name_end,
        namespaced,
    })
}

/// The argument of an `@inline` attribute: `""` for a bare `@inline`,
/// `"always"` or `"never"`. `None` when `node` is another attribute,
/// `Some(Err(..))` when its arguments are none of these.
#[must_use]
pub fn inline_hint<'a>(node: &Node, src: &'a str) -> Option<Result<&'a str, &'static str>> {
    let parts = attr_parts(node, src)?;
    if parts.namespaced || parts.name != "inline" {
        return None;
    }
    let mut args = node.child_tokens().filter(|t| t.start >= parts.name_end);
    Some(match (args.next(), args.next()) {
        (None, _) => Ok(""),
        (Some(word), None)
            if word.kind == K::Ident && matches!(word.text(src), "always" | "never") =>
        {
            Ok(word.text(src))
        }
        _ => Err("`@inline` takes `always`, `never` or nothing"),
    })
}

/// The role of a same-name implementation marked with `@specialize`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpecializeMode {
    Pure,
    Sync,
}

/// Returns the mode only for a well-formed, unqualified `@specialize` attribute.
#[must_use]
pub fn specialize_mode(node: &Node, src: &str) -> Option<SpecializeMode> {
    let (mode, symbol) = specialization(node, src)?;
    symbol.is_none().then_some(mode)
}

/// A binding-local specialization has one further argument, its host symbol.
pub(super) fn specialization(node: &Node, src: &str) -> Option<(SpecializeMode, Option<Token>)> {
    let parts = attr_parts(node, src)?;
    if parts.namespaced || parts.name != "specialize" {
        return None;
    }
    let mut args = node.child_tokens().filter(|t| t.start >= parts.name_end);
    let word = args.next()?;
    if word.kind != K::Ident {
        return None;
    }
    let mode = match word.text(src) {
        "pure" => SpecializeMode::Pure,
        "sync" => SpecializeMode::Sync,
        _ => return None,
    };
    let symbol = args.next();
    if symbol.is_some_and(|s| s.kind != K::String) || args.next().is_some() {
        return None;
    }
    Some((mode, symbol))
}

/// The single mode of `@optimize(speed)` or `@optimize speed`.
#[must_use]
pub fn optimize_mode(node: &Node, src: &str) -> Option<Result<OptimizeMode, &'static str>> {
    let parts = attr_parts(node, src)?;
    if parts.namespaced || parts.name != "optimize" {
        return None;
    }
    let mut args = node.child_tokens().filter(|t| t.start >= parts.name_end);
    let mut next = || args.next().map(|t| (t.kind, t.text(src)));
    let mode = match (next(), next(), next(), next()) {
        (Some((K::Ident, word)), None, None, None)
        | (Some((K::LParen, _)), Some((K::Ident, word)), Some((K::RParen, _)), None) => {
            OptimizeMode::from_argument(word)
        }
        _ => None,
    };
    Some(mode.ok_or("`@optimize` takes one mode, `speed`, `size` or `none`"))
}

/// The condition of a `@no_alloc` attribute: `None` inside for a bare one,
/// the text after `when` otherwise. `None` when `node` is another attribute,
/// `Some(Err(..))` when something else follows the name.
#[must_use]
pub fn no_alloc<'a>(node: &Node, src: &'a str) -> Option<Result<Option<&'a str>, &'static str>> {
    let parts = attr_parts(node, src)?;
    if parts.namespaced || parts.name != "no_alloc" {
        return None;
    }
    if parts.args.is_empty() {
        return Some(Ok(None));
    }
    let condition = node.nodes().find(|n| n.kind == K::WhenCond).map(|cond| {
        let (start, end) = cond.range();
        src[start as usize..end as usize].trim()
    });
    Some(match condition {
        Some(text) if !text.is_empty() => Ok(Some(text)),
        _ => Err("`@no_alloc` takes nothing or `when` and a condition, as `@no_alloc when wasm`"),
    })
}
