//! Eligibility and text formatting for anonymous and manual expression
//! sections shared by `FLICK-T097` and editor refactors.

use std::fmt::Write as _;

use super::super::super::sugar_lints::unparen;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

/// What may not stand between a section's parentheses and its hole: an owner
/// of holes of its own, or a barrier.
fn owns_holes(kind: K) -> bool {
    matches!(
        kind,
        K::ParenExpr
            | K::TupleExpr
            | K::SectionExpr
            | K::OperatorSection
            | K::FunExpr
            | K::ClauseFunExpr
            | K::LetDecl
            | K::TaskExpr
            | K::LazyExpr
            | K::ScopeExpr
            | K::ProvideExpr
            | K::PluginExpr
    )
}

/// Whether `node` or any descendant is control flow, a record spread, or
/// multi-field record construction — forms that keep named parameters instead
/// of being coerced into a section by `FLICK-T097`.
pub(crate) fn has_excluded_construct(node: &Node) -> bool {
    let excluded = matches!(
        node.kind,
        K::IfExpr
            | K::MatchExpr
            | K::TryExpr
            | K::CatchExpr
            | K::ResultExpr
            | K::LoopExpr
            | K::WhileExpr
            | K::ForExpr
            | K::DoExpr
            | K::MutExpr
            | K::RecordSpread
    ) || (node.kind == K::RecordExpr
        && node.nodes().filter(|n| n.kind == K::RecordField).count() > 1);
    excluded || node.nodes().any(has_excluded_construct)
}

/// Whether `body` is a nested compound binary/prefix expression over the
/// parameter at `use_range` (such as `x * 2 + 1`, `x > 0 && flag`,
/// `not x && flag`, or `a && b || x`).
pub(crate) fn is_compound_expr(body: &Node, use_range: (u32, u32)) -> bool {
    fn path_to<'n>(node: &'n Node, range: (u32, u32), out: &mut Vec<&'n Node>) -> bool {
        out.push(node);
        if node.range() == range {
            return true;
        }
        for child in node.nodes() {
            let (s, e) = child.range();
            if s <= range.0 && range.1 <= e && path_to(child, range, out) {
                return true;
            }
        }
        out.pop();
        false
    }
    let mut path = Vec::new();
    if !path_to(body, use_range, &mut path) {
        return false;
    }
    let op_count = path
        .iter()
        .filter(|n| matches!(n.kind, K::BinExpr | K::PrefixExpr))
        .count();
    if op_count > 1 {
        return true;
    }
    path.iter()
        .any(|n| n.kind == K::BinExpr && n.nodes().any(|child| unparen(child).kind == K::BinExpr))
}

/// Whether a single-use body is simple enough for `FLICK-T097` to enforce an
/// anonymous section.
pub(crate) fn simple_anonymous_body(body: &Node, use_range: (u32, u32)) -> bool {
    !has_excluded_construct(body) && !is_compound_expr(body, use_range)
}

/// Whether the use at `range` would be a hole of parentheses around `body`:
/// nothing between owns it, and an `_` is no application argument.
pub(crate) fn placeable(body: &Node, range: (u32, u32), anonymous: bool) -> bool {
    fn path<'n>(node: &'n Node, range: (u32, u32), out: &mut Vec<(&'n Node, usize)>) -> bool {
        for (i, child) in node.nodes().enumerate() {
            let (s, e) = child.range();
            if s <= range.0 && range.1 <= e {
                out.push((node, i));
                return child.range() == range || path(child, range, out);
            }
        }
        false
    }
    let mut steps = Vec::new();
    if body.range() != range && !path(body, range, &mut steps) {
        return false;
    }
    let inner = steps.iter().skip(1).all(|(n, _)| !owns_holes(n.kind));
    let root = body.range() == range || !owns_holes(body.kind) || body.kind == K::TupleExpr;
    let argument = steps
        .last()
        .is_some_and(|(n, i)| n.kind == K::AppExpr && *i > 0);
    inner && root && !(anonymous && argument)
}

/// `body` as a section: each use of parameter `i` written `_i`, or `_`.
pub(crate) fn section_text(
    text: &str,
    body: &Node,
    param_uses: &[Vec<(u32, u32)>],
    anonymous: bool,
) -> String {
    let (start, end) = body.range();
    let mut uses: Vec<((u32, u32), usize)> = (param_uses.iter().enumerate())
        .flat_map(|(i, u)| u.iter().map(move |&r| (r, i + 1)))
        .collect();
    uses.sort_unstable();
    let mut out = String::new();
    let mut at = start as usize;
    for ((s, e), i) in uses {
        out.push_str(&text[at..s as usize]);
        if anonymous {
            out.push('_');
        } else {
            let _ = write!(out, "_{i}");
        }
        at = e as usize;
    }
    out.push_str(&text[at..end as usize]);
    if body.kind == K::TupleExpr {
        out
    } else {
        format!("({out})")
    }
}
