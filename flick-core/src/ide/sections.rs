//! Sections and application holes in the editor: the function each stands
//! for, the owner of a placeholder and its other uses. A placeholder is a
//! parameter of its innermost owner, as the checker reads it
//! (`types/sections.rs`), so a nested section's `_1` is another parameter.

use std::cmp::Reverse;

use super::{Ide, tree};
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{app_hole, section_arity, section_holes};

/// A placeholder or hole and its owner.
pub(super) struct Owned<'t> {
    /// The section, operator section or application that owns it.
    pub owner: &'t Node,
    /// The hole's own range and its parameter, counted from 1.
    pub hole: ((u32, u32), u32),
    /// Every hole of the owner, each with its parameter.
    pub holes: Vec<((u32, u32), u32)>,
}

impl Ide<'_> {
    /// The placeholder or `_` at `offset` and the section or application
    /// that owns it.
    pub(super) fn hole_at<'t>(
        &self,
        path: &[&'t Node],
        file: FileId,
        offset: u32,
    ) -> Option<Owned<'t>> {
        let text = self.text(file);
        let at = path
            .iter()
            .rposition(|n| matches!(n.kind, K::PlaceholderExpr | K::HoleExpr))?;
        let range = path[at].range();
        if !(range.0 <= offset && offset <= range.1) {
            return None;
        }
        path[..at].iter().rev().find_map(|&owner| {
            let holes = match owner.kind {
                K::SectionExpr => section_holes(owner, text),
                _ if app_hole(owner).is_some_and(|h| h.range() == range) => vec![(range, 1)],
                _ => return None,
            };
            let &hole = holes.iter().find(|(r, _)| *r == range)?;
            Some(Owned { owner, hole, holes })
        })
    }

    /// The ranges of the parameter the placeholder at `offset` is, in its
    /// owner; a nested owner's placeholders are its own.
    pub fn placeholder_uses(&self, file: FileId, offset: u32) -> Option<Vec<(u32, u32)>> {
        let m = self.module(file)?;
        let path = tree::path_to(&m.tree, offset);
        let owned = self.hole_at(&path, file, offset)?;
        Some(
            (owned.holes.iter())
                .filter(|(_, i)| *i == owned.hole.1)
                .map(|&(r, _)| r)
                .collect(),
        )
    }

    /// Markdown for the placeholder at `offset`: its type, which parameter
    /// of its owner it is, the owner's type and the `fun` it stands for.
    pub(super) fn placeholder_hover(
        &self,
        file: FileId,
        offset: u32,
    ) -> Option<(String, (u32, u32))> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let owned = self.hole_at(&path, file, offset)?;
        let (range, index) = owned.hole;
        let written = &text[range.0 as usize..range.1 as usize];
        let (at, ty) = tree::innermost(m.typing.types.iter(), range.0)?;
        let taken: Vec<String> = (self.complete_names(file, offset, None).into_iter())
            .map(|c| c.label)
            .collect();
        let (params, body) = explicit(owned.owner, text, &taken)?;
        let section = owned.owner.text(text);
        let whole = (m.typing.types.get(&owned.owner.range())).map_or_else(String::new, |t| {
            format!(" : {}", m.typing.shown(owned.owner.range(), t))
        });
        let arity = params.len();
        let of = if arity == 1 {
            "the parameter".to_owned()
        } else {
            format!("parameter {index} of {arity}")
        };
        Some((
            format!(
                "```flick\n{written} : {}\n```\n\n{of} of\n\n```flick\n{section}{whole}\n// fun {} -> {body}\n```",
                m.typing.shown(at, ty),
                params.join(" "),
            ),
            range,
        ))
    }
}

/// The parameters and body of the `fun` that `node`, a section, an operator
/// section or an application with a hole, stands for: parameters `taken`
/// holds none of, `x` for one, else `a`, `b`, … in order.
pub(super) fn explicit(node: &Node, text: &str, taken: &[String]) -> Option<(Vec<String>, String)> {
    let written = node.text(text);
    let start = node.range().0;
    // `written` with each hole in `holes` replaced by its parameter's name
    let substituted = |mut holes: Vec<((u32, u32), u32)>, names: &[String]| {
        let mut body = written.clone();
        holes.sort_by_key(|&(range, _)| Reverse(range));
        for ((from, to), index) in holes {
            let name = names.get(index as usize - 1)?;
            body.replace_range((from - start) as usize..(to - start) as usize, name);
        }
        Some(body)
    };
    match node.kind {
        K::SectionExpr => {
            let holes = section_holes(node, text);
            let names = fresh(taken, section_arity(&holes));
            let mut body = substituted(holes, &names)?;
            // a tuple section returns its tuple, parentheses and all
            if !node.has_token(K::Comma) {
                let inner = body.strip_prefix('(').and_then(|b| b.strip_suffix(')'));
                body = inner.unwrap_or(&body).trim().to_owned();
            }
            Some((names, body))
        }
        K::OperatorSection => {
            let op = node.child_tokens().find(|t| t.kind.is_section_op())?;
            let (at, op) = (op.start, op.text(text));
            Some(match node.nodes().next() {
                None => {
                    let names = fresh(taken, 2);
                    let body = format!("{} {op} {}", names[0], names[1]);
                    (names, body)
                }
                Some(operand) => {
                    let names = fresh(taken, 1);
                    let value = grouped(operand, text);
                    let body = if operand.range().0 < at {
                        format!("{value} {op} {}", names[0])
                    } else {
                        format!("{} {op} {value}", names[0])
                    };
                    (names, body)
                }
            })
        }
        _ => {
            let hole = app_hole(node)?;
            let names = fresh(taken, 1);
            let body = substituted(vec![(hole.range(), 1)], &names)?;
            Some((names, body))
        }
    }
}

/// `count` parameter names `taken` does not hold: `x` for one, else `a`,
/// `b`, … in order, each with a number after it once the letters are used.
fn fresh(taken: &[String], count: usize) -> Vec<String> {
    let letters: Vec<char> = if count == 1 {
        vec!['x']
    } else {
        ('a'..='z').collect()
    };
    (0..)
        .flat_map(|n| {
            letters.iter().map(move |c| {
                if n == 0 {
                    c.to_string()
                } else {
                    format!("{c}{n}")
                }
            })
        })
        .filter(|name| !taken.contains(name))
        .take(count)
        .collect()
}

/// `operand`'s text, in parentheses when it is itself an operation, so the
/// operator of the section still takes all of it.
fn grouped(operand: &Node, text: &str) -> String {
    let value = operand.text(text);
    if operand.kind == K::BinExpr {
        format!("({value})")
    } else {
        value
    }
}
