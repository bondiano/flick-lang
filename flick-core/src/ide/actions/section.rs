//! A section or an application hole written as the explicit function it
//! stands for: `(_2 - _1)` becomes `fun a b -> b - a`, `(10 /)` becomes
//! `fun x -> 10 / x` and `f a _ c` becomes `fun x -> f a x c`. The checker
//! types and lowers each as exactly that function, so the rewrite keeps the
//! program's meaning; it lengthens the code, so it is never applied unasked.

use std::cmp::Reverse;

use super::super::{Ide, tree};
use super::{Action, edit};
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{app_hole, section_arity, section_holes};

impl Ide<'_> {
    /// The innermost section or application with a hole around `offset`,
    /// written as a `fun` with parameters no name in scope has.
    pub(super) fn expand_section(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let at = path.iter().rposition(|n| {
            matches!(n.kind, K::SectionExpr | K::OperatorSection) || app_hole(n).is_some()
        })?;
        let node = path[at];
        let taken: Vec<String> = (self.complete_names(file, offset, None).into_iter())
            .map(|c| c.label)
            .collect();
        let written = node.text(text);
        let (params, body) = match node.kind {
            K::SectionExpr => {
                let holes = section_holes(node, text);
                let names = fresh(&taken, section_arity(&holes));
                let start = node.range().0;
                let mut body = written.clone();
                let mut holes = holes;
                holes.sort_by_key(|&(range, _)| Reverse(range));
                for ((from, to), index) in holes {
                    let name = names.get(index as usize - 1)?;
                    body.replace_range((from - start) as usize..(to - start) as usize, name);
                }
                // a tuple section returns its tuple, parentheses and all
                if !node.has_token(K::Comma) {
                    let inner = body.strip_prefix('(').and_then(|b| b.strip_suffix(')'));
                    body = inner.unwrap_or(&body).trim().to_owned();
                }
                (names, body)
            }
            K::OperatorSection => {
                let op = node.child_tokens().find(|t| t.kind.is_section_op())?;
                let op = op.text(text);
                match node.nodes().next() {
                    None => {
                        let names = fresh(&taken, 2);
                        let body = format!("{} {op} {}", names[0], names[1]);
                        (names, body)
                    }
                    Some(operand) => {
                        let names = fresh(&taken, 1);
                        let value = grouped(operand, text);
                        let left = operand.range().0 < op_start(node);
                        let body = if left {
                            format!("{value} {op} {}", names[0])
                        } else {
                            format!("{} {op} {value}", names[0])
                        };
                        (names, body)
                    }
                }
            }
            _ => {
                let hole = app_hole(node)?;
                let names = fresh(&taken, 1);
                let start = node.range().0;
                let mut body = written.clone();
                let (from, to) = hole.range();
                body.replace_range((from - start) as usize..(to - start) as usize, &names[0]);
                (names, body)
            }
        };
        let function = format!("fun {} -> {body}", params.join(" "));
        // a section's parentheses stay; an application gets some unless it
        // has them already
        let grouped = node.kind == K::AppExpr
            && path
                .get(at.wrapping_sub(1))
                .is_some_and(|p| p.kind == K::ParenExpr);
        let replacement = if grouped {
            function
        } else {
            format!("({function})")
        };
        let (start, end) = node.range();
        Some(Action {
            title: format!("write `{written}` as a function"),
            kind: "refactor.rewrite",
            edits: vec![edit(file, start, end, &replacement)],
        })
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

/// Where the operator of `section` starts.
fn op_start(section: &Node) -> u32 {
    section
        .child_tokens()
        .find(|t| t.kind.is_section_op())
        .map_or(0, |t| t.start)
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
