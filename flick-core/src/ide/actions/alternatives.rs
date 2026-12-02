//! Other spellings of a function a user may choose: a section's `_` given
//! its number, a chain of calls of one parameter written as a composition,
//! and a `_` that no parentheses own wrapped in a pair that makes it a
//! section. Each is offered, never applied unasked.

use super::super::{Ide, tree};
use super::{Action, edit};
use crate::diagnostics::codes;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::section_holes;

impl Ide<'_> {
    /// `(_.price * 0.9)` as `(_1.price * 0.9)`: the same function, its one
    /// parameter numbered, so another can be added.
    pub(super) fn number_placeholder(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let section = *path.iter().rev().find(|n| n.kind == K::SectionExpr)?;
        let holes = section_holes(section, text);
        let anonymous: Vec<_> = (holes.iter())
            .filter(|((start, end), _)| &text[*start as usize..*end as usize] == "_")
            .collect();
        let [&((start, end), _)] = anonymous[..] else {
            return None;
        };
        Some(Action {
            title: "number `_` as `_1`".to_owned(),
            kind: "refactor.rewrite",
            edits: vec![edit(file, start, end, "_1")],
        })
    }

    /// `fun x -> f (g x)` or `fun x -> x |> g |> f` as `g >> f`, when each
    /// step is a name applied to names and literals only: making those
    /// steps runs nothing, so the composition calls what the `fun` called.
    pub(super) fn to_composition(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let fun = *path.iter().rev().find(|n| n.kind == K::FunExpr)?;
        let mut params = fun.nodes().filter(|n| n.kind != K::Block);
        let (Some(param), None) = (params.next(), params.next()) else {
            return None;
        };
        let name = param
            .child_tokens()
            .find(|t| t.kind == K::Ident)?
            .text(text);
        let mut body = fun.nodes().find(|n| n.kind == K::Block)?.nodes();
        let (Some(body), None) = (body.next(), body.next()) else {
            return None;
        };
        let written = fun.text(text);
        if param.kind != K::VarPat || written.contains("//") || written.contains("/*") {
            return None;
        }
        let mut steps = Vec::new();
        if !chain(body, name, text, &mut steps) || steps.len() < 2 {
            return None;
        }
        let composition = steps.join(" >> ");
        let (start, end) = fun.range();
        Some(Action {
            title: format!("write as the composition `{composition}`"),
            kind: "refactor.rewrite",
            edits: vec![edit(file, start, end, &composition)],
        })
    }

    /// `f >> g >> h` as `h << g << f` and back: the same function written
    /// from its other end.
    pub(super) fn reverse_composition(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let composes =
            |n: &Node| n.kind == K::BinExpr && (n.has_token(K::GtGt) || n.has_token(K::LtLt));
        // the whole chain: the outermost composition around the cursor
        let at = path.iter().position(|n| composes(n))?;
        let top = path[at];
        let forward = top.has_token(K::GtGt);
        let mut operands = Vec::new();
        flatten(top, forward, text, &mut operands);
        operands.reverse();
        let reversed = operands.join(if forward { " << " } else { " >> " });
        let (start, end) = top.range();
        Some(Action {
            title: format!("write as `{reversed}`"),
            kind: "refactor.rewrite",
            edits: vec![edit(file, start, end, &reversed)],
        })
    }

    /// A part of a section that reads no placeholder, `y + 1` in
    /// `(_1 * (y + 1))`, bound by a `let` before the statement: evaluated
    /// once, when the section is made, instead of at each call. That moves
    /// when it runs, so it is offered only for what moves without a visible
    /// difference, and only on a user's choice.
    pub(super) fn bind_capture(&self, file: FileId, start: u32, end: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let selected = &text[start as usize..end as usize];
        let start = start + super::to_u32(selected.len() - selected.trim_start().len());
        let end = end - super::to_u32(selected.len() - selected.trim_end().len());
        if start >= end {
            return None;
        }
        let mut node = tree::find(&m.tree, (start, end))?;
        while let Some(inner) = node.nodes().find(|n| n.range() == (start, end)) {
            node = inner;
        }
        let path = tree::path_to(&m.tree, start);
        let s = path
            .iter()
            .rposition(|n| matches!(n.kind, K::SectionExpr | K::OperatorSection))?;
        let section = path[s];
        if section.range() == node.range() || reads_hole(node) || self.unsafe_to_move(file, node) {
            return None;
        }
        // the statement around the section, on a line of its own
        let b = path[..s].iter().rposition(|n| n.kind == K::Block)?;
        let statement = *path.get(b + 1)?;
        if !super::starts_line(text, statement.range().0) {
            return None;
        }
        let taken = super::lexical::taken_extract_names(self, m, path[b], statement, start, text);
        let name = super::lexical::pick_fresh_name("captured", &taken);
        let written = node.text(text);
        // `(e)` becomes the name, not `(name)`
        let (from, to) = match path
            .iter()
            .rev()
            .find(|n| n.kind == K::ParenExpr && n.range().0 < start)
        {
            Some(paren) if paren.nodes().map(Node::range).eq([node.range()]) => paren.range(),
            _ => (start, end),
        };
        let at = statement.range().0;
        let indent = super::indent_at(text, at);
        Some(Action {
            title: format!("evaluate `{written}` once, when the section is made"),
            kind: "refactor.extract",
            edits: vec![
                edit(file, at, at, format!("let {name} = {written}\n{indent}")),
                edit(file, from, to, name),
            ],
        })
    }

    /// A `_` no parentheses own (`FLICK-S018`), with the expression it
    /// stands in wrapped in parentheses: `_ + 1` becomes `(_ + 1)`, a
    /// function of the `_`.
    pub(super) fn wrap_hole(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        // the parser keeps a `_` it rejected as an error node
        let at = (path.iter())
            .rposition(|n| n.kind == K::HoleExpr || n.kind == K::Error && n.text(text) == "_")?;
        let hole = path[at].range();
        let reported = (self.analysis.diagnostics.iter()).any(|d| {
            d.code == codes::S018
                && d.span
                    .is_some_and(|s| s.file == file && s.start <= hole.0 && hole.1 <= s.end)
        });
        if !reported {
            return None;
        }
        // the operations the `_` is an operand of, up to the first that is not one
        let mut top = at;
        while top > 0
            && matches!(
                path[top - 1].kind,
                K::BinExpr | K::AppExpr | K::FieldExpr | K::PrefixExpr
            )
        {
            top -= 1;
        }
        if top == at {
            return None;
        }
        let whole = path[top];
        let (start, end) = whole.range();
        let written = whole.text(text);
        Some(Action {
            title: format!("make `{written}` a function of its `_`: `({written})`"),
            kind: "quickfix",
            edits: vec![edit(file, start, end, format!("({written})"))],
        })
    }
}

/// Whether `node` reads a placeholder or a `_` of the section around it.
fn reads_hole(node: &Node) -> bool {
    matches!(node.kind, K::PlaceholderExpr | K::HoleExpr) || node.nodes().any(reads_hole)
}

/// Whether `node` applies steps to `name`, as `f (g name)` or
/// `name |> g |> f`, pushing each step's text, innermost first.
fn chain(node: &Node, name: &str, text: &str, steps: &mut Vec<String>) -> bool {
    match node.kind {
        K::NameExpr => node.text(text) == name,
        K::ParenExpr => node
            .nodes()
            .next()
            .is_some_and(|n| chain(n, name, text, steps)),
        K::AppExpr => {
            let parts: Vec<&Node> = node.nodes().collect();
            let Some((&last, head)) = parts.split_last() else {
                return false;
            };
            if head.is_empty() || !chain(last, name, text, steps) {
                return false;
            }
            stage(head, name, text, steps)
        }
        K::BinExpr if node.has_token(K::PipeGt) => {
            let parts: Vec<&Node> = node.nodes().collect();
            let [left, right] = parts[..] else {
                return false;
            };
            if !chain(left, name, text, steps) {
                return false;
            }
            let applied: Vec<&Node> = if right.kind == K::AppExpr {
                right.nodes().collect()
            } else {
                vec![right]
            };
            stage(&applied, name, text, steps)
        }
        _ => false,
    }
}

/// Pushes the step `parts`, a callee and its arguments, when making it runs
/// nothing and it does not read `name`.
fn stage(parts: &[&Node], name: &str, text: &str, steps: &mut Vec<String>) -> bool {
    let atom = |n: &Node| {
        matches!(
            n.kind,
            K::NameExpr | K::Literal | K::FieldExpr | K::AccessorExpr
        ) && !n
            .text(text)
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .any(|w| w == name)
    };
    if parts.is_empty() || !parts.iter().all(|n| atom(n)) {
        return false;
    }
    let (start, end) = (parts[0].range().0, parts[parts.len() - 1].range().1);
    steps.push(text[start as usize..end as usize].to_owned());
    true
}

/// The operands of the composition chain `node`, `>>` when `forward`, in
/// the order written.
fn flatten(node: &Node, forward: bool, text: &str, out: &mut Vec<String>) {
    let op = if forward { K::GtGt } else { K::LtLt };
    if node.kind == K::BinExpr && node.has_token(op) {
        for part in node.nodes() {
            flatten(part, forward, text, out);
        }
    } else {
        out.push(node.text(text));
    }
}
