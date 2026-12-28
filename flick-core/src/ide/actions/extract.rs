//! "Extract a variable" from a selected expression, and "inline" a local
//! `let` into its uses.

use super::super::{Ide, Symbol, tree};
use super::{Action, edit, indent_at, lexical, line_start, starts_line};
use crate::project::Analyzed;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

/// Expressions that need no parentheses wherever they go.
pub(super) const ATOMIC: [K; 9] = [
    K::Literal,
    K::NameExpr,
    K::ParenExpr,
    K::TupleExpr,
    K::UnitExpr,
    K::ListExpr,
    K::RecordExpr,
    K::FieldExpr,
    K::IndexExpr,
];

/// Expressions worth a name of their own.
const EXTRACTABLE: [K; 7] = [
    K::AppExpr,
    K::BinExpr,
    K::PrefixExpr,
    K::FieldExpr,
    K::IndexExpr,
    K::TupleExpr,
    K::ListExpr,
];

impl Ide<'_> {
    pub(super) fn extract(&self, file: FileId, start: u32, end: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let selected = &text[start as usize..end as usize];
        let start = start + super::to_u32(selected.len() - selected.trim_start().len());
        let end = end - super::to_u32(selected.len() - selected.trim_end().len());
        if start >= end {
            return None;
        }
        let node = tree::find(&m.tree, (start, end))?;
        let mut node = node;
        while let Some(inner) = node.nodes().find(|n| n.range() == (start, end)) {
            node = inner;
        }
        // moved before its statement, a read of a variable or effectful call could reorder
        if !EXTRACTABLE.contains(&node.kind) || self.unsafe_to_move(file, node) {
            return None;
        }
        // the statement of the innermost block around it, on a line of its own
        let path = tree::path_to(&m.tree, start);
        if path.iter().any(|n| {
            n.kind == K::WhileExpr
                && n.nodes().next().is_some_and(|c| {
                    let (a, b) = c.range();
                    a <= start && end <= b
                })
        }) {
            return None;
        }
        let b = path
            .iter()
            .rposition(|n| n.kind == K::Block && n.range().0 <= start)?;
        let block = path[b];
        let statement = *path.get(b + 1)?;
        if path[b + 1..].iter().any(|n| n.kind == K::Guard)
            || statement.range() == node.range()
            || !starts_line(text, statement.range().0)
            || lexical::captures_at_sites(self, m, node, &[statement.range().0], text)
        {
            return None;
        }
        let taken = lexical::taken_extract_names(self, m, block, statement, start, text);
        let name = lexical::pick_fresh_name("value", &taken);
        // `(e)` becomes the name, not `(name)`
        let (start, end) = match path
            .iter()
            .rev()
            .find(|n| n.kind == K::ParenExpr && n.range().0 < start)
        {
            Some(paren) if paren.nodes().map(Node::range).eq([node.range()]) => paren.range(),
            _ => (start, end),
        };
        let at = statement.range().0;
        let indent = indent_at(text, at);
        Some(Action {
            title: format!("extract `{name}`"),
            kind: "refactor.extract",
            edits: vec![
                edit(
                    file,
                    at,
                    at,
                    format!("let {name} = {}\n{indent}", node.text(text)),
                ),
                edit(file, start, end, name),
            ],
        })
    }

    pub(super) fn inline(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let (symbol, _) = self.symbol_at(file, offset)?;
        let Symbol::Local {
            binder, ref name, ..
        } = symbol
        else {
            return None;
        };
        let path = tree::path_to(&m.tree, binder.0);
        let d = path.iter().rposition(|n| n.kind == K::LetDecl)?;
        let decl = path[d];
        if d == 0 || path[d - 1].kind != K::Block || !starts_line(text, decl.range().0) {
            return None;
        }
        let block = path[d - 1];
        let pattern = decl.nodes().find(|n| n.kind == K::VarPat)?;
        if pattern.range() != binder
            || decl.nodes().any(|n| n.kind == K::Params)
            || decl.has_token(K::MutKw)
            || decl.has_token(K::ElseKw)
            || decl.has_token(K::LazyKw)
            || m.typing.recursive_lets.contains(&decl.range())
            || self.has_error_in(file, decl.range())
        {
            return None;
        }
        let value = only_expression(decl.nodes().find(|n| n.kind == K::Block)?)?;
        // Moving an effectful/stateful initializer or exit can change program behavior.
        if self.unsafe_to_move(file, value) {
            return None;
        }
        let shown = value.text(text);
        if shown.contains('\n') {
            return None;
        }
        let uses: Vec<(u32, u32)> = self
            .references(&symbol)
            .into_iter()
            .map(|(_, r)| r)
            .filter(|r| *r != binder)
            .collect();
        let (decl_start, decl_end) = decl.range();
        let use_starts: Vec<u32> = uses.iter().map(|&(s, _)| s).collect();
        if uses.is_empty()
            || uses.iter().any(|&(s, e)| decl_start <= s && e <= decl_end)
            || lexical::captures_at_sites(self, m, value, &use_starts, text)
        {
            return None;
        }
        if !is_trivial_pure_value(value) {
            let [use_range] = uses.as_slice() else {
                return None;
            };
            if !preserves_immediate_eval(m, block, decl, *use_range) {
                return None;
            }
        }
        let replacement = if ATOMIC.contains(&value.kind) {
            shown
        } else {
            format!("({shown})")
        };
        let start = line_start(text, decl.range().0);
        let line_end = text[decl.range().1 as usize..]
            .find('\n')
            .map_or(text.len(), |i| decl.range().1 as usize + i + 1);
        let mut edits = vec![edit(file, start, super::to_u32(line_end), "")];
        edits.extend(
            uses.iter()
                .map(|&(s, e)| edit(file, s, e, replacement.clone())),
        );
        Some(Action {
            title: format!("inline `{name}`"),
            kind: "refactor.inline",
            edits,
        })
    }
}

impl Ide<'_> {
    /// Moving an effectful/stateful call, mutable read, or control-flow form
    /// can change the point or result of evaluation.
    pub(super) fn unsafe_to_move(&self, file: FileId, node: &Node) -> bool {
        let Some(m) = self.module(file) else {
            return true;
        };
        let (start, end) = node.range();
        if self.has_error_in(file, (start, end)) {
            return true;
        }
        if m.typing
            .mutable_reads
            .iter()
            .any(|&(s, e)| start <= s && e <= end)
        {
            return true;
        }
        let mut deferred = Vec::new();
        collect_deferred(node, &mut deferred);
        let eager_call = |&(s, e): &(u32, u32)| {
            start <= s && e <= end && !deferred.iter().any(|&(ds, de)| ds <= s && e <= de)
        };
        if m.typing.runtime.iter().any(eager_call) || m.typing.sync.iter().any(eager_call) {
            return true;
        }
        self.has_unsafe_cst(file, m, node, false)
    }

    fn has_unsafe_cst(&self, file: FileId, m: &Analyzed, node: &Node, in_deferred: bool) -> bool {
        if node.kind == K::AssignStmt || self.reads_mut_local(file, m, node) {
            return true;
        }
        if !in_deferred && is_eager_effect_or_control(node) {
            return true;
        }
        let child_deferred =
            in_deferred || matches!(node.kind, K::FunExpr | K::ClauseFunExpr | K::TaskExpr);
        node.nodes()
            .any(|n| self.has_unsafe_cst(file, m, n, child_deferred))
    }

    fn reads_mut_local(&self, file: FileId, m: &Analyzed, node: &Node) -> bool {
        if node.kind == K::NameExpr
            && let Some((Symbol::Local { binder, .. }, _)) = self.symbol_at(file, node.range().0)
            && let Some(decl) =
                (tree::path_to(&m.tree, binder.0).into_iter().rev()).find(|n| n.kind == K::LetDecl)
        {
            decl.has_token(K::MutKw)
        } else {
            false
        }
    }
}

/// CST forms whose eager evaluation can mutate state, perform effects, exit
/// early, allocate memoized state, or diverge.
fn is_eager_effect_or_control(node: &Node) -> bool {
    matches!(
        node.kind,
        K::AssignStmt
            | K::BreakExpr
            | K::ContinueExpr
            | K::DeferStmt
            | K::QuestionExpr
            | K::TodoExpr
            | K::LazyExpr
            | K::MutExpr | K::ScopeExpr
            | K::ProvideExpr
            | K::TryExpr
            | K::CatchExpr
            | K::ResultExpr
            | K::DoExpr
            | K::LoopExpr
            | K::WhileExpr
            | K::ForExpr
            // a call that runs the rest of its block, any number of times
            | K::UseStmt
    ) || (node.kind == K::PrefixExpr && (node.has_token(K::AwaitKw) || node.has_token(K::EchoKw)))
}

/// Ranges of deferred value constructors (`fun`, `task`) whose bodies do not
/// run when the expression itself is evaluated.
fn collect_deferred(node: &Node, out: &mut Vec<(u32, u32)>) {
    if matches!(node.kind, K::FunExpr | K::ClauseFunExpr | K::TaskExpr) {
        out.push(node.range());
        return;
    }
    for child in node.nodes() {
        collect_deferred(child, out);
    }
}

/// Pure, total values that perform no work on evaluation and can safely be
/// duplicated or deferred when free names stay unshadowed.
pub(super) fn is_trivial_pure_value(node: &Node) -> bool {
    match node.kind {
        K::Literal
        | K::UnitExpr
        | K::NameExpr
        | K::AccessorExpr
        | K::FunExpr
        | K::ClauseFunExpr => true,
        K::ParenExpr => {
            let mut inner = node.nodes();
            matches!((inner.next(), inner.next()), (Some(e), None) if is_trivial_pure_value(e))
        }
        _ => false,
    }
}

/// Whether replacing `decl`'s sole use at `use_range` preserves the exact
/// point and count of evaluation: `use_range` sits in the immediately next
/// executable statement, outside deferred/conditional/repeated subexpressions,
/// with no eager effect or control-flow form running before it in that statement.
fn preserves_immediate_eval(
    m: &Analyzed,
    block: &Node,
    decl: &Node,
    use_range: (u32, u32),
) -> bool {
    let mut stmts = block.nodes().filter(|n| n.kind != K::Signature);
    let Some(_) = stmts.find(|n| n.range() == decl.range()) else {
        return false;
    };
    let Some(next_stmt) = stmts.next() else {
        return false;
    };
    let (stmt_start, stmt_end) = next_stmt.range();
    if !(stmt_start <= use_range.0 && use_range.1 <= stmt_end) {
        return false;
    }
    let path = tree::path_to(next_stmt, use_range.0);
    for ancestor in &path {
        if ancestor.range() == use_range {
            continue;
        }
        if m.typing.suspends.contains(&ancestor.range()) {
            return false;
        }
        match ancestor.kind {
            K::FunExpr
            | K::ClauseFunExpr
            | K::TaskExpr
            | K::LazyExpr
            | K::LoopExpr
            | K::WhileExpr
            | K::ForExpr
            | K::MatchArm
            | K::TryExpr
            | K::CatchExpr
            | K::ResultExpr
            | K::MutExpr
            | K::ScopeExpr
            | K::ProvideExpr
            | K::DoExpr
            | K::UseStmt => return false,
            K::IfExpr => {
                let cond = ancestor.nodes().next();
                if !cond.is_some_and(|c| c.range().0 <= use_range.0 && use_range.1 <= c.range().1) {
                    return false;
                }
            }
            K::BinExpr
                if ancestor.has_token(K::AndAnd)
                    || ancestor.has_token(K::OrOr)
                    || ancestor.has_token(K::OrElse) =>
            {
                let lhs = ancestor.nodes().next();
                if !lhs.is_some_and(|l| l.range().0 <= use_range.0 && use_range.1 <= l.range().1) {
                    return false;
                }
            }
            _ => {}
        }
    }
    !has_effect_before(m, next_stmt, use_range.0)
}

/// Whether `stmt` can execute an effect, stateful call, mutable access, or
/// control-flow form strictly before `offset`.
fn has_effect_before(m: &Analyzed, stmt: &Node, offset: u32) -> bool {
    let (start, _) = stmt.range();
    let mut deferred = Vec::new();
    collect_deferred(stmt, &mut deferred);
    let eager_before = |&(s, e): &(u32, u32)| {
        start <= s && e <= offset && !deferred.iter().any(|&(ds, de)| ds <= s && e <= de)
    };
    if m.typing.runtime.iter().any(eager_before)
        || m.typing.sync.iter().any(eager_before)
        || m.typing
            .mutable_reads
            .iter()
            .any(|&(s, e)| start <= s && e <= offset)
    {
        return true;
    }
    has_effect_cst_before(stmt, offset)
}

fn has_effect_cst_before(node: &Node, offset: u32) -> bool {
    let (s, e) = node.range();
    if s >= offset || matches!(node.kind, K::FunExpr | K::ClauseFunExpr | K::TaskExpr) {
        return false;
    }
    if e <= offset && is_eager_effect_or_control(node) {
        return true;
    }
    node.nodes().any(|n| has_effect_cst_before(n, offset))
}

/// The one expression of a block without statements.
fn only_expression(block: &Node) -> Option<&Node> {
    let mut nodes = block.nodes();
    match (nodes.next(), nodes.next()) {
        (Some(e), None) if e.kind != K::LetDecl => Some(e),
        _ => None,
    }
}
