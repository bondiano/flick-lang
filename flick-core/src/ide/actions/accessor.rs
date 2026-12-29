//! Field paths and record projections rewritten to and from explicit functions.

use super::super::{Ide, tree};
use super::function_clauses::only_child;
use super::orelse::has_comment;
use super::{Action, edit};
use crate::diagnostics::{Severity, codes};
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

impl Ide<'_> {
    /// Shorten a function reading a path or selecting fields of its sole parameter.
    pub(super) fn to_accessor(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let at = path.iter().rposition(|n| n.kind == K::FunExpr)?;
        let fun = path[at];
        let mut params = fun.nodes().filter(|n| n.kind != K::Block);
        let (Some(param), None) = (params.next(), params.next()) else {
            return None;
        };
        if param.kind != K::VarPat || has_comment(&fun.text(text)) {
            return None;
        }
        let name = tree::name_of(param, K::Ident, text)?;
        let read = only_child(fun.nodes().find(|n| n.kind == K::Block)?)?;
        if read.kind == K::RecordExpr {
            if self.projection_error(file, fun.range()) {
                return None;
            }
            let labels = projected_labels(read, name, text)?;
            let projection = format!(".{{ {} }}", labels.join("; "));
            let (start, end) = projection_range(&path[..at], fun, text);
            return Some(Action {
                title: format!("use the projection `{projection}`"),
                kind: "refactor.rewrite",
                edits: vec![edit(file, start, end, projection)],
            });
        }
        let steps = parameter_path(read, name, text)?;
        let (start, end) = fun.range();
        Some(Action {
            title: format!("use the accessor `{steps}`"),
            kind: "refactor.rewrite",
            edits: vec![edit(file, start, end, steps)],
        })
    }

    /// Expand a path or projection with a parameter no name in scope has,
    /// in parentheses where the function would take in what follows it.
    pub(super) fn to_function(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let at = path
            .iter()
            .rposition(|n| matches!(n.kind, K::AccessorExpr | K::ProjectionExpr))?;
        let accessor = path[at];
        let finished = (accessor.nodes()).all(|s| s.child_tokens().any(|t| t.kind == K::Ident));
        if !finished {
            return None;
        }
        let taken: Vec<String> = (self.complete_names(file, offset, None).into_iter())
            .map(|c| c.label)
            .collect();
        // one more candidate than names taken: one of them is free
        let name = (0..=taken.len())
            .map(|n| {
                if n == 0 {
                    "x".to_owned()
                } else {
                    format!("x{n}")
                }
            })
            .find(|n| !taken.contains(n))?;
        let (start, end) = accessor.range();
        let steps = &text[start as usize..end as usize];
        let function = if accessor.kind == K::ProjectionExpr {
            if has_comment(steps)
                || !accessor.has_token(K::RBrace)
                || self.projection_error(file, accessor.range())
            {
                return None;
            }
            let mut fields = Vec::new();
            for field in accessor.nodes() {
                let label = tree::name_of(field, K::Ident, text)?;
                fields.push(format!("{label} = {name}.{label}"));
            }
            format!("fun {name} -> {{ {} }}", fields.join("; "))
        } else {
            format!("fun {name} -> {name}{steps}")
        };
        // alone in parentheses or as a whole `let`'s value, nothing follows it
        let alone = match path.get(at.wrapping_sub(2)..at) {
            Some([_, parent]) if parent.kind == K::ParenExpr => true,
            Some([decl, block]) => {
                decl.kind == K::LetDecl && block.kind == K::Block && last(block, accessor)
            }
            _ => false,
        };
        Some(Action {
            title: format!("write `{steps}` as a function"),
            kind: "refactor.rewrite",
            edits: vec![edit(
                file,
                start,
                end,
                if alone {
                    function
                } else {
                    format!("({function})")
                },
            )],
        })
    }

    /// T004 and T013 cover a declaration that still needs a signature.
    /// T097 may already suggest a section for a one-field literal.
    fn projection_error(&self, file: FileId, (start, end): (u32, u32)) -> bool {
        self.analysis.diagnostics.iter().any(|d| {
            d.severity == Severity::Error
                && !matches!(d.code, codes::T004 | codes::T013 | codes::T097)
                && d.span
                    .is_some_and(|s| s.file == file && s.start < end && start < s.end)
        })
    }
}

/// Each field must be a direct read like `id = u.id`. In particular a
/// dotted update, a pun or a block rebinding `u` cannot be shortened.
fn projected_labels<'t>(record: &Node, name: &str, text: &'t str) -> Option<Vec<&'t str>> {
    if !record.has_token(K::RBrace) {
        return None;
    }
    let mut labels = Vec::new();
    for field in record.nodes() {
        let label = field.record_field_label()?.text(text);
        let block = only_child(field)?;
        if block.kind != K::Block
            || field.is_dotted_record_field()
            || parameter_path(only_child(block)?, name, text)?.strip_prefix('.')? != label
            || labels.contains(&label)
        {
            return None;
        }
        labels.push(label);
    }
    (!labels.is_empty()).then_some(labels)
}

/// Drop argument parentheses in `map (fun …) xs`. Keep them in `map(fun …)`
/// where the dot would attach to `map`, and around any intervening comments.
fn projection_range(parents: &[&Node], fun: &Node, text: &str) -> (u32, u32) {
    if let [.., call, parens] = parents
        && call.kind == K::AppExpr
        && parens.kind == K::ParenExpr
        && parens.has_token(K::RParen)
        && text[..parens.range().0 as usize].ends_with(char::is_whitespace)
        && !has_comment(&parens.text(text))
    {
        return parens.range();
    }
    fun.range()
}

/// The complete accessor in a read of `name`, keeping optional steps in one path.
pub(super) fn parameter_path<'t>(read: &Node, name: &str, text: &'t str) -> Option<&'t str> {
    let mut root = read;
    while root.kind == K::FieldExpr && root.has_token(K::Ident) {
        root = root.nodes().next()?;
    }
    if root.kind != K::NameExpr || root.text(text) != name {
        return None;
    }
    let steps = &text[root.range().1 as usize..read.range().1 as usize];
    (steps.starts_with('.')
        && steps
            .chars()
            .all(|c| matches!(c, '.' | '?' | '_' | '\'') || c.is_alphanumeric()))
    .then_some(steps)
}

/// Whether `node` is the only expression of `block`, which ends with it.
fn last(block: &Node, node: &Node) -> bool {
    let mut nodes = block.nodes();
    matches!((nodes.next(), nodes.next()), (Some(only), None) if only.range() == node.range())
}
