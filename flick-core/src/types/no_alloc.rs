//! `@no_alloc` of a top-level function: the demand a backend has to confirm.

use flick_ir::{InlineHint, NoAlloc};

use super::Checker;
use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::syntax::attr::no_alloc;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::when;

impl Checker<'_> {
    /// Keeps the first `@no_alloc` of the function `name`. A second one, and a
    /// request to expand the function, are errors: what is checked is one
    /// function that stays in the program.
    pub(super) fn demand_no_alloc(&mut self, attributes: &[&Node], name: String) {
        let Some((&first, rest)) = attributes.split_first() else {
            return;
        };
        for &again in rest {
            let diagnostic = Diagnostic::error(
                codes::T144,
                format!("`{name}` already has `@no_alloc`: join the conditions with `||`"),
                self.span(again),
            )
            .with_related(self.span(first), "the first `@no_alloc`");
            self.diagnostic(diagnostic);
        }
        let expanded = (self.typing.function_marks.inline.iter())
            .any(|(hinted, hint)| *hinted == name && *hint != InlineHint::Never);
        if expanded {
            self.error(
                codes::T144,
                self.span(first),
                format!(
                    "`{name}` has `@inline` and `@no_alloc`: a function that is checked is never expanded, remove `@inline`"
                ),
            );
        }
        let Some(Ok(condition)) = no_alloc(first, self.text) else {
            return;
        };
        if let Some(condition) = condition {
            self.check_no_alloc_tags(first);
            if !self.options.native_env().demands(condition) {
                return;
            }
        }
        let span = self.span(first);
        self.typing.function_marks.no_alloc.push(NoAlloc {
            item: name,
            span: flick_ir::Span::new(
                flick_ir::FileId::new(span.file.index()),
                span.start,
                span.end,
            ),
        });
    }

    /// Reports the tags of the condition no environment has.
    fn check_no_alloc_tags(&mut self, attribute: &Node) {
        let env = self.options.native_env();
        let Some(node) = attribute.nodes().find(|n| n.kind == K::WhenCond) else {
            return;
        };
        let span: Span = self.span(node);
        let text = &self.text[span.start as usize..span.end as usize];
        let offset = text.len() - text.trim_start().len();
        if env.validate_tags
            && let Ok(expr) = when::parse(text.trim())
        {
            self.validate_override_tags(text.trim(), span, offset, &expr, &env.vocabulary);
        }
    }
}
