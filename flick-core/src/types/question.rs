//! Postfix `?`. On a `Result (Errors e) a` in a runtime stage it is
//! `from_result`: the value, or a failure with `e`, which joins the stage's
//! errors. On an `Option a` in a function returning an `Option`, it is the
//! value of `Some`, and `None` returns `None` from the function at once.

use super::Checker;
use super::sugar_lints::unparen;
use super::ty::Type;
use super::typing::range;
use crate::diagnostics::{Diagnostic, codes};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind;
use crate::types::lang::Lang;

/// What a `?` does, by the operand it takes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Question {
    /// `from_result`: a runtime call.
    Result,
    /// The value of `Some`, or a return of `None`.
    Option,
}

impl Checker<'_> {
    #[allow(clippy::too_many_lines)]
    pub fn question(&mut self, node: &Node, operand: &Node) -> Type {
        let ty = self.infer(operand);
        let span = self.span(node);
        let resolved = self.whnf(&ty);
        let (head, args) = resolved.spine();
        let head = self.whnf(head);
        match args[..] {
            [item] if head.is_lang(Lang::Option) => {
                let item = item.clone();
                let Some(returns) = self.cx.stage.returns.clone() else {
                    if self.cx.stage.in_result {
                        self.diagnostics.push(
                            Diagnostic::error(
                                codes::T003,
                                "`?` on an `Option` cannot short-circuit a `result { … }` block because `Option` carries no typed error: convert it to a `Result` or match the `Option` here",
                                span,
                            )
                            .with_fix(|| (
                                "convert the `Option` to a `Result` with an explicit error: `(Option.to_result error option)?`",
                                Vec::new(),
                            )),
                        );
                    } else {
                        self.error(
                            codes::T003,
                            span,
                            "`?` on an `Option` returns `None` from the function around it, but this code runs on its own (in a `task`, `scope`, `provide`, `try`, `catch` or a `for`): match the `Option` here",
                        );
                    }
                    return item;
                };
                let some = Type::app(Type::lang(Lang::Option), self.fresh());
                if self.unify(&returns, &some).is_err() {
                    let shown = self.show(&returns);
                    let message = format!(
                        "`?` on an `Option` returns `None` from the function around it, but that function returns `{shown}`"
                    );
                    self.diagnostics
                        .push(Diagnostic::error(codes::T003, message, span).with_fix(|| ("in a runtime function, fail instead: `(Option.to_result error option)?`", Vec::new())));
                    return item;
                }
                self.typing.questions.insert(range(span), Question::Option);
                let floor = self
                    .cx
                    .ownership
                    .closures
                    .last()
                    .map_or(0, |f| f.outer_mark);
                self.ownership_check_early_exit(floor, span);
                item
            }
            [_, value] if head.is_lang(Lang::Result) => {
                let value = value.clone();
                // errors are `abort`: a stage that is no `for` clause takes them, through its row
                if self.cx.stage.pure.is_some() || self.cx.stage.only_sync.is_some() {
                    self.error(
                        codes::E001,
                        span,
                        "`?` on a `Result` fails with its error, which needs a runtime stage with errors (`->{r; e}`): match the `Result` here",
                    );
                    return value;
                }
                let errors = self.store.fresh_error_row();
                let result = Type::apps(
                    Type::lang(Lang::Result),
                    [
                        Type::app(Type::lang(Lang::Errors), errors.clone()),
                        value.clone(),
                    ],
                );
                if self.unify(&ty, &result).is_err() {
                    let shown = self.show(&ty);
                    self.error(
                        codes::T003,
                        span,
                        format!("`?` on a `Result` fails with its error, so the error must be one declared with `type error`, but this is `{shown}`"),
                    );
                    return value;
                }
                self.perform(&Type::empty_row(), &errors, span);
                self.typing.runtime.insert(range(span));
                self.typing.questions.insert(range(span), Question::Result);
                value
            }
            _ if resolved == Type::Error => Type::Error,
            // `.email?` reads as the field, but the accessor is the operand
            _ if unparen(operand).kind == SyntaxKind::AccessorExpr => {
                let path = self.text_of(unparen(operand));
                let message = format!(
                    "`?` applies to the accessor `{path}`, a function, not to the field it reads"
                );
                // a lambda would move the early return, so there is no fix
                let help = format!(
                    "an accessor only reads fields; to apply `?` to the field, read it explicitly: `x{path}?` or `fun x -> x{path}?`"
                );
                self.diagnostics.push(
                    Diagnostic::error(codes::T003, message, span).with_fix(|| (help, Vec::new())),
                );
                Type::Error
            }
            _ => {
                let shown = self.show(&ty);
                self.error(
                    codes::T003,
                    span,
                    format!("`?` takes an `Option` or a `Result`, but this has type `{shown}`"),
                );
                Type::Error
            }
        }
    }
}
