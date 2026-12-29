//! Postfix `?`. On a `Result (Errors e) a` in a runtime stage it is
//! `from_result`: the value, or a failure with `e`, which joins the stage's
//! errors. On an `Option a` in a function returning an `Option`, it is the
//! value of `Some`, and `None` returns `None` from the function at once.
//! A known `Result` return type similarly takes `Err`, converting its payload
//! through `From` only when the error types differ.

use super::Checker;
use super::classes::args_of;
use super::sugar_lints::unparen;
use super::ty::Type;
use super::typing::{Range, range};
use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind;
use crate::types::lang::{self, Lang};

/// What a `?` does, by the operand it takes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Question {
    /// `from_result`: a runtime call.
    Result,
    /// The value of `Some`, or a return of `None`.
    Option,
    /// Early `Err` return, with the dictionary site for a differing error.
    ReturnResult(Option<Range>),
}

impl Checker<'_> {
    #[allow(clippy::too_many_lines)]
    pub fn question(&mut self, node: &Node, operand: &Node) -> Type {
        let ty = self.infer(operand);
        self.adapt_question_operand(&ty);
        let span = self.span(node);
        let (resolved, captures) = self.whnf_captured(&ty);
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
                self.check_question_exit(span);
                item
            }
            [error, value] if head.is_lang(Lang::Result) => {
                let value = value.clone();
                if self.result_return(node, error, captures.as_ref()) {
                    return captures
                        .as_ref()
                        .map_or_else(|| value.clone(), |c| self.data_field(&value, c));
                }
                // errors are `abort`: a stage that is no `for` clause takes them, through its row
                if self.cx.stage.only_sync.is_some()
                    || (self.cx.stage.pure.is_some()
                        && !self.cx.stage.in_result
                        && super::effects::sealed::is_empty_effect_row(
                            &self.store,
                            &self.cx.stage.errors,
                        ))
                {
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

    fn check_question_exit(&mut self, span: Span) {
        let floor = self
            .cx
            .ownership
            .closures
            .last()
            .map_or(0, |f| f.outer_mark);
        self.ownership_check_early_exit(floor, span);
    }

    /// Keep the established runtime interpretation whenever the operand
    /// can carry an error row, including when that row is still inferred.
    fn result_return(&mut self, node: &Node, source: &Type, captures: Option<&Type>) -> bool {
        let stage = &self.cx.stage;
        let Some(returns) = &stage.returns else {
            return false;
        };
        let (returns, bound) = self.whnf_captured(returns);
        let (head, args) = returns.spine();
        let [target, _] = args[..] else {
            return false;
        };
        if !head.is_lang(Lang::Result) {
            return false;
        }
        let source_head = self.whnf(source);
        // The success context can still determine the error of try_into
        // through its functional dependency. Do not bind it to the outer
        // error (or an error row) before that context has been checked.
        let pending = source_head.inference_meta_root().is_some_and(|meta| {
            self.classes.wanted.iter().any(|w| {
                args_of(&w.constraint, Lang::TryInto).is_some_and(|args| {
                    matches!(&args[..], [_, _, err] if self.whnf(err).inference_meta_root() == Some(meta))
                })
            })
        });
        if stage.pure.is_none()
            && stage.only_sync.is_none()
            && (self.error_label(&source_head).is_some()
                || self.errors_row(&source_head).is_some()
                || (!pending && source_head.inference_meta_root().is_some()))
        {
            return false;
        }
        // The implicit pattern and reconstructed Err have the same capture
        // obligations as choosing the field and passing it to a constructor.
        let field = captures.map_or_else(|| source.clone(), |c| self.data_field(source, c));
        let expected = bound
            .as_ref()
            .map_or_else(|| target.clone(), |c| self.data_field(target, c));
        let span = self.span(node);
        let conversion = if !pending && self.unifies(source, target) {
            self.check_error_field(&field, &expected, span);
            None
        } else {
            let at = node
                .child_tokens()
                .find(|t| t.kind == SyntaxKind::Question)
                .map_or_else(|| self.span(node), |token| self.token_span(token));
            if lang::table()
                .find(Lang::From)
                .is_none_or(|item| self.class_info(&item.module, &item.name).is_none())
            {
                let (from, to) = (self.show(source), self.show(target));
                self.error(codes::C001, at, format!("converting `{from}` to `{to}` at `?` needs `From {to} {from}` from `std`: match the result explicitly or add `std`"));
                return true;
            }
            self.check_error_field(&field, source, span);
            self.check_error_field(target, &expected, span);
            self.want_question(
                Type::apps(Type::lang(Lang::From), [target.clone(), source.clone()]),
                at,
                node.range(),
            );
            Some(range(at))
        };
        self.typing
            .questions
            .insert(node.range(), Question::ReturnResult(conversion));
        self.check_question_exit(self.span(node));
        true
    }

    /// No implicit conversion or lifting at either side of the From call.
    fn check_error_field(&mut self, actual: &Type, expected: &Type, span: Span) {
        if actual != expected
            && let Err(mismatch) = self.subsume(actual, expected, span)
        {
            self.mismatch(&mismatch, actual, expected, span);
        }
    }
}
