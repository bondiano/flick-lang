//! Postfix `?` as the checker read it (`types::question`).

use std::mem;

use super::Lower;
use super::enums::native;
use super::numeric::apply;
use crate::ir::{Arm, Expr, ExprKind, ExprLang, Pat, Stage};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::types::lang::Lang;
use crate::types::{Question, Range};

impl Lower<'_> {
    pub(super) fn question(&mut self, node: &Node, operand: &Node) -> Expr {
        let span = self.span(node);
        let operand = self.expr(operand);
        let kind = match self.typing.questions.get(&node.range()) {
            Some(Question::Option) => ExprKind::Unwrap(Box::new(operand)),
            Some(Question::Result) => ExprKind::App {
                func: Box::new(Expr::new(ExprKind::lang(Lang::FromResult), span)),
                arg: Box::new(operand),
                stage: Stage::Runtime,
                arg_first: false,
            },
            Some(Question::ReturnResult(site)) => self.return_result(operand, *site, span),
            None => return operand,
        };
        Expr::new(kind, span)
    }

    /// A one-shot lexical block: both normal completion and the first
    /// `Err` exit it with a value. Nested functions get their own target.
    pub(super) fn result_boundary(&mut self, body: impl FnOnce(&mut Self) -> Expr) -> Expr {
        let outer = self.result_exit.take();
        let body = body(self);
        let Some(id) = mem::replace(&mut self.result_exit, outer) else {
            return body;
        };
        let span = body.span;
        let ty = body.ty.clone();
        let exit = result_exit(id.clone(), body, span);
        Expr::with_ty(
            ExprKind::ControlLoop {
                id,
                condition: None,
                body: Box::new(exit),
                iterable: false,
            },
            span,
            ty,
        )
    }

    fn return_result(&mut self, operand: Expr, site: Option<Range>, span: Span) -> ExprKind {
        let id = if let Some(id) = &self.result_exit {
            id.clone()
        } else {
            let id = self.hidden("$result_exit");
            self.result_exit = Some(id.clone());
            id
        };
        let ok = self.hidden("$ok");
        let err = self.hidden("$err");
        let at = |kind| Expr::new(kind, span);
        let arm = |tag, name, body| Arm {
            pat: Pat::Con(native(tag, Lang::Result), vec![Pat::Bind(name)]),
            binder_types: Vec::new(),
            guard: None,
            body,
        };
        let value = at(ExprKind::Local(ok.clone()));
        let mut error = at(ExprKind::Local(err.clone()));
        if let Some(key) = site {
            let method = self.prelude_method(key, Lang::FromValue);
            error = apply(method, [Box::new(error)], span);
        }
        let con = at(ExprKind::Con(native(Lang::Err, Lang::Result)));
        let failure = apply(con, [Box::new(error)], span);
        ExprKind::Match(
            Box::new(operand),
            vec![
                arm(Lang::Ok, ok, value),
                arm(Lang::Err, err, result_exit(id, failure, span)),
            ],
        )
    }
}

fn result_exit(id: String, value: Expr, span: Span) -> Expr {
    Expr::new(
        ExprKind::LoopExit {
            id,
            value: Some(Box::new(value)),
        },
        span,
    )
}

#[cfg(test)]
mod tests {
    use crate::diagnostics::codes;
    use crate::ir::tests::{check_text_with, lower_text};
    use crate::ir::{Expr, ExprKind, Pat};
    use crate::types::lang::{self, Lang, Table};
    use crate::types::{builtin_sources, check_sources, implicit_package_of};

    #[test]
    fn result_question_converts_once_and_only_in_the_error_arm() {
        fn visit(expr: &Expr, in_error: bool, conversions: &mut usize) {
            match &expr.kind {
                ExprKind::Match(operand, arms) => {
                    visit(operand, in_error, conversions);
                    for arm in arms {
                        let error = matches!(&arm.pat, Pat::Con(con, _) if con.name == lang::item(Lang::Err).name);
                        visit(&arm.body, error, conversions);
                    }
                }
                ExprKind::Method { name, .. } if name == &lang::item(Lang::FromValue).name => {
                    assert!(in_error, "conversion outside the Err arm");
                    *conversions += 1;
                }
                _ => expr.each_child(&mut |child| visit(child, in_error, conversions)),
            }
        }
        let module = lower_text(
            "App",
            "module App exposing (..)\n\
             forward : From b a => Result a Int -> Result b Int\n\
             let forward r = Ok (r? + 1)\n",
        )
        .expect("lower a call through the given dictionary");
        let mut conversions = 0;
        for item in &module.items {
            item.each_body(&mut |body| visit(body, false, &mut conversions));
        }
        assert_eq!(conversions, 1);
    }

    #[test]
    fn result_question_without_std_only_propagates_the_same_error() {
        let core: Vec<_> = builtin_sources()
            .iter()
            .copied()
            .take_while(|(module, _)| implicit_package_of(module).is_none())
            .collect();
        lang::with_table(Table::of(&core), || {
            let builtins = check_sources(&core);
            let text = "module App exposing (..)\n\
                        type A = A\ntype B = B\n\
                        forward : Result A Int -> Result A Int\n\
                        let forward r = Ok r?\n";
            check_text_with("App", text, &builtins).expect("same error needs no dictionary");
            let other = text.replace("-> Result A", "-> Result B");
            let Err(diagnostics) = check_text_with("App", &other, &builtins) else {
                panic!("distinct errors need std");
            };
            assert_eq!(diagnostics.len(), 1);
            assert_eq!(diagnostics[0].code, codes::C001);
            assert!(diagnostics[0].message.contains("From B A"));
        });
    }
}
