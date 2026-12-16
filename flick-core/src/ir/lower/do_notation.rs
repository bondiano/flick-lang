//! `do { … }` as the checker reads it (`types::do_notation`): each binding
//! and expression statement is `flat_map (fun p -> rest) value` through the
//! `Monad` dictionary recorded at its key, a guard is `if c then rest else
//! nothing`.

use super::Lower;
use super::expr::with_dicts;
use crate::ir::{Expr, ExprKind, Lit, Param, Pat, Stage};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::lang::{self, Lang};
use crate::types::{Range, bind_key, guard_key};

impl Lower<'_> {
    pub(super) fn do_expr(&mut self, node: &Node) -> Expr {
        let span = self.span(node);
        let statements: Vec<&Node> = node
            .nodes()
            .filter(|n| n.kind == K::Block)
            .flat_map(Node::nodes)
            .collect();
        let mark = self.scope.len();
        let expr = self.do_rest(&statements, span);
        self.scope.truncate(mark);
        expr
    }

    pub(super) fn do_rest(&mut self, statements: &[&Node], span: Span) -> Expr {
        let Some((&first, rest)) = statements.split_first() else {
            return Expr::new(ExprKind::Lit(Lit::Unit), span);
        };
        match first.kind {
            K::Signature => self.do_rest(rest, span),
            K::LetDecl if first.has_token(K::AssertKw) => {
                self.let_assert(first, span, |l| l.do_rest(rest, span))
            }
            K::LetDecl => {
                let mut stmts = Vec::new();
                self.local_let(first, &mut stmts);
                let body = self.do_rest(rest, span);
                Expr::new(ExprKind::Block(stmts, Box::new(body)), span)
            }
            K::GuardStmt => {
                let condition = match first.nodes().next() {
                    Some(c) => self.expr(c),
                    None => Expr::new(ExprKind::Lit(Lit::Bool(true)), span),
                };
                let then = self.do_rest(rest, span);
                let nothing = self.prelude_method(guard_key(first), Lang::Nothing);
                Expr::new(
                    ExprKind::If(Box::new(condition), Box::new(then), Box::new(nothing)),
                    span,
                )
            }
            K::BindGroup if rest.is_empty() => Expr::new(ExprKind::Lit(Lit::Unit), span),
            K::BindGroup => self.do_group(first, rest, span),
            _ if rest.is_empty() => self.expr(first),
            _ => {
                let mut children = first.nodes();
                let (pattern, value) = if first.kind == K::BindStmt {
                    (children.next(), children.next())
                } else {
                    (None, Some(first))
                };
                let at = self.span(first);
                let flat_map = self.prelude_method(bind_key(first), Lang::FlatMap);
                // the value cannot see the names its pattern binds
                let value = match value {
                    Some(v) => self.expr(v),
                    None => Expr::new(ExprKind::Lit(Lit::Unit), at),
                };
                let mark = self.scope.len();
                let (pat, binder_types) =
                    pattern.map_or((Pat::Wild, Vec::new()), |p| self.pattern_typed(p));
                let param_ty = pattern.and_then(|p| self.ir_type(p.range()));
                let body = self.result_boundary(|lower| lower.do_rest(rest, span));
                self.scope.truncate(mark);
                let params = vec![Param {
                    pat,
                    stage: Stage::Pure,
                    ty: param_ty,
                    binder_types,
                }];
                let lam_ty = super::types::lambda_type(&params, &body);
                let continuation = Expr::with_ty(
                    ExprKind::Lambda {
                        params,
                        body: Box::new(body),
                    },
                    at,
                    lam_ty,
                );
                let app = |func, arg| ExprKind::App {
                    func: Box::new(func),
                    arg: Box::new(arg),
                    stage: Stage::Pure,
                    arg_first: false,
                };
                let partial = Expr::new(app(flat_map, continuation), at);
                Expr::new(app(partial, value), at)
            }
        }
    }

    /// The method `name` through the dictionary the checker recorded at `key`.
    pub(super) fn prelude_method(&mut self, key: Range, method: Lang) -> Expr {
        let name = lang::item(method).name.as_str();
        let span = Span::new(self.file, key.0, key.1);
        let mut dicts = self.dictionaries(key);
        assert!(
            !dicts.is_empty(),
            "the checker resolved the `{name}` method"
        );
        let dict = dicts.remove(0);
        let method = ExprKind::Method {
            dict,
            name: name.to_owned(),
            type_args: self.ir_type_args(key),
        };
        with_dicts(Expr::new(method, span), dicts)
    }
}
