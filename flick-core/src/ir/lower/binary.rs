/// Claim each range before descending: a block and its only expression can
/// share the same span, but the checker annotations apply only once.
#[derive(Clone, Copy)]
struct ExprSite {
    key: Range,
    first: bool,
    givens: bool,
}

impl Lower<'_> {
    /// Lower both left- and right-associative operator chains in source order.
    /// The pending join records where to apply the type and any adaptations
    /// after both operands have been lowered, just as for non-binary expressions.
    fn binary(&mut self, root: &Node) -> Expr {
        enum Step<'a> {
            Visit(&'a Node),
            Join(ExprSite, Option<K>),
        }
        let mut pending = vec![Step::Visit(root)];
        let mut values = Vec::new();
        while let Some(step) = pending.pop() {
            match step {
                Step::Visit(node) if node.kind != K::BinExpr => values.push(self.expr(node)),
                Step::Visit(node) => {
                    let site = self.begin_expr(node);
                    let key = site.key;
                    let span = Span::new(self.file, key.0, key.1);
                    let op = node
                        .child_tokens()
                        .find(|t| t.kind.is_binary_op())
                        .map(|t| t.kind);
                    let mut children = node.nodes();
                    let left = children.next().expect("checked left operand");
                    let right = children.next().expect("checked right operand");
                    let expr = match op {
                        Some(K::LtPipe) => {
                            self.app_expr(node, &right_application(left, right), span)
                        }
                        Some(K::OrElse) => self.orelse(node, left, right, span),
                        Some(K::GtGt | K::LtLt) => self.composition(node),
                        Some(K::PipeGt) if self.typing.erased.calls.contains(&key) => {
                            let rhs = self.expr(right);
                            let mut rhs = self.callable_through(rhs, key);
                            if let Some(ty) = self.ir_type(key) {
                                rhs.ty = Some(ty);
                            }
                            let dicts = self.dictionaries(key);
                            with_dicts(self.within(key, rhs), dicts)
                        }
                        _ => {
                            pending.push(Step::Join(site, op));
                            pending.push(Step::Visit(right));
                            pending.push(Step::Visit(left));
                            continue;
                        }
                    };
                    values.push(self.finish_expr(site, expr));
                }
                Step::Join(site, op) => {
                    let key = site.key;
                    let span = Span::new(self.file, key.0, key.1);
                    let mut rhs = values.pop().expect("lowered right operand");
                    let lhs = values.pop().expect("lowered left operand");
                    if op == Some(K::PipeGt) {
                        rhs = self.callable_through(rhs, key);
                    }
                    let result = self.ir_type(key);
                    let expr = self.binary_of(key, op, Box::new(lhs), Box::new(rhs), result, span);
                    values.push(self.finish_expr(site, expr));
                }
            }
        }
        values.pop().expect("lowered binary expression")
    }
}
