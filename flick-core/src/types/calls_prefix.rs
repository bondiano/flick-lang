impl Checker<'_> {
    pub fn prefix(&mut self, node: &Node, children: &[&Node]) -> Type {
        let Some(op) = node.child_tokens().next() else {
            return Type::Error;
        };
        if op.kind == K::EchoKw {
            return self.echo(node, op, children.first().copied());
        }
        // a bare `not` is the function `Bool -> Bool`
        if op.kind == K::NotKw && children.is_empty() {
            let bool_ = Type::lang(Lang::Bool);
            return Type::pure_fun(bool_.clone(), bool_);
        }
        let Some(operand) = children.first() else {
            return Type::Error;
        };
        match op.kind {
            K::NotKw => {
                let bool_ = Type::lang(Lang::Bool);
                self.check(operand, &bool_);
                bool_
            }
            K::IgnoreKw => {
                let ty = self.infer(operand);
                self.want_discard(&ty, self.span(operand));
                self.note_type(self.token_span(op), &ty);
                Type::lang(Lang::Unit)
            }
            K::AwaitKw => {
                let awaiting = mem::replace(&mut self.cx.awaiting, operand.kind == K::NameExpr);
                let ty = self.infer(operand);
                self.cx.awaiting = awaiting;
                self.note_type(self.token_span(op), &ty);
                self.await_expression(node, operand, &ty)
            }
            _ => {
                let ty = self.infer(operand);
                // `-2147483648` is a literal of `Int`, though `2147483648` is not
                let at = self.span(operand);
                if operand.kind == K::Literal
                    && let Some(literal) = self.literals.last_mut()
                    && literal.span == at
                {
                    literal.value = literal.value.map(|v| -v);
                }
                self.cx.operators.push(Operator {
                    ty: ty.clone(),
                    span: self.span(node),
                    op: "-",
                    domain: Domain::Numeric,
                    givens: self.classes.givens.clone(),
                });
                ty
            }
        }
    }
}
