impl Checker<'_> {
    /// `body catch | E p [when g] -> recovery …`: typed-error-only sugar over
    /// `try body with | E p [when g] -> recovery …`. Rejects operation arms,
    /// `return` arms, `Fail.fail p` arms, and `resume`.
    pub fn catch_expr(&mut self, node: &Node, expected: Option<&Type>) -> Type {
        let ty = expected.cloned().unwrap_or_else(|| self.fresh());
        let arms: Vec<&Node> = node.nodes().filter(|n| n.kind == K::MatchArm).collect();
        let span = self.keyword_span(node, K::CatchKw);
        if self.cx.stage.pure.is_some() {
            self.cx.stage.storage.at_once = true;
        }
        let raised = self.store.fresh_error_row();
        let mut stage = self.cx.stage.clone();
        (
            stage.errors,
            stage.error_site,
            stage.in_result,
            stage.returns,
        ) = (raised.clone(), None, false, None);
        let outer = mem::replace(&mut self.cx.stage, stage);
        let before_proof = self.proof_snapshot();
        let perf_mark = self.cx.performed.len();
        let catch_body = node.nodes().next();
        if let Some(body) = catch_body {
            self.check(body, &ty);
        }
        self.proof_restore(&before_proof);
        if let Some(body) = catch_body {
            self.proof_invalidate_assigned_in(body);
        }
        let arm_proof = self.proof_snapshot();
        let body_performed = self.cx.performed.split_off(perf_mark);
        for (svcs, _) in body_performed {
            self.cx.performed.push((svcs, Type::empty_row()));
        }
        let inner = mem::replace(&mut self.cx.stage, outer);
        self.cx.stage.runtime |= inner.runtime;
        self.cx.stage.direct_runtime |= inner.direct_runtime;
        self.cx.stage.runtime_call_ranges.extend(inner.runtime_call_ranges);
        self.cx.stage.calls = inner.calls;
        let mut errors = Caught::default();
        let returns = self.cx.stage.returns.take();
        self.cx.catch_arm += 1;
        for arm in &arms {
            self.proof_restore(&arm_proof);
            if !self.reject_catch_arm(node, arm, &raised, &ty, &mut errors) {
                self.error_arm(arm, &raised, &ty, &mut errors, ErrorArmMode::Catch);
            }
        }
        self.proof_restore(&before_proof);
        self.proof_invalidate_assigned_in(node);
        self.cx.catch_arm -= 1;
        self.cx.stage.returns = returns;
        if !errors.all {
            let handled_err: Vec<Elem> = errors.handled.iter().map(|(l, _)| l.clone()).collect();
            let residual_err = without(raised.clone(), &handled_err);
            self.cx.performed.push((Type::empty_row(), residual_err));
            self.unhandled_errors(&raised, errors.handled, span);
        }
        ty
    }

    /// Diagnoses arms rejected in `catch` (`return`, `S.op`, `Fail.fail p`),
    /// returning `true` when the arm was handled here.
    fn reject_catch_arm(
        &mut self,
        node: &Node,
        arm: &Node,
        raised: &Type,
        ty: &Type,
        errors: &mut Caught,
    ) -> bool {
        if arm.has_token(K::ReturnKw) {
            let err_span = return_arm_span(arm, self.file);
            self.push_catch_try_diagnostic(
                node,
                err_span,
                "`catch` handles typed errors only; use `try … with` for a `return` arm",
            );
            let _ = self.arm(arm, ty, ty);
            return true;
        }
        let Some(pattern) = arm_pattern(arm) else {
            return false;
        };
        let mut rejected_fail = false;
        if let Some(inner_pat) = failed_pattern(pattern, self.text) {
            self.emit_catch_fail_diagnostic(pattern, inner_pat);
            rejected_fail = true;
        }
        let outer = failed_pattern(pattern, self.text).unwrap_or(pattern);
        let (core_pat, _) = unwrap_as_outer(outer);
        let alts = or_alternatives(core_pat);
        let mut op_count = 0;
        for alt in &alts {
            if let Some(inner_pat) = failed_pattern(alt, self.text) {
                self.emit_catch_fail_diagnostic(alt, inner_pat);
                rejected_fail = true;
                continue;
            }
            if let Some((qualifier, name)) = operation_path(alt, self.text) {
                op_count += 1;
                let err_span = self.span(alt);
                self.push_catch_try_diagnostic(
                    node,
                    err_span,
                    format!(
                        "`catch` handles typed errors only; for `{qualifier}.{name}`, use `try … with`"
                    ),
                );
            }
        }
        if op_count > 0 && op_count == alts.len() {
            self.unknown_operation_arm(arm, ty);
            return true;
        }
        if rejected_fail || op_count > 0 {
            self.error_arm(arm, raised, ty, errors, ErrorArmMode::Catch);
            return true;
        }
        false
    }

    fn emit_catch_fail_diagnostic(&mut self, fail_node: &Node, inner_pat: &Node) {
        let err_span = self.span(fail_node);
        let direct = unwrap_paren_pat(inner_pat).text(self.text);
        let diagnostic = Diagnostic::error(
            codes::E007,
            "`catch` takes a direct error pattern, not `Fail.fail …`: write the error pattern directly, or use `try … with`",
            err_span,
        )
        .with_fix(|| {
            (
                format!("replace with `{direct}`"),
                vec![Edit {
                    span: err_span,
                    replacement: direct,
                }],
            )
        });
        self.diagnostics.push(diagnostic);
    }

    fn push_catch_try_diagnostic(
        &mut self,
        node: &Node,
        err_span: Span,
        message: impl Into<String>,
    ) {
        let mut diagnostic = Diagnostic::error(codes::E007, message, err_span);
        if let Some(rewrite) = catch_to_try_text(node, self.text) {
            let full = self.span(node);
            diagnostic = diagnostic.with_fix(|| {
                (
                    "rewrite as `try … with`",
                    vec![Edit {
                        span: full,
                        replacement: rewrite,
                    }],
                )
            });
        }
        self.diagnostics.push(diagnostic);
    }
}

fn unwrap_paren_pat(mut pattern: &Node) -> &Node {
    while pattern.kind == K::ParenPat {
        let Some(inner) = pattern.nodes().find(|n| is_pattern(n.kind)) else {
            break;
        };
        pattern = inner;
    }
    pattern
}

fn return_arm_span(arm: &Node, file: FileId) -> Span {
    let start = arm
        .child_tokens()
        .find(|t| t.kind == K::ReturnKw)
        .map_or(arm.range().0, |t| t.start);
    let end = arm_pattern(arm).map_or_else(
        || {
            arm.child_tokens()
                .find(|t| t.kind == K::ReturnKw)
                .map_or(arm.range().1, |t| t.end)
        },
        |p| p.range().1,
    );
    Span::new(file, start, end)
}

/// Rewrites a `CatchExpr` into an equivalent `try … with` preserving comments,
/// guards, arm order, bindings, and layout boundaries.
pub(crate) fn catch_to_try_text(node: &Node, text: &str) -> Option<String> {
    if node.kind != K::CatchExpr {
        return None;
    }
    let lhs = node.nodes().next()?;
    let catch_kw = node.child_tokens().find(|t| t.kind == K::CatchKw)?;
    if !node.nodes().any(|n| n.kind == K::MatchArm) {
        return None;
    }
    let lhs_range = lhs.range();
    let node_range = node.range();
    let lhs_text = &text[lhs_range.0 as usize..lhs_range.1 as usize];
    let between = &text[lhs_range.1 as usize..catch_kw.start as usize];
    let after = &text[catch_kw.end as usize..node_range.1 as usize];
    if !lhs_text.contains('\n') {
        return Some(format!("try {lhs_text}{between}with{after}"));
    }
    let line_start = text[..node_range.0 as usize]
        .rfind('\n')
        .map_or(0, |i| i + 1);
    let line = &text[line_start..];
    let base_indent = &line[..line.len() - line.trim_start_matches(' ').len()];
    let mut indented = String::new();
    for (i, part) in lhs_text.split('\n').enumerate() {
        if i > 0 {
            indented.push('\n');
        }
        if i == 0 {
            indented.push_str(base_indent);
            indented.push_str("  ");
            indented.push_str(part);
        } else if part.trim().is_empty() {
            // keep blank lines free of trailing spaces
        } else {
            indented.push_str("  ");
            indented.push_str(part);
        }
    }
    if between.contains('\n') {
        Some(format!("try\n{indented}{between}with{after}"))
    } else {
        let trimmed = between.trim_end();
        Some(format!(
            "try\n{indented}{trimmed}\n{base_indent}with{after}"
        ))
    }
}
