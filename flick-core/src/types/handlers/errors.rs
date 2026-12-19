impl Checker<'_> {
    /// An arm for errors, supporting single error patterns, catch-all arms,
    /// and multi-error or-patterns (`| E1 p | E2 p -> ...`).
    #[allow(clippy::too_many_lines)]
    fn error_arm(
        &mut self,
        arm: &Node,
        raised: &Type,
        ty: &Type,
        caught: &mut Caught,
        mode: ErrorArmMode,
    ) {
        let Some(raw_pattern) = arm_pattern(arm) else {
            let error = self.fresh();
            let _ = self.arm(arm, &error, ty);
            return;
        };
        let outer = failed_pattern(raw_pattern, self.text).unwrap_or(raw_pattern);
        let (core_pat, outer_aliases) = unwrap_as_outer(outer);
        let alts = or_alternatives(core_pat);
        if alts.len() <= 1 {
            self.single_error_arm(arm, outer, raised, ty, caught);
            return;
        }
        self.multi_error_arm(
            arm,
            (raw_pattern, &alts, &outer_aliases),
            (raised, ty),
            caught,
            mode,
        );
    }

    fn single_error_arm(
        &mut self,
        arm: &Node,
        pattern: &Node,
        raised: &Type,
        ty: &Type,
        caught: &mut Caught,
    ) {
        if catch_all(pattern) {
            if caught.all {
                self.warning(
                    codes::T010,
                    self.span(pattern),
                    "this arm is never reached: the arms above match every error",
                );
            }
            // it receives every error the body raises, whatever its uses ask for
            let every = self.store.fresh_error_row();
            let errors = Type::app(Type::lang(Lang::Errors), every.clone());
            let (_, guarded, span) = self.arm(arm, &errors, ty);
            if self.cx.stage.pure.is_none() {
                self.sites.push(Site::Expected(errors, Written::default()));
                self.sub_row(raised, &every, self.sites.len() - 1, span, true);
            }
            caught.all |= !guarded;
            return;
        }
        let error = self.fresh();
        let (pat, guarded, span) = self.arm(arm, &error, ty);
        let error = self.whnf(&error);
        if let Type::Meta(_) = error {
            let covers = !guarded && self.covers_all(&pat);
            let _ = self.unify(&error, &Type::app(Type::lang(Lang::Errors), raised.clone()));
            caught.all |= covers;
            return;
        }
        match self.error_label(&error) {
            Some(label) => {
                self.record_error_coverage(&label, error, &[pat], span, guarded, caught);
            }
            None if error == Type::Error => {}
            None => {
                let shown = self.show(&error);
                self.error(
                    codes::E007,
                    span,
                    format!(
                        "a handler matches errors declared with `type error`, but this pattern has type `{shown}`"
                    ),
                );
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn multi_error_arm(
        &mut self,
        arm: &Node,
        (raw_pattern, alts, outer_aliases): (&Node, &[&Node], &[&Node]),
        (raised, ty): (&Type, &Type),
        caught: &mut Caught,
        mode: ErrorArmMode,
    ) {
        let mark = self.cx.locals.len();
        let checks_mark = self.cx.ownership.checks.len();
        let erased_arm = mem::replace(&mut self.cx.erased.match_arm, false);
        let frame = self.enter_arm();
        let mut rows = self.error_rows.take();
        let mut guarded = false;
        let mut outcomes: Vec<ErrorAltOutcome> = Vec::with_capacity(alts.len());
        let mut catch_all_rows: Vec<(Type, Span)> = Vec::new();

        self.note_ir_value(
            raw_pattern.range(),
            &Type::app(Type::lang(Lang::Errors), raised.clone()),
        );

        let locals_before = self.cx.locals.len();
        let mut first_valid_end: Option<usize> = None;

        for raw_alt in alts {
            let alt = unwrap_paren_pattern(failed_pattern(raw_alt, self.text).unwrap_or(raw_alt));
            let alt_span = self.span(raw_alt);
            let inner = self.cx.locals.len();
            let refining = mem::take(&mut self.gadt.refining);

            let outcome = if let Some((qualifier, name)) = operation_path(alt, self.text) {
                if mode == ErrorArmMode::Try {
                    self.error(
                        codes::E007,
                        alt_span,
                        format!(
                            "cannot combine effect operation `{qualifier}.{name}` in an or-pattern; write a separate arm for it"
                        ),
                    );
                }
                for arg in alt.nodes().filter(|n| is_pattern(n.kind)) {
                    let fresh = self.fresh();
                    let _ = self.bind_pattern(arg, &fresh);
                }
                ErrorAltOutcome::Invalid
            } else if catch_all(alt) {
                let every = self.store.fresh_error_row();
                let errors_ty = Type::app(Type::lang(Lang::Errors), every.clone());
                self.error_rows = rows.take();
                let _ = self.bind_pattern(alt, &errors_ty);
                rows = self.error_rows.take();
                catch_all_rows.push((every, alt_span));
                ErrorAltOutcome::CatchAll { span: alt_span }
            } else {
                let err_ty = self.fresh();
                self.error_rows = rows.take();
                let pat = self.bind_pattern(alt, &err_ty);
                rows = self.error_rows.take();
                ErrorAltOutcome::Pattern {
                    pat,
                    ty: err_ty,
                    span: alt_span,
                }
            };

            self.gadt.refining = refining;
            if let Some(first_end) = first_valid_end {
                let bound: Vec<Local> = self.cx.locals.drain(inner..).collect();
                for local in bound {
                    let first = self.cx.locals[mark..first_end]
                        .iter()
                        .find(|l| l.name == local.name)
                        .map(|l| l.ty.clone());
                    if let Some(first) = first
                        && let Err(mismatch) = self.unify(&local.ty, &first)
                    {
                        self.mismatch(&mismatch, &local.ty, &first, alt_span);
                    }
                }
            } else {
                first_valid_end = Some(self.cx.locals.len());
            }
            outcomes.push(outcome);
        }

        if !outer_aliases.is_empty() {
            self.suppress_as_pattern_discards(checks_mark);
            let alias_ty =
                self.multi_error_alias_type(&outcomes, outer_aliases[0], &mut catch_all_rows);
            let inner_end = self.cx.locals.len();
            for &alias in outer_aliases {
                let alias_span = self.span(alias);
                for i in mark..inner_end {
                    let first = self
                        .local_binding_span(i)
                        .unwrap_or_else(|| self.span(raw_pattern));
                    self.record_use_after_move(
                        i,
                        first,
                        alias_span,
                        super::ownership::MoveErrorReason::AsPatternAlias,
                    );
                }
                let _ = self.bind_pattern(alias, &alias_ty);
            }
        }

        if erased_arm {
            for local in &mut self.cx.locals[locals_before..] {
                local.binding = Binding::Erased;
            }
        }

        for child in arm.nodes() {
            if self.gadt.dead {
                break;
            }
            match child.kind {
                K::Guard => {
                    guarded = true;
                    if let Some(condition) = child.nodes().next() {
                        self.check(condition, &Type::lang(Lang::Bool));
                    }
                }
                K::Block => self.check(child, ty),
                _ => {}
            }
        }

        self.cx.erased.match_arm = erased_arm;
        self.error_rows = rows;
        if self.leave_arm(frame) {
            self.typing.dead_arms.insert(arm.range());
        } else {
            self.ownership_leave_locals(mark, self.span(arm));
        }
        self.cx.locals.truncate(mark);

        if self.cx.stage.pure.is_none() {
            for (every, span) in catch_all_rows {
                let errors_ty = Type::app(Type::lang(Lang::Errors), every.clone());
                self.sites
                    .push(Site::Expected(errors_ty, Written::default()));
                self.sub_row(raised, &every, self.sites.len() - 1, span, true);
            }
        }

        // Validate each alternative, check intra-arm and cross-arm redundancy,
        // and collect per-label coverage within this arm.
        let mut arm_all = false;
        let mut arm_order: Vec<Elem> = Vec::new();
        let mut arm_groups: HashMap<Elem, (Type, Vec<Vec<Pat>>)> = HashMap::new();

        for outcome in outcomes {
            match outcome {
                ErrorAltOutcome::Invalid => {}
                ErrorAltOutcome::CatchAll { span } => {
                    if caught.all || arm_all {
                        self.warning(
                            codes::T010,
                            span,
                            "this error pattern is never reached: an earlier pattern already matches every error",
                        );
                    }
                    arm_all = true;
                }
                ErrorAltOutcome::Pattern {
                    pat,
                    ty: err_ty,
                    span,
                } => {
                    let err_ty = self.whnf(&err_ty);
                    if let Type::Meta(_) = err_ty {
                        let _ = self.unify(
                            &err_ty,
                            &Type::app(Type::lang(Lang::Errors), raised.clone()),
                        );
                        if caught.all || arm_all {
                            self.warning(
                                codes::T010,
                                span,
                                "this error pattern is never reached: an earlier pattern already matches every error",
                            );
                        }
                        if self.covers_all(&pat) {
                            arm_all = true;
                        }
                        continue;
                    }
                    match self.error_label(&err_ty) {
                        Some(label) => {
                            let existing_ty = caught
                                .prior_rows
                                .get(&label)
                                .map(|(t, _)| t.clone())
                                .or_else(|| arm_groups.get(&label).map(|(t, _)| t.clone()));
                            if let Some(prev_ty) = existing_ty
                                && let Err(mismatch) = self.unify(&err_ty, &prev_ty)
                            {
                                self.mismatch(&mismatch, &err_ty, &prev_ty, span);
                            }
                            let mut prior: Vec<Vec<Pat>> = caught
                                .prior_rows
                                .get(&label)
                                .map_or_default(|(_, rows)| rows.clone());
                            if let Some((_, intra)) = arm_groups.get(&label) {
                                prior.extend(intra.iter().cloned());
                            }
                            let redundant = caught.all
                                || arm_all
                                || self
                                    .useful_at(
                                        &prior,
                                        slice::from_ref(&pat),
                                        slice::from_ref(&err_ty),
                                        &Coverage::new(self),
                                    )
                                    .is_none();
                            if redundant {
                                self.warning(
                                    codes::T010,
                                    span,
                                    "this error pattern is never reached: an earlier pattern already matches every value it matches",
                                );
                            }
                            let entry = arm_groups.entry(label.clone()).or_insert_with(|| {
                                arm_order.push(label);
                                (err_ty.clone(), Vec::new())
                            });
                            entry.1.push(vec![pat]);
                        }
                        None if err_ty == Type::Error => {}
                        None => {
                            let shown = self.show(&err_ty);
                            self.error(
                                codes::E007,
                                span,
                                format!(
                                    "a handler matches errors declared with `type error`, but this pattern has type `{shown}`"
                                ),
                            );
                        }
                    }
                }
            }
        }

        if !guarded {
            if arm_all {
                caught.all = true;
            }
            for label in arm_order {
                let (err_ty, pats) = arm_groups
                    .remove(&label)
                    .expect("label recorded in arm_order");
                let covers = self
                    .useful_at(
                        &pats,
                        &[Pat::Wild],
                        slice::from_ref(&err_ty),
                        &Coverage::new(self),
                    )
                    .is_none();
                if covers && !caught.handled.iter().any(|(l, _)| *l == label) {
                    caught.handled.push((label.clone(), err_ty.clone()));
                }
                let prior = caught
                    .prior_rows
                    .entry(label)
                    .or_insert_with(|| (err_ty, Vec::new()));
                prior.1.extend(pats);
            }
        }
    }

    fn record_error_coverage(
        &mut self,
        label: &Elem,
        error: Type,
        pats: &[Pat],
        span: Span,
        guarded: bool,
        caught: &mut Caught,
    ) {
        if let Some((prev_ty, _)) = caught.prior_rows.get(label)
            && let Err(mismatch) = self.unify(&error, prev_ty)
        {
            self.mismatch(&mismatch, &error, prev_ty, span);
        }
        let prior = caught
            .prior_rows
            .get(label)
            .map_or(&[][..], |(_, rows)| rows.as_slice());
        if caught.all
            || pats.iter().all(|pat| {
                self.useful_at(
                    prior,
                    slice::from_ref(pat),
                    slice::from_ref(&error),
                    &Coverage::new(self),
                )
                .is_none()
            })
        {
            self.warning(
                codes::T010,
                span,
                "this arm is never reached: the arms above match every value it matches",
            );
        }
        if guarded {
            return;
        }
        let arm_rows: Vec<Vec<Pat>> = pats.iter().cloned().map(|p| vec![p]).collect();
        let covers = self
            .useful_at(
                &arm_rows,
                &[Pat::Wild],
                slice::from_ref(&error),
                &Coverage::new(self),
            )
            .is_none();
        if covers && !caught.handled.iter().any(|(l, _)| l == label) {
            caught.handled.push((label.clone(), error.clone()));
        }
        let entry = caught
            .prior_rows
            .entry(label.clone())
            .or_insert_with(|| (error, Vec::new()));
        entry.1.extend(arm_rows);
    }

    fn multi_error_alias_type(
        &mut self,
        outcomes: &[ErrorAltOutcome],
        alias: &Node,
        catch_all_rows: &mut Vec<(Type, Span)>,
    ) -> Type {
        let mut entries: Vec<(Elem, Type)> = Vec::new();
        for outcome in outcomes {
            match outcome {
                ErrorAltOutcome::CatchAll { .. } => {
                    let every = self.store.fresh_error_row();
                    catch_all_rows.push((every.clone(), self.span(alias)));
                    return Type::app(Type::lang(Lang::Errors), every);
                }
                ErrorAltOutcome::Pattern { ty, .. } => {
                    let resolved = self.whnf(ty);
                    if let Some(label) = self.error_label(&resolved)
                        && !entries.iter().any(|(l, _)| l == &label)
                    {
                        entries.push((label, resolved));
                    }
                }
                ErrorAltOutcome::Invalid => {}
            }
        }
        if entries.len() == 1 {
            return entries.remove(0).1;
        }
        if entries.is_empty() {
            return Type::Error;
        }
        Row::sort_entries(&mut entries);
        Type::app(Type::lang(Lang::Errors), Type::Row(Row::closed(entries)))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ErrorArmMode {
    Try,
    Catch,
}

enum ErrorAltOutcome {
    Invalid,
    CatchAll { span: Span },
    Pattern { pat: Pat, ty: Type, span: Span },
}
