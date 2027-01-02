//! Arm suffixes are direct helpers, not copies of a source continuation.

use std::collections::{BTreeMap, BTreeSet};

#[cfg(not(target_arch = "wasm32"))]
use flick_ir::IrType;

use crate::ir::{Arm, ExprKind, Rep};

use super::match_in_place::{column_patterns, columns, reads_in_place, test_in_place};
use super::{
    CandidateShape, Code, CodeId, Env, Expr, Intrinsic, Local, Lower, LowerError, Operation, Param,
    Pat, Span, SpannedBlock, SpannedFunction, Stage, ValueRep, free, lookup, memory, reuse,
};

#[derive(Clone, Copy)]
pub(super) enum MatchMode {
    Ordinary,
    RecoverySelection,
}

/// What the arms of a match are tried on: one value, or the values of a tuple
/// that is not built.
struct Scrutinee {
    reps: Vec<ValueRep>,
    shape: CandidateShape,
}

struct Suffix {
    code: CodeId,
    names: Vec<String>,
    mode: MatchMode,
}

impl Suffix {
    fn call(
        &self,
        scrutinee: &[Local],
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        let mut args = scrutinee.to_vec();
        args.extend(
            self.names
                .iter()
                .map(|name| lookup(env, name, span))
                .collect::<Result<Vec<_>, _>>()?,
        );
        block.emit(
            Operation::Call {
                code: self.code,
                args,
            },
            span,
        )
    }
}

/// In the uniform cell representation only the tag and the fields matter.
/// In particular, `Result.map` can change the success type without changing `Err`.
/// Do not assume that for a specialized layout or a constructor with evidence.
fn returns_input(arm: &Arm, policy: &super::AggregatePolicy) -> bool {
    let Pat::Con(input, fields) = &arm.pat else {
        return false;
    };
    if arm.guard.is_some()
        || fields.is_empty()
        || fields.len() != input.arity
        || input.dicts != 0
        || input.rep != Rep::Tagged
        || !policy.instantiated_reps.is_empty()
        || !policy.instantiated_cell_layouts.is_empty()
        || !policy.type_cell_layouts.is_empty()
        || !policy.cell_layouts.is_empty()
    {
        return false;
    }
    let (head, args) = arm.body.pure_spine();
    let ExprKind::Con(output) = &head.kind else {
        return false;
    };
    // pattern_bindings already checked uniqueness. Compare in constructor
    // order, not the lexical order of the names in the match result.
    output.module == input.module
        && output.ty == input.ty
        && output.name == input.name
        && output.rep == input.rep
        && output.arity == input.arity
        && output.dicts == 0
        && args.len() == fields.len()
        && fields.iter().zip(args).all(|(field, arg)| {
            matches!((field, &arg.kind), (Pat::Bind(name), ExprKind::Local(local)) if name == local)
        })
}

impl Lower<'_> {
    pub(super) fn matching(
        &mut self,
        value: &Expr,
        arms: &[Arm],
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        if self.direct.active()
            && let Some(values) = columns(value, arms)
        {
            let locals = (values.iter())
                .map(|value| self.expr(value, env, block))
                .collect::<Result<Vec<_>, _>>()?;
            let mode = MatchMode::Ordinary;
            return self.matching_local(&locals, None, arms, env, block, span, mode);
        }
        let scrutinee =
            if let Some(unboxed) = self.try_fallback_boundary_call(value, env, block, true)? {
                unboxed
            } else {
                self.expr(value, env, block)?
            };
        self.matching_local(
            &[scrutinee],
            value.ty.as_ref(),
            arms,
            env,
            block,
            span,
            MatchMode::Ordinary,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn matching_local(
        &mut self,
        scrutinee: &[Local],
        scrut_ty: Option<&flick_ir::TypeRef>,
        arms: &[Arm],
        env: &Env,
        block: &mut Code,
        span: Span,
        mode: MatchMode,
    ) -> Result<Local, LowerError> {
        let code = self.reserve(span)?;
        let count = scrutinee.len();
        let mut terminal = Code::new((0u32..).take(count).collect());
        let operation = match mode {
            MatchMode::Ordinary => Operation::Intrinsic {
                kind: Intrinsic::MatchFail,
                args: vec![],
            },
            MatchMode::RecoverySelection => Operation::RecoveryResult { selected: None },
        };
        let failed = terminal.emit(operation, span)?;
        self.finish(code, &terminal.finish(failed))?;
        let mut suffix = Suffix {
            code,
            names: vec![],
            mode,
        };
        let scrutinee_rep = if arms.iter().any(|arm| {
            self.cx
                .aggregates
                .pattern_is_aggregate_in(&arm.pat, scrut_ty, self.current_in_fallback)
        }) {
            ValueRep::Aggregate
        } else {
            ValueRep::Cell
        };
        // a C struct scrutinee is never a reuse candidate
        #[cfg(not(target_arch = "wasm32"))]
        let scrutinee_rep = arms
            .iter()
            .find_map(|arm| match &arm.pat {
                Pat::Con(con, _) => self.cx.c_structs.value_rep(&con.module, &con.ty),
                _ => None,
            })
            .or_else(|| match scrut_ty.map(|ty| &**ty) {
                Some(IrType::Named { module, name, .. }) => {
                    self.cx.c_structs.value_rep(module, name)
                }
                _ => None,
            })
            .unwrap_or(scrutinee_rep);
        let subject = if count == 1 {
            Scrutinee {
                reps: vec![scrutinee_rep],
                shape: if scrutinee_rep.is_cell() {
                    reuse::arms_scrutinee_shape(arms.iter().map(|arm| &arm.pat))
                } else {
                    CandidateShape::Never
                },
            }
        } else {
            let arms: Vec<_> = (arms.iter())
                .map(|arm| column_patterns(&arm.pat, count))
                .collect();
            let packed = |column: usize| arms.iter().any(|arm| self.is_packed(arm[column]));
            Scrutinee {
                reps: (0..count)
                    .map(|column| {
                        if packed(column) {
                            ValueRep::Aggregate
                        } else {
                            ValueRep::Cell
                        }
                    })
                    .collect(),
                shape: CandidateShape::Unknown,
            }
        };
        for arm in arms.iter().rev() {
            let bindings = memory::pattern_bindings(&arm.pat)
                .map_err(|error| LowerError::Pattern { error, span })?;
            let mut needed = free(&arm.body);
            if let Some(guard) = &arm.guard {
                needed.extend(free(guard));
            }
            for name in &bindings {
                needed.remove(name);
            }
            needed.extend(suffix.names.iter().cloned());
            suffix = self.match_arm(arm, needed, &bindings, &suffix, &subject, span)?;
        }
        suffix.call(scrutinee, env, block, span)
    }

    #[allow(clippy::too_many_arguments)]
    fn match_arm(
        &mut self,
        arm: &Arm,
        needed: BTreeSet<String>,
        bindings: &[String],
        suffix: &Suffix,
        subject: &Scrutinee,
        span: Span,
    ) -> Result<Suffix, LowerError> {
        let names: Vec<_> = needed.into_iter().collect();
        let count = subject.reps.len();
        let params = (0..count + names.len())
            .map(|index| u32::try_from(index).map_err(|_| LowerError::Limit(span)))
            .collect::<Result<Vec<_>, _>>()?;
        let outer: Env = names
            .iter()
            .cloned()
            .zip(params.iter().copied().skip(count))
            .collect();
        let mut block = Code::new(params.clone());
        Lower::name_env(&outer, &mut block);
        let mut inside = outer.clone();
        let forward = matches!(suffix.mode, MatchMode::Ordinary)
            && subject.reps == [ValueRep::Cell]
            && self.cx.enable_reuse
            && self.optimize_body()
            && returns_input(arm, &self.cx.aggregates);
        let (condition, success) = if forward {
            let condition = test_in_place(&[&arm.pat], &subject.reps, &mut block, span)?;
            (condition, block.successor())
        } else if self.direct.active() && reads_in_place(&arm.pat) {
            let patterns = column_patterns(&arm.pat, count);
            let condition = test_in_place(&patterns, &subject.reps, &mut block, span)?;
            let mut success = block.successor();
            for (pattern, &value) in patterns.into_iter().zip(&params) {
                self.bind_in_place(pattern, value, &mut inside, &mut success, span)?;
            }
            for name in bindings {
                success.name(inside[name], name);
            }
            (condition, success)
        } else {
            let matched = block.emit(
                Operation::Match {
                    object: 0,
                    pattern: Box::new(arm.pat.clone()),
                    rep: subject.reps[0],
                },
                span,
            )?;
            let part = |field| Operation::Project {
                object: matched,
                field,
                rep: ValueRep::Cell,
            };
            let condition = block.emit(part(0), span)?;
            let mut success = block.successor();
            for (index, name) in bindings.iter().enumerate() {
                let field = index.checked_add(1).ok_or(LowerError::Limit(span))?;
                let value = success.emit(part(field), span)?;
                success.name(value, name);
                inside.insert(name.clone(), value);
            }
            (condition, success)
        };
        for (name, ty) in &arm.binder_types {
            self.debug_types.insert(name.clone(), ty.clone());
        }
        let subjects = &params[..count];
        let yes = if forward {
            // The tag test borrows the input. The arm owns one token for it,
            // so returning that token needs neither projections nor a copy.
            success.finish(subjects[0]).body
        } else {
            self.guarded_arm(arm, &inside, (subjects, &outer), success, suffix, span)?
        };
        let mut no = block.successor();
        let fallback = suffix.call(subjects, &outer, &mut no, span)?;
        let code = self.reserve(span)?;
        let mut hints = BTreeMap::new();
        if subject.shape != CandidateShape::Unknown {
            hints.insert(0, subject.shape.clone());
        }
        self.finish_with_hints(
            code,
            &SpannedFunction {
                params,
                body: block.branch(condition, yes, no.finish(fallback).body),
            },
            &hints,
        )?;
        Ok(Suffix {
            code,
            names,
            mode: suffix.mode,
        })
    }

    fn guarded_arm(
        &mut self,
        arm: &Arm,
        inside: &Env,
        (subjects, outer): (&[Local], &Env),
        mut block: Code,
        suffix: &Suffix,
        span: Span,
    ) -> Result<SpannedBlock, LowerError> {
        let Some(guard) = &arm.guard else {
            return self.matched_body_block(arm, inside, block, suffix.mode, span);
        };
        let condition = self.expr(guard, inside, &mut block)?;
        let yes = self.matched_body_block(arm, inside, block.successor(), suffix.mode, span)?;
        let mut no = block.successor();
        // The successful pattern may shadow an outer name. A false guard
        // resumes the suffix with the original environment, not its bindings.
        let fallback = suffix.call(subjects, outer, &mut no, span)?;
        Ok(block.branch(condition, yes, no.finish(fallback).body))
    }
    fn matched_body_block(
        &mut self,
        arm: &Arm,
        inside: &Env,
        mut block: Code,
        mode: MatchMode,
        span: Span,
    ) -> Result<SpannedBlock, LowerError> {
        match mode {
            MatchMode::Ordinary => self.expr_tail(&arm.body, inside, block),
            MatchMode::RecoverySelection => {
                let value = self.recovery_body(arm, inside, &mut block, span)?;
                Ok(block.finish(value).body)
            }
        }
    }

    #[inline(never)]
    fn recovery_body(
        &mut self,
        arm: &Arm,
        inside: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        let selected = self.lambda(
            &[Param {
                pat: Pat::Wild,
                stage: Stage::Pure,
                ty: None,
                binder_types: Vec::new(),
            }],
            &arm.body,
            inside,
            None,
            block,
            span,
        )?;
        block.emit(
            Operation::RecoveryResult {
                selected: Some(selected),
            },
            span,
        )
    }
}
