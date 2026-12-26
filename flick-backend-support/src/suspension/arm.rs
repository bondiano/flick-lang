//! Recognizer for closed, pure, total, scalar `OpClass::Control` single-tail-`resume`
//! and `OpClass::Tail` handler arms over [`flick_ir::memory::Program`].
//!
//! Legality rules intentionally align with the VM Engine's scalar handler
//! invariants (`vm/engine/src/opt_scalar_handlers.rs`) and extend them to
//! `OpClass::Control` arms whose sole effect action is a single tail `resume`.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::memory::{
    Block, CodeId, Exit, Function, HandlerOperation, Instruction, Intrinsic, Local, Operation,
    Program,
};
use flick_ir::{BinOp, Lit, Num, OpClass, Pat};

use super::arm_blocks::{extract_control_resume_block, extract_pure_tail_block};
use super::{DecisionReason, SuspensionConfig};

/// Verified pure total scalar handler arm eligible for direct inline substitution.
#[derive(Debug, Clone, PartialEq)]
pub struct PureScalarArm {
    pub effect: String,
    pub op: String,
    pub class: OpClass,
    /// Outer arm closure `CodeId` (takes `[self, arg]`).
    pub outer_code: CodeId,
    /// Inner resume closure `CodeId` for `OpClass::Control` (takes `[self2, resume]`).
    pub inner_code: Option<CodeId>,
    /// Valid `CodeId` reported in `SuspensionClass::ClosedTailResume { arm_code, .. }`.
    pub arm_code: CodeId,
    /// Number of captured scalar locals forwarded from the handler installation site.
    pub capture_count: usize,
    /// Locals in the enclosing handler function that supply the arm's captured scalars.
    pub handler_captures: Vec<Local>,
    /// Pure scalar body extracted for direct call synthesis:
    /// parameters are `[capture_0, ..., capture_{k-1}, arg]`.
    pub body_params: Vec<Local>,
    /// Normalized pure scalar block returning the resumed/tail value directly
    /// (with the tail `Apply(resume, val)` already stripped).
    pub body: Block,
}

/// Checks whether `op` (bound to closure `(outer_code, handler_captures)`) is a
/// closed, pure, total, single-shot scalar tail-resume (or `OpClass::Tail`) arm.
pub(crate) fn recognize_pure_scalar_arm(
    program: &Program,
    effect: &str,
    op: &HandlerOperation,
    outer_code: CodeId,
    handler_captures: &[Local],
    config: &SuspensionConfig,
) -> Result<PureScalarArm, DecisionReason> {
    if op.dicts != 0 || op.arity != 1 {
        return Err(DecisionReason::ArmEffectfulOrNonScalar);
    }
    if !handler_captures.is_empty() {
        return Err(DecisionReason::ArmUnsupportedCapturesOrSize);
    }
    let Some(outer_fn) = program.functions.get(&outer_code) else {
        return Err(DecisionReason::ArmEffectfulOrNonScalar);
    };
    if outer_fn.params.len() != 2 {
        return Err(DecisionReason::ArmEffectfulOrNonScalar);
    }
    if count_block_instructions(&outer_fn.body) > config.max_arm_instructions {
        return Err(DecisionReason::ArmUnsupportedCapturesOrSize);
    }

    match op.class {
        OpClass::Tail => {
            let (self_param, arg_param) = (outer_fn.params[0], outer_fn.params[1]);
            if let Some((body_code, body_arg)) =
                match_tail_unary_forward(program, outer_fn, self_param, arg_param)
            {
                let body_fn = &program.functions[&body_code];
                if count_block_instructions(&body_fn.body) > config.max_arm_instructions {
                    return Err(DecisionReason::ArmUnsupportedCapturesOrSize);
                }
                let body = extract_pure_tail_block(program, &body_fn.body, None)?;
                return Ok(PureScalarArm {
                    effect: effect.to_owned(),
                    op: op.name.clone(),
                    class: OpClass::Tail,
                    outer_code,
                    inner_code: Some(body_code),
                    arm_code: body_code,
                    capture_count: 0,
                    handler_captures: Vec::new(),
                    body_params: vec![body_arg],
                    body,
                });
            }
            let body = extract_pure_tail_block(program, &outer_fn.body, Some(self_param))?;
            Ok(PureScalarArm {
                effect: effect.to_owned(),
                op: op.name.clone(),
                class: OpClass::Tail,
                outer_code,
                inner_code: None,
                arm_code: outer_code,
                capture_count: 0,
                handler_captures: Vec::new(),
                body_params: vec![arg_param],
                body,
            })
        }
        OpClass::Control => {
            recognize_control_tail_resume(program, effect, op, outer_code, outer_fn, config)
        }
        OpClass::Abort => Err(DecisionReason::ArmMissingResume),
    }
}

fn recognize_control_tail_resume(
    program: &Program,
    effect: &str,
    op: &HandlerOperation,
    outer_code: CodeId,
    outer_fn: &Function,
    config: &SuspensionConfig,
) -> Result<PureScalarArm, DecisionReason> {
    let (self_param, arg_param) = (outer_fn.params[0], outer_fn.params[1]);
    let (inner_code, captured_arg_slot) =
        extract_control_outer_closure(&outer_fn.body, self_param, arg_param)?;
    let Some(inner_fn) = program.functions.get(&inner_code) else {
        return Err(DecisionReason::ArmEffectfulOrNonScalar);
    };
    if inner_fn.params.len() != 2 {
        return Err(DecisionReason::ArmEffectfulOrNonScalar);
    }
    let (inner_self, resume_param) = (inner_fn.params[0], inner_fn.params[1]);

    // Perceus lowers multi-stage control arms via a tiny capture-forwarding closure:
    // `[self1, resume] -> proj = self1.slot; drop(self1); call body_code(proj, resume)`.
    if let Some((body_code, body_arg, body_resume)) = match_control_forward_call(
        program,
        inner_fn,
        inner_self,
        resume_param,
        captured_arg_slot,
    ) {
        let body_fn = &program.functions[&body_code];
        if count_block_instructions(&body_fn.body) > config.max_arm_instructions {
            return Err(DecisionReason::ArmUnsupportedCapturesOrSize);
        }
        let stripped_body = extract_control_resume_block(
            program,
            &body_fn.body,
            None,
            body_resume,
            None,
            &BTreeMap::new(),
        )?;
        return Ok(PureScalarArm {
            effect: effect.to_owned(),
            op: op.name.clone(),
            class: OpClass::Control,
            outer_code,
            inner_code: Some(body_code),
            arm_code: body_code,
            capture_count: 0,
            handler_captures: Vec::new(),
            body_params: vec![body_arg],
            body: stripped_body,
        });
    }

    if count_block_instructions(&inner_fn.body) > config.max_arm_instructions {
        return Err(DecisionReason::ArmUnsupportedCapturesOrSize);
    }
    let fresh_arg_local = next_free_local(inner_fn);
    let mut self_projects = BTreeMap::new();
    self_projects.insert((inner_self, captured_arg_slot), fresh_arg_local);

    let stripped_body = extract_control_resume_block(
        program,
        &inner_fn.body,
        Some(inner_self),
        resume_param,
        Some(fresh_arg_local),
        &self_projects,
    )?;

    Ok(PureScalarArm {
        effect: effect.to_owned(),
        op: op.name.clone(),
        class: OpClass::Control,
        outer_code,
        inner_code: Some(inner_code),
        arm_code: inner_code,
        capture_count: 0,
        handler_captures: Vec::new(),
        body_params: vec![fresh_arg_local],
        body: stripped_body,
    })
}

/// Recognizes `[self0, arg] -> Drop(self0); Call { code, args: [arg] }; Return`.
fn match_tail_unary_forward(
    program: &Program,
    func: &Function,
    self_param: Local,
    arg_param: Local,
) -> Option<(CodeId, Local)> {
    let Exit::Return(ret) = func.body.exit else {
        return None;
    };
    let mut target: Option<(Local, CodeId)> = None;
    for instr in &func.body.instructions {
        match instr {
            Instruction::Drop(l) if *l == self_param => {}
            Instruction::Let {
                binding,
                value: Operation::Call { code, args },
            } if args.as_slice() == [arg_param] && target.is_none() => {
                target = Some((*binding, *code));
            }
            _ => return None,
        }
    }
    let (binding, body_code) = target?;
    if binding != ret {
        return None;
    }
    let body_fn = program.functions.get(&body_code)?;
    if body_fn.params.len() != 1 {
        return None;
    }
    Some((body_code, body_fn.params[0]))
}

/// Recognizes `[self1, resume] -> proj = Project(self1, slot); Drop(self1); Call(body, [proj, resume]); Return`.
fn match_control_forward_call(
    program: &Program,
    func: &Function,
    inner_self: Local,
    resume_param: Local,
    captured_arg_slot: usize,
) -> Option<(CodeId, Local, Local)> {
    let Exit::Return(ret) = func.body.exit else {
        return None;
    };
    let mut projected: Option<Local> = None;
    let mut target: Option<(Local, CodeId)> = None;
    for instr in &func.body.instructions {
        match instr {
            Instruction::Drop(l) if *l == inner_self => {}
            Instruction::Let {
                binding,
                value: Operation::Project { object, field, .. },
            } if *object == inner_self && *field == captured_arg_slot && projected.is_none() => {
                projected = Some(*binding);
            }
            Instruction::Let {
                binding,
                value: Operation::Call { code, args },
            } if target.is_none()
                && projected.is_some_and(|p| args.as_slice() == [p, resume_param]) =>
            {
                target = Some((*binding, *code));
            }
            _ => return None,
        }
    }
    let (binding, body_code) = target?;
    if binding != ret {
        return None;
    }
    let body_fn = program.functions.get(&body_code)?;
    if body_fn.params.len() != 2 {
        return None;
    }
    Some((body_code, body_fn.params[0], body_fn.params[1]))
}

/// Inspects the outer `[self0, arg]` function of a unary `OpClass::Control` arm
/// and extracts `(inner_code, arg_capture_field_index)`.
fn extract_control_outer_closure(
    block: &Block,
    self_param: Local,
    arg_param: Local,
) -> Result<(CodeId, usize), DecisionReason> {
    let mut arg_aliases: BTreeSet<Local> = BTreeSet::from([arg_param]);
    let mut closures: BTreeMap<Local, (CodeId, Vec<Local>)> = BTreeMap::new();
    let mut match_pairs: BTreeMap<Local, Local> = BTreeMap::new();
    let mut match_flags: BTreeMap<Local, Local> = BTreeMap::new();

    let mut cur = block;
    loop {
        for instr in &cur.instructions {
            match instr {
                Instruction::Dup(_) | Instruction::Drop(_) => {}
                Instruction::Let { binding, value } => match value {
                    Operation::Closure { code, captures } => {
                        closures.insert(*binding, (*code, captures.clone()));
                    }
                    Operation::Match {
                        object, pattern, ..
                    } if matches!(pattern.as_ref(), Pat::Bind(_) | Pat::Wild)
                        && arg_aliases.contains(object) =>
                    {
                        match_pairs.insert(*binding, *object);
                    }
                    Operation::Project {
                        object, field: 0, ..
                    } if match_pairs.contains_key(object) => {
                        match_flags.insert(*binding, *object);
                    }
                    Operation::Project {
                        object, field: 1, ..
                    } if match_pairs.contains_key(object) => {
                        arg_aliases.insert(*binding);
                    }
                    Operation::Project { object, .. } if *object == self_param => {
                        return Err(DecisionReason::ArmUnsupportedCapturesOrSize);
                    }
                    _ => return Err(DecisionReason::ArmEffectfulOrNonScalar),
                },
            }
        }
        match &cur.exit {
            Exit::Return(ret_local) => {
                let Some((inner_code, captures)) = closures.get(ret_local) else {
                    return Err(DecisionReason::ArmMissingResume);
                };
                if captures.len() != 1 || !arg_aliases.contains(&captures[0]) {
                    return Err(DecisionReason::ArmUnsupportedCapturesOrSize);
                }
                return Ok((*inner_code, 0));
            }
            Exit::Branch {
                condition, then_, ..
            } if match_flags.contains_key(condition) => {
                cur = then_;
            }
            Exit::Branch { .. } => return Err(DecisionReason::ArmEffectfulOrNonScalar),
        }
    }
}

/// Returns `Some(reason)` if `op` is NOT a pure, total, allocation-free scalar operation.
pub(crate) fn reject_non_pure_scalar_op(op: &Operation) -> Option<DecisionReason> {
    match op {
        Operation::Literal(lit) => match lit {
            Lit::Int(_)
            | Lit::Int8(_)
            | Lit::Int16(_)
            | Lit::Int64(_)
            | Lit::UInt8(_)
            | Lit::UInt16(_)
            | Lit::UInt32(_)
            | Lit::UInt64(_)
            | Lit::Float(_)
            | Lit::Float32(_)
            | Lit::Bool(_)
            | Lit::Unit => None,
            Lit::String(_) | Lit::BigInt(_) => Some(DecisionReason::ArmEffectfulOrNonScalar),
        },
        Operation::Binary { op, .. } => match op {
            BinOp::Arith(_, num) if *num != Num::BigInt => None,
            BinOp::Eq
            | BinOp::NotEq
            | BinOp::Same
            | BinOp::NotSame
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or => None,
            BinOp::Concat | BinOp::ListConcat | BinOp::Arith(_, _) => {
                Some(DecisionReason::ArmEffectfulOrNonScalar)
            }
        },
        Operation::Not(_) | Operation::Neg { .. } => None,
        Operation::Within { .. } => Some(DecisionReason::CleanupBoundaryPresent),
        Operation::Intrinsic { kind, .. } if is_cleanup_intrinsic(*kind) => {
            Some(DecisionReason::CleanupBoundaryPresent)
        }
        _ => Some(DecisionReason::ArmEffectfulOrNonScalar),
    }
}

pub(crate) fn is_cleanup_intrinsic(kind: Intrinsic) -> bool {
    matches!(
        kind,
        Intrinsic::ScopeRun
            | Intrinsic::ScopeAddFinalizer
            | Intrinsic::ScopeAddFinalizerExit
            | Intrinsic::ScopeAddClose
            | Intrinsic::AcquireRelease
            | Intrinsic::Bracket
            | Intrinsic::Uninterruptible
    )
}

pub(crate) fn count_block_instructions(block: &Block) -> usize {
    let mut n = block.instructions.len();
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        n += count_block_instructions(then_) + count_block_instructions(else_);
    }
    n
}

fn next_free_local(func: &Function) -> Local {
    let mut max_local = func.params.iter().copied().max().unwrap_or(0);
    collect_max_local(&func.body, &mut max_local);
    max_local.saturating_add(1)
}

fn collect_max_local(block: &Block, max_local: &mut Local) {
    for instr in &block.instructions {
        if let Instruction::Let { binding, .. } = instr {
            *max_local = (*max_local).max(*binding);
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_max_local(then_, max_local);
        collect_max_local(else_, max_local);
    }
}
