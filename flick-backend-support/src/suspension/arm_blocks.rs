//! Block-level validation and tail-`resume` stripping for pure scalar handler arms.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::Pat;
use flick_ir::memory::{Block, CodeId, Exit, Instruction, Local, Operation, Program};

use super::DecisionReason;
use super::arm::reject_non_pure_scalar_op;

#[derive(Default, Clone)]
struct MatchState {
    pairs: BTreeMap<Local, Local>,
    flags: BTreeMap<Local, Local>,
    aliases: BTreeMap<Local, Local>,
}

impl MatchState {
    fn resolve(&self, mut local: Local) -> Local {
        while let Some(&next) = self.aliases.get(&local) {
            if next == local {
                break;
            }
            local = next;
        }
        local
    }

    fn is_skipped(&self, local: Local) -> bool {
        self.flags.contains_key(&local)
    }

    fn try_collapse_irrefutable(
        &mut self,
        binding: Local,
        value: &Operation,
        out_instrs: &mut Vec<Instruction>,
    ) -> bool {
        if let Operation::Match {
            object, pattern, ..
        } = value
            && matches!(pattern.as_ref(), Pat::Bind(_) | Pat::Wild)
        {
            let src = self.resolve(*object);
            // `Match` borrows `object` and produces an owned token for `binding`.
            // Representing `binding` as `src` therefore mints one `Dup(src)` here
            // and translates subsequent `Dup(binding)` / `Drop(binding)` into `src`,
            // keeping token balance exact even when `Drop(object)` precedes `Project(binding, 1)`.
            out_instrs.push(Instruction::Dup(src));
            self.pairs.insert(binding, src);
            self.aliases.insert(binding, src);
            return true;
        }
        if let Operation::Project {
            object, field: 0, ..
        } = value
            && self.pairs.contains_key(object)
        {
            self.flags.insert(binding, *object);
            return true;
        }
        if let Operation::Project {
            object, field: 1, ..
        } = value
            && let Some(&src) = self.pairs.get(object)
        {
            out_instrs.push(Instruction::Dup(src));
            self.aliases.insert(binding, src);
            return true;
        }
        false
    }
}

struct ControlCtx<'a> {
    program: &'a Program,
    inner_self: Option<Local>,
    resume_param: Local,
    fresh_arg_drop: Option<Local>,
    self_projects: &'a BTreeMap<(Local, usize), Local>,
}

/// Validates and strips the single tail `Apply(resume, val)` from an `OpClass::Control`
/// arm block, optionally rewriting projections of `inner_self` into `fresh_arg_drop`.
pub(crate) fn extract_control_resume_block(
    program: &Program,
    block: &Block,
    inner_self: Option<Local>,
    resume_param: Local,
    fresh_arg_drop: Option<Local>,
    self_projects: &BTreeMap<(Local, usize), Local>,
) -> Result<Block, DecisionReason> {
    let ctx = ControlCtx {
        program,
        inner_self,
        resume_param,
        fresh_arg_drop,
        self_projects,
    };
    let mut state = MatchState::default();
    extract_control_rec(block, &ctx, &mut state)
}

fn extract_control_rec(
    block: &Block,
    ctx: &ControlCtx<'_>,
    state: &mut MatchState,
) -> Result<Block, DecisionReason> {
    let mut out_instrs = Vec::with_capacity(block.instructions.len());
    let mut resumed: Option<(Local, Local)> = None;

    for instr in &block.instructions {
        if let Some((applied_binding, _)) = resumed {
            match instr {
                Instruction::Drop(l) if *l != applied_binding => {
                    let mapped = state.resolve(*l);
                    if Some(mapped) != ctx.inner_self
                        && mapped != ctx.resume_param
                        && !state.is_skipped(*l)
                    {
                        out_instrs.push(Instruction::Drop(mapped));
                    }
                    continue;
                }
                _ => return Err(DecisionReason::ArmWorkAfterResume),
            }
        }
        step_control_instr(instr, ctx, state, &mut out_instrs, &mut resumed)?;
    }

    finish_control_exit(&block.exit, ctx, state, out_instrs, resumed)
}

fn step_control_instr(
    instr: &Instruction,
    ctx: &ControlCtx<'_>,
    state: &mut MatchState,
    out_instrs: &mut Vec<Instruction>,
    resumed: &mut Option<(Local, Local)>,
) -> Result<(), DecisionReason> {
    match instr {
        Instruction::Dup(l) => {
            if *l == ctx.resume_param {
                return Err(DecisionReason::ArmMultipleOrEscapingResume);
            }
            if Some(*l) != ctx.inner_self && !state.is_skipped(*l) {
                out_instrs.push(Instruction::Dup(state.resolve(*l)));
            }
            Ok(())
        }
        Instruction::Drop(l) => {
            if *l == ctx.resume_param {
                return Err(DecisionReason::ArmMissingResume);
            }
            if Some(*l) != ctx.inner_self && !state.is_skipped(*l) {
                out_instrs.push(Instruction::Drop(state.resolve(*l)));
            }
            Ok(())
        }
        Instruction::Let { binding, value } => {
            if let Operation::Apply { function, argument } = value {
                if *function == ctx.resume_param {
                    if *argument == ctx.resume_param {
                        return Err(DecisionReason::ArmMultipleOrEscapingResume);
                    }
                    *resumed = Some((*binding, state.resolve(*argument)));
                    return Ok(());
                }
                if *argument == ctx.resume_param {
                    return Err(DecisionReason::ArmMultipleOrEscapingResume);
                }
                return Err(DecisionReason::ArmEffectfulOrNonScalar);
            }
            if op_mentions_local(value, ctx.resume_param) {
                return Err(DecisionReason::ArmMultipleOrEscapingResume);
            }
            if let Some(self_local) = ctx.inner_self
                && let Operation::Project { object, field, .. } = value
                && *object == self_local
            {
                let Some(&target_local) = ctx.self_projects.get(&(self_local, *field)) else {
                    return Err(DecisionReason::ArmUnsupportedCapturesOrSize);
                };
                out_instrs.push(Instruction::Dup(target_local));
                state.aliases.insert(*binding, target_local);
                return Ok(());
            }
            if state.try_collapse_irrefutable(*binding, value, out_instrs) {
                return Ok(());
            }
            if let Operation::Call { code, args } = value
                && is_pure_scalar_helper(ctx.program, *code)
            {
                out_instrs.push(Instruction::Let {
                    binding: *binding,
                    value: Operation::Call {
                        code: *code,
                        args: args.iter().map(|a| state.resolve(*a)).collect(),
                    },
                });
                return Ok(());
            }
            if let Some(reason) = reject_non_pure_scalar_op(value) {
                return Err(reason);
            }
            out_instrs.push(Instruction::Let {
                binding: *binding,
                value: remap_op_locals(value, state),
            });
            Ok(())
        }
    }
}

fn finish_control_exit(
    exit: &Exit,
    ctx: &ControlCtx<'_>,
    state: &mut MatchState,
    mut out_instrs: Vec<Instruction>,
    resumed: Option<(Local, Local)>,
) -> Result<Block, DecisionReason> {
    match exit {
        Exit::Return(ret_local) => {
            let Some((applied_binding, arg_local)) = resumed else {
                return Err(DecisionReason::ArmMissingResume);
            };
            if *ret_local != applied_binding {
                return Err(DecisionReason::ArmWorkAfterResume);
            }
            if let Some(drop_local) = ctx.fresh_arg_drop {
                out_instrs.push(Instruction::Drop(drop_local));
            }
            Ok(Block {
                instructions: out_instrs,
                exit: Exit::Return(arg_local),
            })
        }
        Exit::Branch {
            condition,
            then_,
            else_,
        } => {
            if resumed.is_some() {
                return Err(DecisionReason::ArmWorkAfterResume);
            }
            if *condition == ctx.resume_param {
                return Err(DecisionReason::ArmMultipleOrEscapingResume);
            }
            if state.flags.contains_key(condition) {
                let mut then_block = extract_control_rec(then_, ctx, state)?;
                out_instrs.extend(then_block.instructions);
                then_block.instructions = out_instrs;
                return Ok(then_block);
            }
            let cond = state.resolve(*condition);
            let mut then_state = state.clone();
            let mut else_state = state.clone();
            let then_block = extract_control_rec(then_, ctx, &mut then_state)?;
            let else_block = extract_control_rec(else_, ctx, &mut else_state)?;
            Ok(Block {
                instructions: out_instrs,
                exit: Exit::Branch {
                    condition: cond,
                    then_: Box::new(then_block),
                    else_: Box::new(else_block),
                },
            })
        }
    }
}

/// Validates and normalizes an `OpClass::Tail` arm block (`[self, arg]` or `[arg]`).
pub(crate) fn extract_pure_tail_block(
    program: &Program,
    block: &Block,
    self_param: Option<Local>,
) -> Result<Block, DecisionReason> {
    let mut state = MatchState::default();
    extract_pure_tail_rec(program, block, self_param, &mut state)
}

fn extract_pure_tail_rec(
    program: &Program,
    block: &Block,
    self_param: Option<Local>,
    state: &mut MatchState,
) -> Result<Block, DecisionReason> {
    let mut out_instrs = Vec::with_capacity(block.instructions.len());
    for instr in &block.instructions {
        match instr {
            Instruction::Dup(l) => {
                if Some(*l) != self_param && !state.is_skipped(*l) {
                    out_instrs.push(Instruction::Dup(state.resolve(*l)));
                }
            }
            Instruction::Drop(l) => {
                if Some(*l) != self_param && !state.is_skipped(*l) {
                    out_instrs.push(Instruction::Drop(state.resolve(*l)));
                }
            }
            Instruction::Let { binding, value } => {
                if let Some(sp) = self_param
                    && let Operation::Project { object, .. } = value
                    && *object == sp
                {
                    return Err(DecisionReason::ArmUnsupportedCapturesOrSize);
                }
                if state.try_collapse_irrefutable(*binding, value, &mut out_instrs) {
                    continue;
                }
                if let Operation::Call { code, args } = value
                    && is_pure_scalar_helper(program, *code)
                {
                    out_instrs.push(Instruction::Let {
                        binding: *binding,
                        value: Operation::Call {
                            code: *code,
                            args: args.iter().map(|a| state.resolve(*a)).collect(),
                        },
                    });
                    continue;
                }
                if let Some(reason) = reject_non_pure_scalar_op(value) {
                    return Err(reason);
                }
                out_instrs.push(Instruction::Let {
                    binding: *binding,
                    value: remap_op_locals(value, state),
                });
            }
        }
    }
    match &block.exit {
        Exit::Return(ret) => Ok(Block {
            instructions: out_instrs,
            exit: Exit::Return(state.resolve(*ret)),
        }),
        Exit::Branch {
            condition,
            then_,
            else_,
        } => {
            if state.flags.contains_key(condition) {
                let mut then_block = extract_pure_tail_rec(program, then_, self_param, state)?;
                out_instrs.extend(then_block.instructions);
                then_block.instructions = out_instrs;
                return Ok(then_block);
            }
            let cond = state.resolve(*condition);
            let mut then_state = state.clone();
            let mut else_state = state.clone();
            let then_block = extract_pure_tail_rec(program, then_, self_param, &mut then_state)?;
            let else_block = extract_pure_tail_rec(program, else_, self_param, &mut else_state)?;
            Ok(Block {
                instructions: out_instrs,
                exit: Exit::Branch {
                    condition: cond,
                    then_: Box::new(then_block),
                    else_: Box::new(else_block),
                },
            })
        }
    }
}

/// Checks whether a static helper function (e.g. a Perceus-lowered `if` join block)
/// is strictly acyclic, total, allocation-free, and pure scalar.
fn is_pure_scalar_helper(program: &Program, code: CodeId) -> bool {
    let mut visiting = BTreeSet::new();
    is_pure_scalar_fn_rec(program, code, &mut visiting, 0)
}

fn is_pure_scalar_fn_rec(
    program: &Program,
    code: CodeId,
    visiting: &mut BTreeSet<CodeId>,
    depth: usize,
) -> bool {
    if depth > 8 || !visiting.insert(code) {
        return false;
    }
    let ok = program
        .functions
        .get(&code)
        .is_some_and(|f| is_pure_scalar_block(program, &f.body, visiting, depth));
    visiting.remove(&code);
    ok
}

fn is_pure_scalar_block(
    program: &Program,
    block: &Block,
    visiting: &mut BTreeSet<CodeId>,
    depth: usize,
) -> bool {
    for instr in &block.instructions {
        let Instruction::Let { value, .. } = instr else {
            continue;
        };
        let ok = match value {
            Operation::Call { code, .. } => {
                is_pure_scalar_fn_rec(program, *code, visiting, depth + 1)
            }
            other => reject_non_pure_scalar_op(other).is_none(),
        };
        if !ok {
            return false;
        }
    }
    match &block.exit {
        Exit::Return(_) => true,
        Exit::Branch { then_, else_, .. } => {
            is_pure_scalar_block(program, then_, visiting, depth)
                && is_pure_scalar_block(program, else_, visiting, depth)
        }
    }
}

fn op_mentions_local(op: &Operation, target: Local) -> bool {
    op.consumed().contains(&target) || op.borrowed() == Some(target)
}

fn remap_op_locals(op: &Operation, state: &MatchState) -> Operation {
    match op {
        Operation::Binary { op, left, right } => Operation::Binary {
            op: *op,
            left: state.resolve(*left),
            right: state.resolve(*right),
        },
        Operation::Not(v) => Operation::Not(state.resolve(*v)),
        Operation::Neg { num, value } => Operation::Neg {
            num: *num,
            value: state.resolve(*value),
        },
        other => other.clone(),
    }
}
