//! Which HTTP callbacks a worker VM may run: every function reachable from
//! the callback's code, its captures and the globals it reads performs only
//! operations a worker can do on its own private heap. Shared mutable state
//! (`Ref`s, lazy values, arenas), host services, console and clock access,
//! fibers and effects served by the owner's context keep a callback on the
//! owner VM. New instructions stay off the workers until listed here.

use std::mem;

use flick_core::ir::memory::{AsyncIntrinsic, HostServiceIntrinsic, Intrinsic};

use super::opcode::{Instr, PoolNodeKind, PoolVal, Prepared};

/// The request-local service the router provides on whichever VM runs the
/// request.
const ROUTE_SERVICE: &str = "Http.Router.RouteContext";

/// Checks the functions reachable from `roots`, function indices of
/// `image`; the first operation a worker cannot run otherwise.
pub(super) fn certify(
    image: &Prepared,
    roots: impl IntoIterator<Item = usize>,
) -> Result<(), &'static str> {
    let mut seen = vec![false; image.functions.len()];
    let mut pending: Vec<usize> = roots.into_iter().collect();
    while let Some(code) = pending.pop() {
        if mem::replace(&mut seen[code], true) {
            continue;
        }
        for instruction in &image.functions[code].instructions {
            match instruction {
                Instr::Call { code, .. }
                | Instr::TailCall { code, .. }
                | Instr::Closure { code, .. }
                | Instr::Task { code, .. }
                | Instr::Loop { code, .. }
                | Instr::FunctionBoundary { code, .. }
                | Instr::Within { code, .. }
                | Instr::WithOwnerEvidence { code, .. }
                | Instr::GenerateStrict { code, .. }
                | Instr::GenerateLazy { code, .. } => pending.push(*code),
                // A worker initializes the globals it reads itself, so their
                // initializers must be worker-safe too.
                Instr::Global { global, .. } => pending.push(image.globals[*global]),
                Instr::LoadPool { pool_id, .. } => {
                    push_pool_codes(image, *pool_id, &mut pending);
                }
                Instr::ClosureSpec(op) => {
                    pending.push(op.base_code);
                    pending.push(op.spec_code);
                    for &(g_idx, _) in &op.guard_globals {
                        pending.push(image.globals[g_idx]);
                    }
                }
                Instr::GuardInlined { callee, .. } => {
                    if let Some((_, expected_code)) = callee {
                        pending.push(*expected_code);
                    }
                }
                Instr::TryCall(op) => {
                    pending.push(op.body_code);
                    pending.push(op.callee_code);
                    pending.push(op.sel_code);
                    for &(g_idx, _) in &op.guard_globals {
                        pending.push(image.globals[g_idx]);
                    }
                }
                other => worker_safe(image, other)?,
            }
        }
    }
    Ok(())
}

fn push_val_code(v: &PoolVal, pending: &mut Vec<usize>, stack: &mut Vec<usize>) {
    match v {
        PoolVal::StaticClosure(code) => pending.push(*code),
        PoolVal::Node(child) => stack.push(*child),
        PoolVal::Immediate(_) | PoolVal::String(_) => {}
    }
}

fn push_pool_codes(image: &Prepared, root_id: usize, pending: &mut Vec<usize>) {
    let mut stack = vec![root_id];
    while let Some(id) = stack.pop() {
        let entry = &image.dict_pool[id];
        for &(g_idx, _) in &entry.guard_globals {
            pending.push(image.globals[g_idx]);
        }
        match &entry.kind {
            PoolNodeKind::Closure { code, captures } => {
                pending.push(*code);
                for c in captures {
                    push_val_code(c, pending, &mut stack);
                }
            }
            PoolNodeKind::Dictionary { entries } => {
                for (_, _, v) in entries {
                    push_val_code(v, pending, &mut stack);
                }
            }
            PoolNodeKind::Tagged { fields, dicts, .. } => {
                for v in fields.iter().chain(dicts.iter()) {
                    push_val_code(v, pending, &mut stack);
                }
            }
            PoolNodeKind::Record { fields } => {
                for (_, v) in fields {
                    push_val_code(v, pending, &mut stack);
                }
            }
        }
    }
}

fn worker_safe(image: &Prepared, instruction: &Instr) -> Result<(), &'static str> {
    if local(instruction) {
        return Ok(());
    }
    match instruction {
        Instr::Perform { op_id, .. }
        | Instr::PerformScalar { op_id, .. }
        | Instr::PerformUnitMemo { op_id, .. }
            if image.operations[*op_id].effect == ROUTE_SERVICE =>
        {
            Ok(())
        }
        Instr::Perform { .. } | Instr::PerformScalar { .. } | Instr::PerformUnitMemo { .. } => {
            Err("an effect operation of the owner's context")
        }
        Instr::HostService { .. } => Err("a host service"),
        Instr::HostIntrinsic { .. } => Err("console, clock, random or environment access"),
        Instr::Cli { .. } => Err("a command-line operation"),
        #[cfg(not(target_arch = "wasm32"))]
        Instr::NativeFfi { .. } => Err("a native C FFI call"),
        Instr::AsyncOp { .. } => Err("an operation that waits on timers, fibers or deferreds"),
        Instr::LayerOp { .. } => Err("a dynamic context or scope operation"),
        Instr::RefMake { .. }
        | Instr::RefGet { .. }
        | Instr::RefSet { .. }
        | Instr::RefModify { .. }
        | Instr::RefSame { .. } => Err("a `Ref`"),
        Instr::LazyMake { .. } | Instr::LazyForce { .. } => Err("a lazy value"),
        Instr::ArenaMake { .. } | Instr::ArenaAlloc { .. } | Instr::ArenaGet { .. } => {
            Err("an arena")
        }
        _ => Err("an operation not audited for workers"),
    }
}

/// Operations confined to the worker's own heap, frames and fiber.
/// Failure handling and masking stay within its fiber; what waits on timers,
/// other fibers or deferreds stays on the owner, so a worker never sleeps
/// while its sockets wait.
fn local(instruction: &Instr) -> bool {
    matches!(
        instruction,
        Instr::HostService {
            op: HostServiceIntrinsic::HttpRouteMatch,
            ..
        } | Instr::HostIntrinsic {
            kind: Intrinsic::Show,
            ..
        } | Instr::AsyncOp {
            op: AsyncIntrinsic::FailureInspect
                | AsyncIntrinsic::EffectCatchCause
                | AsyncIntrinsic::EffectOrDie
                | AsyncIntrinsic::EffectInterruptible
                | AsyncIntrinsic::EffectUninterruptibleMask
                | AsyncIntrinsic::EffectInterruptibleMask
                | AsyncIntrinsic::EffectEnsuring
                | AsyncIntrinsic::EffectOnExitPrimitive,
            ..
        } | Instr::Literal { .. }
            | Instr::String { .. }
            | Instr::BigInt { .. }
            | Instr::Label { .. }
            | Instr::ServiceTag { .. }
            | Instr::ReadOwnerEvidence { .. }
            | Instr::Dup { .. }
            | Instr::Move { .. }
            | Instr::Drop { .. }
            | Instr::Binary { .. }
            | Instr::Compute { .. }
            | Instr::Not { .. }
            | Instr::Neg { .. }
            | Instr::Primitive { .. }
            | Instr::StringPredicate { .. }
            | Instr::Construct { .. }
            | Instr::DropReuse { .. }
            | Instr::Reuse { .. }
            | Instr::ReuseRecord { .. }
            | Instr::BoxAggregate { .. }
            | Instr::UnboxBorrow { .. }
            | Instr::UnboxConsume { .. }
            | Instr::Project { .. }
            | Instr::ProjectOwned { .. }
            | Instr::UnpackOwned { .. }
            | Instr::Record { .. }
            | Instr::Field { .. }
            | Instr::FieldSlot { .. }
            | Instr::Update { .. }
            | Instr::Match { .. }
            | Instr::MatchFlag { .. }
            | Instr::MatchBranch { .. }
            | Instr::Apply { .. }
            | Instr::TailApply { .. }
            | Instr::Dictionary { .. }
            | Instr::Method { .. }
            | Instr::Structure { .. }
            | Instr::VarMake { .. }
            | Instr::VarGet { .. }
            | Instr::VarSet { .. }
            | Instr::ReadCell { .. }
            | Instr::WriteCell { .. }
            | Instr::UpdateCell { .. }
            | Instr::LoopExit { .. }
            | Instr::UnwrapOption { .. }
            | Instr::Try { .. }
            | Instr::Handle { .. }
            | Instr::ScopeRun { .. }
            | Instr::ScopeCurrent { .. }
            | Instr::ScopeAddFinalizer { .. }
            | Instr::ScopeAddFinalizerExit { .. }
            | Instr::ScopeAddClose { .. }
            | Instr::AcquireRelease { .. }
            | Instr::Bracket { .. }
            | Instr::Uninterruptible { .. }
            | Instr::Await { .. }
            | Instr::Yield { .. }
            | Instr::SeqOpen { .. }
            | Instr::SeqNext { .. }
            | Instr::SeqOfList { .. }
            | Instr::SeqToList { .. }
            | Instr::EffectExit { .. }
            | Instr::EffectCatchDefect { .. }
            | Instr::LayerSucceed { .. }
            | Instr::LayerMerge { .. }
            | Instr::LayerRun { .. }
            | Instr::Recovery { .. }
            | Instr::FromResult { .. }
            | Instr::Raise { .. }
            | Instr::Die { .. }
            | Instr::FailureRethrow { .. }
            | Instr::MatchFail
            | Instr::Return { .. }
            | Instr::ReturnUnit
            | Instr::Branch { .. }
            | Instr::CompareBranch { .. }
            | Instr::Jump { .. }
    )
}
