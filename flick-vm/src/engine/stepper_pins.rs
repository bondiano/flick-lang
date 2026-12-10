//! Exhaustive `CodeId` pinning collector for [`super::stepper::SuspendedEngine`].
//!
//! Ensures live hot swaps never reclaim IR code still referenced by active or
//! parked frames, unboxed [`RegVal::StaticClosure`] registers, handler
//! activations/invocations, continuations, generators, scope finalizers, or
//! unwind discards.

use std::collections::BTreeSet;

use flick_core::ir::memory::CodeId;

use super::machine::{End, Frame, LoopState, RegVal};
use super::machine_generators::GeneratorRun;
use super::machine_handlers::InstalledOperation;
use super::machine_scopes::{BracketOutcome, ClosingScopeState, Finalizer, ScopeOutcome};
use super::machine_unwind::{CapturedFrames, Discard, TransferNext};
use super::opcode::Prepared;
use super::stepper_state::EngineState;

fn pin_code(image: &Prepared, code: usize, out: &mut BTreeSet<CodeId>) {
    let mut cur = code;
    while let Some(&orig) = image.spec_origins.get(&cur) {
        cur = orig;
    }
    if let Some(&ir) = image.ir_codes.get(cur) {
        out.insert(ir);
    }
}

fn pin_reg(image: &Prepared, reg: &RegVal, out: &mut BTreeSet<CodeId>) {
    if let RegVal::StaticClosure(code) = reg {
        pin_code(image, *code, out);
    }
}

fn pin_opt_reg(image: &Prepared, reg: Option<&RegVal>, out: &mut BTreeSet<CodeId>) {
    if let Some(r) = reg {
        pin_reg(image, r, out);
    }
}

fn pin_regs(image: &Prepared, regs: &[Option<RegVal>], out: &mut BTreeSet<CodeId>) {
    for reg in regs.iter().flatten() {
        pin_reg(image, reg, out);
    }
}

fn pin_loop(image: &Prepared, state: &LoopState, out: &mut BTreeSet<CodeId>) {
    pin_code(image, state.code, out);
    for arg in &state.args {
        pin_reg(image, arg, out);
    }
}

fn pin_finalizer(image: &Prepared, fin: &Finalizer, out: &mut BTreeSet<CodeId>) {
    match fin {
        Finalizer::Task { task, .. } => pin_reg(image, task, out),
        Finalizer::WithCause { func, .. } | Finalizer::WithExit { func, .. } => {
            pin_reg(image, func, out);
        }
        Finalizer::Release { release_fn, .. } => pin_reg(image, release_fn, out),
        Finalizer::CloseChildOwner(_) | Finalizer::ReleaseMemo { .. } => {}
    }
}

fn pin_bracket_outcome(image: &Prepared, outcome: &BracketOutcome, out: &mut BTreeSet<CodeId>) {
    if let BracketOutcome::Success(reg) = outcome {
        pin_reg(image, reg, out);
    }
}

fn pin_closing_scope(image: &Prepared, state: &ClosingScopeState, out: &mut BTreeSet<CodeId>) {
    for fin in &state.remaining {
        pin_finalizer(image, fin, out);
    }
    match &state.outcome {
        ScopeOutcome::Normal { value, .. } => pin_reg(image, value, out),
        ScopeOutcome::Discard(discard) => pin_discard(image, discard, out),
        ScopeOutcome::ChildClose { parent, .. } => pin_closing_scope(image, parent, out),
        ScopeOutcome::Failure(_) => {}
    }
}

fn pin_end(image: &Prepared, end: &End, out: &mut BTreeSet<CodeId>) {
    match end {
        End::Loop(state) => pin_loop(image, state, out),
        End::Try { selector, .. } => pin_reg(image, selector, out),
        End::CatchDefect { handler, .. } | End::CatchCause { handler, .. } => {
            pin_reg(image, handler, out);
        }
        End::ClosingScope { state } => pin_closing_scope(image, state, out),
        End::AcquireRegister { release, .. } => pin_reg(image, release, out),
        End::BracketUse {
            use_fn, release_fn, ..
        } => {
            pin_reg(image, use_fn, out);
            pin_reg(image, release_fn, out);
        }
        End::BracketRelease { release_fn, .. } => pin_reg(image, release_fn, out),
        End::BracketFinish { outcome, .. }
        | End::EnsuringDone { outcome, .. }
        | End::OnExitRunFin { outcome, .. }
        | End::OnExitFinish { outcome, .. } => pin_bracket_outcome(image, outcome, out),
        End::EnsuringFinish { finalizer, .. } => pin_reg(image, finalizer, out),
        End::OnExitDecide { decide, .. } => pin_reg(image, decide, out),
        End::DiscardCleanupDone { paused, .. } | End::OnExitDiscardRunFin { paused, .. } => {
            pin_discard(image, paused, out);
        }
        End::RestoreMask { next, .. }
        | End::CachedComplete { next, .. }
        | End::WithServices { next, .. } => pin_end(image, next, out),
        End::Top
        | End::Store(_)
        | End::Global { .. }
        | End::Modify { .. }
        | End::CliStep { .. }
        | End::FunctionBoundary { .. }
        | End::GenerateStrict { .. }
        | End::GeneratorStep { .. }
        | End::LazyComplete { .. }
        | End::CaptureExit { .. }
        | End::RecoverySelection { .. }
        | End::RecoveryHelper { .. }
        | End::RecoveryBody { .. }
        | End::Handle { .. }
        | End::Discontinue { .. }
        | End::Invocation(_)
        | End::LayerRun { .. }
        | End::CloseScope { .. }
        | End::RestoreOwner { .. }
        | End::OrDie { .. }
        | End::TimedFinish { .. }
        | End::ProvideContext { .. }
        | End::RestoreFiberRef { .. }
        | End::RestoreOwnerEvidence { .. }
        | End::RestoreEnvRefs { .. }
        | End::RestoreRandom { .. }
        | End::LayerBuildFinish { .. }
        | End::DiscardFinalizer => {}
        #[cfg(not(target_arch = "wasm32"))]
        End::NativeCallback { .. } => {}
    }
}

fn pin_frames(image: &Prepared, frames: &[Frame], out: &mut BTreeSet<CodeId>) {
    for frame in frames {
        pin_code(image, frame.code, out);
        pin_end(image, &frame.end, out);
    }
}

fn pin_captured(image: &Prepared, captured: &CapturedFrames, out: &mut BTreeSet<CodeId>) {
    pin_frames(image, &captured.frames, out);
    pin_regs(image, &captured.registers, out);
}

fn pin_discard(image: &Prepared, discard: &Discard, out: &mut BTreeSet<CodeId>) {
    pin_captured(image, &discard.frames, out);
    match &discard.next {
        TransferNext::LoopContinue(state) => pin_loop(image, state, out),
        TransferNext::DeliverValue { value, .. } => pin_reg(image, value, out),
        TransferNext::Chain(inner) => pin_discard(image, inner, out),
        TransferNext::Invoke(_)
        | TransferNext::Raise
        | TransferNext::ReturnNone { .. }
        | TransferNext::DeliverNone { .. }
        | TransferNext::FinishGenerateStrict { .. }
        | TransferNext::ResumeRunning { .. }
        | TransferNext::FinishCutoff => {}
    }
}

fn pin_installed_ops(image: &Prepared, ops: &[InstalledOperation], out: &mut BTreeSet<CodeId>) {
    for op in ops {
        pin_reg(image, &op.function, out);
    }
}

pub(super) fn collect_pinned_codes(image: &Prepared, state: &EngineState) -> BTreeSet<CodeId> {
    let mut out = BTreeSet::new();
    for recipe in image.spec_recipes.values() {
        out.insert(recipe.base_ir_code);
    }
    pin_frames(image, &state.frames, &mut out);
    pin_regs(image, &state.registers, &mut out);
    pin_regs(image, &state.pool_cache, &mut out);
    pin_opt_reg(image, state.pending.as_ref(), &mut out);
    pin_opt_reg(image, state.pending_handler.as_ref(), &mut out);
    pin_opt_reg(image, state.top.as_ref(), &mut out);
    pin_installed_ops(image, &state.inherited_tail_ops, &mut out);
    for owner in &state.owners {
        for fin in &owner.finalizers {
            pin_finalizer(image, fin, &mut out);
        }
    }
    for act in state.activations.values() {
        pin_installed_ops(image, &act.operations, &mut out);
        pin_opt_reg(image, act.ret.as_ref(), &mut out);
        pin_opt_reg(image, act.errors.as_ref(), &mut out);
    }
    for inv in state.invocations.values() {
        pin_opt_reg(image, inv.callee.as_ref(), &mut out);
        for arg in &inv.arguments {
            pin_reg(image, arg, &mut out);
        }
    }
    for seg in state.segments.values() {
        pin_captured(image, &seg.frames, &mut out);
    }
    for slot in state.continuations.values() {
        if let Some(captured) = &slot.continuation {
            pin_captured(image, &captured.frames, &mut out);
        }
    }
    for gen_slot in state.generators.values() {
        match &gen_slot.run {
            GeneratorRun::Fresh { code, .. } => pin_code(image, *code, &mut out),
            GeneratorRun::Suspended { frames, .. } => pin_captured(image, frames, &mut out),
            GeneratorRun::Running | GeneratorRun::Done => {}
        }
    }
    if let Some(discard) = &state.discard {
        pin_discard(image, discard, &mut out);
    }
    for scope in state.closing_scopes.values() {
        pin_closing_scope(image, scope, &mut out);
    }
    for fiber in state.parked_fibers.values() {
        pin_frames(image, &fiber.frames, &mut out);
        pin_regs(image, &fiber.registers, &mut out);
        pin_opt_reg(image, fiber.pending.as_ref(), &mut out);
        pin_opt_reg(image, fiber.pending_handler.as_ref(), &mut out);
        pin_opt_reg(image, fiber.top.as_ref(), &mut out);
        pin_installed_ops(image, &fiber.inherited_tail_ops, &mut out);
        if let Some(discard) = &fiber.discard {
            pin_discard(image, discard, &mut out);
        }
    }
    out
}
