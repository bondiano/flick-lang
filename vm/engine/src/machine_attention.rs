//! Single `u32` attention bitmask guarding every Engine slow-path condition.
//!
//! All control-plane state checked by the Engine dispatch loops lives private
//! inside [`AttentionState`] so mutations cannot drift out of sync with
//! `mask`. When `(attn.mask() & loop_mask) == 0`, the Engine enters the tight
//! batched inner loop without polling pending closures, unwinding, fibers,
//! sandbox limits, or debugger hooks on every instruction.

use std::mem;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_vm_core::debug::DebugRun;
use flick_vm_core::flat::{FlatCause, FlatVal};

use super::machine_state::{Discard, FiberContext, PendingProvideResult, RegVal};

pub(super) const ATTN_PENDING_RESUME_CLOSE: u32 = 1 << 0;
pub(super) const ATTN_PENDING_PROVIDE_RESULT: u32 = 1 << 1;
pub(super) const ATTN_PENDING_LAYER_BUILD: u32 = 1 << 2;
pub(super) const ATTN_FAILURE: u32 = 1 << 3;
pub(super) const ATTN_DISCARD: u32 = 1 << 4;
pub(super) const ATTN_READY: u32 = 1 << 5;
pub(super) const ATTN_TOP: u32 = 1 << 6;
pub(super) const ATTN_INTERRUPT: u32 = 1 << 7;
pub(super) const ATTN_EXTERNAL_INTERRUPT: u32 = 1 << 8;
pub(super) const ATTN_SANDBOX_LIMITS: u32 = 1 << 9;
pub(super) const ATTN_DEBUG: u32 = 1 << 10;
pub(super) const ATTN_IDLE_YIELD: u32 = 1 << 11;

/// Attention bits that force slow-path handling in `run_loop::<false>()` and `run_slice()`.
/// Neither loop polls `external_interrupt` per instruction.
pub(super) const ATTN_MASK_RUN_LOOP: u32 = !ATTN_EXTERNAL_INTERRUPT;

/// Attention bits that force slow-path handling in `run_steps()`.
pub(super) const ATTN_MASK_STEP_LOOP: u32 = !0;

/// Encapsulates all slow-path flags alongside a single `u32` bitmask.
#[derive(Default)]
pub(super) struct AttentionState {
    mask: u32,
    pending_resume_close: Option<usize>,
    pending_provide_result: Option<PendingProvideResult>,
    pending_layer_build: Option<(FlatVal, usize, usize)>,
    failure: Option<FlatCause>,
    discard: Option<Discard>,
    ready: Option<usize>,
    top: Option<FlatVal>,
    interrupt_requested: Option<u64>,
    external_interrupt: Option<Arc<AtomicBool>>,
    debug: Option<Box<DebugRun>>,
    idle_yield: Option<bool>,
}

impl AttentionState {
    #[inline]
    pub(super) const fn mask(&self) -> u32 {
        self.mask
    }

    #[inline]
    fn set_bit(&mut self, bit: u32, on: bool) {
        if on {
            self.mask |= bit;
        } else {
            self.mask &= !bit;
        }
    }

    #[inline]
    pub(super) fn set_sandbox_limits(&mut self, active: bool) {
        self.set_bit(ATTN_SANDBOX_LIMITS, active);
    }

    /// Recomputes the exact expected bitmask from the underlying fields plus
    /// `sandbox_limits`, used for `debug_assert_eq!` verification at slow-path
    /// entries and after bulk context swaps.
    pub(super) fn compute_mask(&self, sandbox_limits: bool) -> u32 {
        let mut mask = 0;
        if self.pending_resume_close.is_some() {
            mask |= ATTN_PENDING_RESUME_CLOSE;
        }
        if self.pending_provide_result.is_some() {
            mask |= ATTN_PENDING_PROVIDE_RESULT;
        }
        if self.pending_layer_build.is_some() {
            mask |= ATTN_PENDING_LAYER_BUILD;
        }
        if self.failure.is_some() {
            mask |= ATTN_FAILURE;
        }
        if self.discard.is_some() {
            mask |= ATTN_DISCARD;
        }
        if self.ready.is_some() {
            mask |= ATTN_READY;
        }
        if self.top.is_some() {
            mask |= ATTN_TOP;
        }
        if self.interrupt_requested.is_some() {
            mask |= ATTN_INTERRUPT;
        }
        if self.external_interrupt.is_some() {
            mask |= ATTN_EXTERNAL_INTERRUPT;
        }
        if sandbox_limits {
            mask |= ATTN_SANDBOX_LIMITS;
        }
        if self.debug.is_some() {
            mask |= ATTN_DEBUG;
        }
        if self.idle_yield.is_some() {
            mask |= ATTN_IDLE_YIELD;
        }
        mask
    }

    pub(super) fn refresh(&mut self, sandbox_limits: bool) {
        self.mask = self.compute_mask(sandbox_limits);
    }

    // ---- pending_resume_close ----

    #[inline]
    pub(super) const fn pending_resume_close(&self) -> Option<usize> {
        self.pending_resume_close
    }

    #[inline]
    pub(super) fn set_pending_resume_close(&mut self, owner: Option<usize>) {
        self.pending_resume_close = owner;
        self.set_bit(ATTN_PENDING_RESUME_CLOSE, owner.is_some());
    }

    #[inline]
    pub(super) fn take_pending_resume_close(&mut self) -> Option<usize> {
        let val = self.pending_resume_close.take();
        self.mask &= !ATTN_PENDING_RESUME_CLOSE;
        val
    }

    // ---- pending_provide_result ----

    #[inline]
    pub(super) fn set_pending_provide_result(&mut self, res: Option<PendingProvideResult>) {
        self.set_bit(ATTN_PENDING_PROVIDE_RESULT, res.is_some());
        self.pending_provide_result = res;
    }

    #[inline]
    pub(super) fn take_pending_provide_result(&mut self) -> Option<PendingProvideResult> {
        let val = self.pending_provide_result.take();
        self.mask &= !ATTN_PENDING_PROVIDE_RESULT;
        val
    }

    // ---- pending_layer_build ----

    #[inline]
    pub(super) fn set_pending_layer_build(&mut self, build: Option<(FlatVal, usize, usize)>) {
        self.set_bit(ATTN_PENDING_LAYER_BUILD, build.is_some());
        self.pending_layer_build = build;
    }

    #[inline]
    pub(super) fn take_pending_layer_build(&mut self) -> Option<(FlatVal, usize, usize)> {
        let val = self.pending_layer_build.take();
        self.mask &= !ATTN_PENDING_LAYER_BUILD;
        val
    }

    #[inline]
    pub(super) const fn has_pending_async_work(&self) -> bool {
        (self.mask
            & (ATTN_PENDING_RESUME_CLOSE | ATTN_PENDING_PROVIDE_RESULT | ATTN_PENDING_LAYER_BUILD))
            != 0
    }

    // ---- failure ----

    #[inline]
    pub(super) const fn has_failure(&self) -> bool {
        self.failure.is_some()
    }

    #[inline]
    pub(super) const fn failure(&self) -> Option<&FlatCause> {
        self.failure.as_ref()
    }

    #[inline]
    pub(super) fn set_failure(&mut self, cause: FlatCause) {
        self.failure = Some(cause);
        self.mask |= ATTN_FAILURE;
    }

    #[inline]
    pub(super) fn set_failure_opt(&mut self, cause: Option<FlatCause>) {
        self.set_bit(ATTN_FAILURE, cause.is_some());
        self.failure = cause;
    }

    #[inline]
    pub(super) fn replace_failure(&mut self, cause: FlatCause) -> Option<FlatCause> {
        self.mask |= ATTN_FAILURE;
        self.failure.replace(cause)
    }

    #[inline]
    pub(super) fn take_failure(&mut self) -> Option<FlatCause> {
        let val = self.failure.take();
        self.mask &= !ATTN_FAILURE;
        val
    }

    #[inline]
    pub(super) fn failure_and_elected_mut<'a>(
        &'a mut self,
        elected: &'a mut bool,
    ) -> (&'a mut Option<FlatCause>, &'a mut bool) {
        (&mut self.failure, elected)
    }

    #[inline]
    pub(super) fn sync_failure_bit(&mut self) {
        self.set_bit(ATTN_FAILURE, self.failure.is_some());
    }

    // ---- discard ----

    #[inline]
    pub(super) const fn has_discard(&self) -> bool {
        self.discard.is_some()
    }

    #[inline]
    pub(super) const fn discard(&self) -> Option<&Discard> {
        self.discard.as_ref()
    }

    #[inline]
    pub(super) fn discard_mut(&mut self) -> Option<&mut Discard> {
        self.discard.as_mut()
    }

    #[inline]
    pub(super) fn set_discard(&mut self, discard: Discard) {
        self.discard = Some(discard);
        self.mask |= ATTN_DISCARD;
    }

    #[inline]
    pub(super) fn set_discard_opt(&mut self, discard: Option<Discard>) {
        self.set_bit(ATTN_DISCARD, discard.is_some());
        self.discard = discard;
    }

    #[inline]
    pub(super) fn take_discard(&mut self) -> Option<Discard> {
        let val = self.discard.take();
        self.mask &= !ATTN_DISCARD;
        val
    }

    // ---- ready ----

    #[inline]
    pub(super) const fn has_ready(&self) -> bool {
        self.ready.is_some()
    }

    #[inline]
    pub(super) const fn ready(&self) -> Option<usize> {
        self.ready
    }

    #[inline]
    pub(super) fn set_ready(&mut self, id: usize) {
        self.ready = Some(id);
        self.mask |= ATTN_READY;
    }

    #[inline]
    pub(super) fn set_ready_opt(&mut self, id: Option<usize>) {
        self.set_bit(ATTN_READY, id.is_some());
        self.ready = id;
    }

    #[inline]
    pub(super) fn take_ready(&mut self) -> Option<usize> {
        let val = self.ready.take();
        self.mask &= !ATTN_READY;
        val
    }

    // ---- top ----

    #[inline]
    pub(super) const fn has_top(&self) -> bool {
        self.top.is_some()
    }

    #[inline]
    pub(super) const fn top(&self) -> Option<&RegVal> {
        self.top.as_ref()
    }

    #[inline]
    pub(super) fn set_top(&mut self, reg: RegVal) {
        self.top = Some(reg);
        self.mask |= ATTN_TOP;
    }

    #[inline]
    pub(super) fn set_top_opt(&mut self, reg: Option<RegVal>) {
        self.set_bit(ATTN_TOP, reg.is_some());
        self.top = reg;
    }

    #[inline]
    pub(super) fn take_top(&mut self) -> Option<RegVal> {
        let val = self.top.take();
        self.mask &= !ATTN_TOP;
        val
    }

    // ---- interrupt_requested ----

    #[inline]
    pub(super) const fn interrupt_requested(&self) -> Option<u64> {
        self.interrupt_requested
    }

    #[inline]
    pub(super) fn set_interrupt_requested(&mut self, req: Option<u64>) {
        self.interrupt_requested = req;
        self.set_bit(ATTN_INTERRUPT, req.is_some());
    }

    #[inline]
    pub(super) fn request_interrupt_if_none(&mut self, by: u64) {
        self.interrupt_requested.get_or_insert(by);
        self.mask |= ATTN_INTERRUPT;
    }

    // ---- external_interrupt ----

    #[inline]
    pub(super) const fn external_interrupt(&self) -> Option<&Arc<AtomicBool>> {
        self.external_interrupt.as_ref()
    }

    #[inline]
    pub(super) fn set_external_interrupt(&mut self, flag: Option<Arc<AtomicBool>>) {
        self.set_bit(ATTN_EXTERNAL_INTERRUPT, flag.is_some());
        self.external_interrupt = flag;
    }

    #[inline]
    pub(super) fn take_external_interrupt(&mut self) -> Option<Arc<AtomicBool>> {
        let val = self.external_interrupt.take();
        self.mask &= !ATTN_EXTERNAL_INTERRUPT;
        val
    }

    // ---- debug ----

    #[inline]
    pub(super) const fn has_debug(&self) -> bool {
        self.debug.is_some()
    }

    #[inline]
    pub(super) fn debug(&self) -> Option<&DebugRun> {
        self.debug.as_deref()
    }

    #[inline]
    pub(super) fn debug_mut(&mut self) -> Option<&mut DebugRun> {
        self.debug.as_deref_mut()
    }

    #[inline]
    pub(super) fn set_debug(&mut self, run: Option<Box<DebugRun>>) {
        self.set_bit(ATTN_DEBUG, run.is_some());
        self.debug = run;
    }

    #[inline]
    pub(super) fn take_debug(&mut self) -> Option<Box<DebugRun>> {
        let val = self.debug.take();
        self.mask &= !ATTN_DEBUG;
        val
    }

    // ---- idle_yield ----

    #[inline]
    pub(super) const fn has_idle_yield(&self) -> bool {
        self.idle_yield.is_some()
    }

    #[inline]
    pub(super) const fn idle_yield(&self) -> Option<bool> {
        self.idle_yield
    }

    #[inline]
    pub(super) fn set_idle_yield(&mut self, val: Option<bool>) {
        self.idle_yield = val;
        self.set_bit(ATTN_IDLE_YIELD, val.is_some());
    }

    #[inline]
    pub(super) fn take_idle_yield(&mut self) -> Option<bool> {
        let val = self.idle_yield.take();
        self.mask &= !ATTN_IDLE_YIELD;
        val
    }

    // ---- fiber swap ----

    pub(super) fn swap_fiber(&mut self, ctx: &mut FiberContext, sandbox_limits: bool) {
        mem::swap(&mut self.discard, &mut ctx.discard);
        mem::swap(&mut self.ready, &mut ctx.ready);
        mem::swap(&mut self.failure, &mut ctx.failure);
        mem::swap(&mut self.top, &mut ctx.top);
        mem::swap(&mut self.interrupt_requested, &mut ctx.interrupt_requested);
        mem::swap(
            &mut self.pending_resume_close,
            &mut ctx.pending_resume_close,
        );
        mem::swap(
            &mut self.pending_provide_result,
            &mut ctx.pending_provide_result,
        );
        mem::swap(&mut self.pending_layer_build, &mut ctx.pending_layer_build);
        self.refresh(sandbox_limits);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use flick_vm_core::flat::UNKNOWN_TABLE_IDX;
    use std::sync::atomic::AtomicBool;

    #[test]
    fn attention_bits_stay_synced_with_state_transitions() {
        let mut attn = AttentionState::default();
        assert_eq!(attn.mask(), 0);
        assert_eq!(attn.mask(), attn.compute_mask(false));

        attn.set_pending_resume_close(Some(1));
        assert_eq!(attn.mask(), ATTN_PENDING_RESUME_CLOSE);
        assert!(attn.has_pending_async_work());
        assert_eq!(attn.take_pending_resume_close(), Some(1));
        assert_eq!(attn.mask(), 0);

        attn.set_ready(7);
        attn.set_top(FlatVal::static_closure(0, UNKNOWN_TABLE_IDX));
        attn.request_interrupt_if_none(2);
        attn.set_external_interrupt(Some(Arc::new(AtomicBool::new(false))));
        attn.set_idle_yield(Some(false));
        attn.set_sandbox_limits(true);
        assert_eq!(attn.mask(), attn.compute_mask(true));
        assert_ne!(attn.mask() & ATTN_MASK_RUN_LOOP, 0);
        assert_ne!(attn.mask() & ATTN_MASK_STEP_LOOP, 0);

        let _ = attn.take_ready();
        let _ = attn.take_top();
        attn.set_interrupt_requested(None);
        let _ = attn.take_idle_yield();
        attn.set_sandbox_limits(false);
        // Only external_interrupt remains: ignored by run_loop, observed by run_steps.
        assert_eq!(attn.mask(), ATTN_EXTERNAL_INTERRUPT);
        assert_eq!(attn.mask() & ATTN_MASK_RUN_LOOP, 0);
        assert_ne!(attn.mask() & ATTN_MASK_STEP_LOOP, 0);

        let _ = attn.take_external_interrupt();
        assert_eq!(attn.mask(), 0);
        assert_eq!(attn.mask(), attn.compute_mask(false));
    }
}
