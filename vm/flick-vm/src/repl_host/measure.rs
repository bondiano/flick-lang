//! Ephemeral measurement (`:alloc`, `:time`, `:profile`) on [`ReplHost`].

use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::{Name, Program};
use flick_core::repl::{PrintLimits, TypePrintContext};
use flick_core::types::Type;

use crate::session::{AllocReport, ProfileReport, TimeReport};

use super::ReplHost;

/// Inputs for ephemeral measurement (`:alloc`, `:time`, `:profile`).
pub struct MeasureRequest<'a> {
    pub program: &'a Program,
    pub entry: &'a Name,
    pub value_type: Option<&'a Type>,
    pub type_ctx: &'a TypePrintContext,
    pub limits: &'a PrintLimits,
    pub root: Option<&'a Name>,
    pub await_task: bool,
}

const ACTIVE_EVAL_MEASURE_ERR: &str =
    "cannot measure while another REPL phrase evaluation is active";

impl ReplHost {
    /// Evaluates one ephemeral expression on Reference and reports exact
    /// allocations, frees, FBIP reuse, RC ops, peak live objects, and leaks
    /// without mutating committed session bindings or globals.
    pub fn measure_alloc(
        &mut self,
        req: &MeasureRequest<'_>,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> Result<AllocReport, String> {
        if self.active.is_some() {
            return Err(ACTIVE_EVAL_MEASURE_ERR.to_owned());
        }
        Ok(self.session.measure_alloc(
            req.program,
            req.entry,
            req.value_type,
            req.type_ctx,
            req.limits,
            req.root,
            req.await_task,
            interrupt,
        ))
    }

    /// Evaluates one ephemeral expression on the Engine (falling back to
    /// Reference when handlers or Reference-only ops are present) and reports
    /// dispatch/frame/native-region metrics.
    pub fn measure_time(
        &mut self,
        req: &MeasureRequest<'_>,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> Result<TimeReport, String> {
        if self.active.is_some() {
            return Err(ACTIVE_EVAL_MEASURE_ERR.to_owned());
        }
        Ok(self.session.measure_time(
            req.program,
            req.entry,
            req.value_type,
            req.type_ctx,
            req.limits,
            req.root,
            req.await_task,
            interrupt,
        ))
    }

    /// Evaluates one ephemeral expression on the Engine with deterministic
    /// fixed-interval frame stack sampling (`:profile`).
    pub fn measure_profile(
        &mut self,
        req: &MeasureRequest<'_>,
        interval: Option<u64>,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> Result<ProfileReport, String> {
        if self.active.is_some() {
            return Err(ACTIVE_EVAL_MEASURE_ERR.to_owned());
        }
        Ok(self.session.measure_profile(
            req.program,
            req.entry,
            req.value_type,
            req.type_ctx,
            req.limits,
            req.root,
            req.await_task,
            interval,
            interrupt,
        ))
    }
}
