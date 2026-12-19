//! Shared budget and registration for preparation-synthesized Engine functions.
//!
//! Every preparation pass that appends synthesized functions to
//! [`Prepared::functions`] registers them here (or checks [`can_synth`] beside
//! its pass cap), so `engine::prepare`, `verify_bytecode`, and
//! `flick_vm::sandbox::verify_image` enforce one authoritative upper bound
//! (`MAX_SYNTH_FUNCTIONS`).

use std::sync::atomic::{AtomicU32, Ordering};

use flick_core::ir::memory::CodeId;

use super::opcode::{CompiledFunction, Prepared};

/// Hard cap on functions synthesized by closure specialization (`opt_closure_spec`).
pub const MAX_SPEC_FUNCTIONS: usize = 256;
/// Hard cap on direct multi-argument entry points (`opt_direct_call` + `opt_direct_pool`).
pub(super) const MAX_DIRECT_FUNCTIONS: usize = 256;
/// Hard cap on direct 2-argument comparator closures (`opt_direct_binary`).
pub(super) const MAX_BINARY_CLOSURE_FUNCTIONS: usize = 128;
/// Hard cap on scalarized argument/return entry points (`opt_scalarize_call` + `opt_scalarize_ret`).
pub(super) const MAX_SCALARIZED_FUNCTIONS: usize = 256;
/// Hard cap on dictionary-specialized workers and their direct methods (`opt_dict_spec`).
pub(super) const MAX_DICT_SPEC_FUNCTIONS: usize = 128;

/// Authoritative upper bound on total preparation-synthesized functions per
/// [`Prepared`] image, shared between preparation passes, bytecode verification,
/// and `.fvm` image verification.
pub const MAX_SYNTH_FUNCTIONS: usize = MAX_SPEC_FUNCTIONS
    + MAX_DIRECT_FUNCTIONS
    + MAX_BINARY_CLOSURE_FUNCTIONS
    + MAX_SCALARIZED_FUNCTIONS
    + MAX_DICT_SPEC_FUNCTIONS;

static SESSION_DIRECT_CODE_NEXT: AtomicU32 = AtomicU32::new(0xB000_0000);

/// Returns whether `prepared` has budget left for `count` more synthesized functions.
#[must_use]
pub(super) fn can_synth(prepared: &Prepared, count: usize) -> bool {
    prepared.spec_origins.len().saturating_add(count) <= MAX_SYNTH_FUNCTIONS
}

/// Appends a synthesized function to `prepared` and records its original source
/// function index in `prepared.spec_origins`.
pub(super) fn register_synth_function(
    prepared: &mut Prepared,
    func: CompiledFunction,
    origin_code: usize,
    session_mode: bool,
    next_ir: &mut CodeId,
) -> usize {
    debug_assert!(
        can_synth(prepared, 1),
        "synthesized function count {} would exceed MAX_SYNTH_FUNCTIONS ({MAX_SYNTH_FUNCTIONS})",
        prepared.spec_origins.len() + 1
    );
    let new_idx = prepared.functions.len();
    let syn_ir = if session_mode {
        SESSION_DIRECT_CODE_NEXT.fetch_add(1, Ordering::Relaxed)
    } else {
        let id = *next_ir;
        *next_ir = next_ir.saturating_add(1);
        id
    };
    let mut origin = origin_code;
    while let Some(&prev) = prepared.spec_origins.get(&origin) {
        origin = prev;
    }
    prepared.functions.push(func);
    prepared.ir_codes.push(syn_ir);
    prepared.code_indices.insert(syn_ir, new_idx);
    prepared.spec_origins.insert(new_idx, origin);
    new_idx
}
