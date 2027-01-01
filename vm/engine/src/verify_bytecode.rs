//! Security verifier for Engine register bytecode ([`Prepared`]).
//!
//! Validates every structural invariant before Engine execution or future
//! native-region compilation:
//! - function / `ir_codes` / `code_indices` table consistency
//! - entry and global initializer indices (and zero-parameter initializers)
//! - register, local, and var/cell slot bounds (`< func.slots`)
//! - jump and branch target bounds (`< func.instructions.len()`)
//! - terminator presence at end of every function body
//! - tag, dictionary-field, loop, global, and interned operation indices
//! - static call, tail-call (`<= MAX_TAIL_ARGS`), loop, closure, and host-service arities
//! - handler frame invariants (operation IDs, unique op IDs per frame, return/error arms,
//!   non-overflowing invocation counts)

use std::collections::BTreeSet;
use std::{error, fmt};

use flick_core::ir::memory::{HostPrimitive, Intrinsic};

use crate::block_table::compute_block_lengths;
use crate::opcode::{CompiledFunction, Instr, Prepared};
use crate::verify_bytecode_instr::verify_instr;
use crate::verify_bytecode_opt_tables::verify_opt_tables;

/// Structured error returned when Engine register bytecode fails verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BytecodeVerifyError {
    pub function: Option<usize>,
    pub pc: Option<usize>,
    pub detail: String,
}

impl BytecodeVerifyError {
    pub(super) fn module(detail: impl Into<String>) -> Self {
        Self {
            function: None,
            pc: None,
            detail: detail.into(),
        }
    }

    pub(super) fn func(function: usize, detail: impl Into<String>) -> Self {
        Self {
            function: Some(function),
            pc: None,
            detail: detail.into(),
        }
    }

    pub(super) fn at(function: usize, pc: usize, detail: impl Into<String>) -> Self {
        Self {
            function: Some(function),
            pc: Some(pc),
            detail: detail.into(),
        }
    }
}

impl fmt::Display for BytecodeVerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self.function, self.pc) {
            (Some(func), Some(pc)) => write!(f, "fn#{func}@pc{pc}: {}", self.detail),
            (Some(func), None) => write!(f, "fn#{func}: {}", self.detail),
            _ => f.write_str(&self.detail),
        }
    }
}

impl error::Error for BytecodeVerifyError {}

/// Verifies every table, index, register/var slot bound, branch target, arity,
/// and handler-frame invariant of an Engine [`Prepared`] bytecode image.
///
/// # Errors
/// Returns [`BytecodeVerifyError`] identifying the offending function and PC on
/// the first violated invariant. Never panics on malformed input.
pub fn verify_bytecode(prepared: &Prepared) -> Result<(), BytecodeVerifyError> {
    let verified = verify_all(prepared);
    match prepared.functions.lost() {
        Some(why) => Err(BytecodeVerifyError::module(why)),
        None => verified,
    }
}

fn verify_all(prepared: &Prepared) -> Result<(), BytecodeVerifyError> {
    verify_tables(prepared)?;
    verify_opt_tables(prepared)?;
    let mut read_sites = 0;
    for (func_idx, func) in prepared.functions.looks().enumerate() {
        verify_function(prepared, func_idx, &func, &mut read_sites)?;
    }
    if read_sites != prepared.record_read_sites {
        return Err(BytecodeVerifyError::module(
            "record field site count mismatch",
        ));
    }
    Ok(())
}

fn verify_tables(prepared: &Prepared) -> Result<(), BytecodeVerifyError> {
    let fn_count = prepared.functions.len();
    if fn_count == 0 {
        return Err(BytecodeVerifyError::module(
            "bytecode image contains no functions",
        ));
    }
    if prepared.ir_codes.len() != fn_count {
        return Err(BytecodeVerifyError::module(format!(
            "ir_codes length ({}) does not match functions length ({fn_count})",
            prepared.ir_codes.len()
        )));
    }
    for (&ir_code, &idx) in &prepared.code_indices {
        if idx >= fn_count {
            return Err(BytecodeVerifyError::module(format!(
                "code_indices[{ir_code}] = {idx} out of bounds (functions: {fn_count})"
            )));
        }
        if prepared.ir_codes[idx] != ir_code {
            return Err(BytecodeVerifyError::module(format!(
                "code_indices[{ir_code}] points to fn#{idx} whose ir_code is {}",
                prepared.ir_codes[idx]
            )));
        }
    }
    if prepared.globals.len() != prepared.global_names.len() {
        return Err(BytecodeVerifyError::module(format!(
            "globals length ({}) does not match global_names length ({})",
            prepared.globals.len(),
            prepared.global_names.len()
        )));
    }
    if prepared.globals.is_empty() {
        return Err(BytecodeVerifyError::module(
            "bytecode image contains no globals",
        ));
    }
    if prepared.entry >= prepared.globals.len() {
        return Err(BytecodeVerifyError::module(format!(
            "entry global index {} out of bounds (globals: {})",
            prepared.entry,
            prepared.globals.len()
        )));
    }
    if let Some(root) = prepared.root
        && root >= prepared.globals.len()
    {
        return Err(BytecodeVerifyError::module(format!(
            "root global index {root} out of bounds (globals: {})",
            prepared.globals.len()
        )));
    }
    for (g_idx, &init_fn) in prepared.globals.iter().enumerate() {
        let Some(params) = prepared.functions.params(init_fn) else {
            return Err(BytecodeVerifyError::module(format!(
                "global#{g_idx} initializer fn#{init_fn} out of bounds (functions: {fn_count})"
            )));
        };
        if !params.is_empty() {
            return Err(BytecodeVerifyError::module(format!(
                "global#{g_idx} initializer fn#{init_fn} expects {} params, must be 0",
                params.len()
            )));
        }
    }
    for (op_idx, op) in prepared.operations.iter().enumerate() {
        if let Some(fallback) = op.console_fallback
            && !matches!(
                fallback,
                Intrinsic::PrintLine
                    | Intrinsic::Host(HostPrimitive::StdoutWrite | HostPrimitive::StderrLine)
            )
        {
            return Err(BytecodeVerifyError::module(format!(
                "operation#{op_idx} has non-console fallback intrinsic {fallback:?}"
            )));
        }
    }
    Ok(())
}

fn verify_function(
    prepared: &Prepared,
    func_idx: usize,
    func: &CompiledFunction,
    read_sites: &mut usize,
) -> Result<(), BytecodeVerifyError> {
    if func.instructions.is_empty() {
        return Err(BytecodeVerifyError::func(
            func_idx,
            "function has zero instructions",
        ));
    }
    if func.spans.len() != func.instructions.len() {
        return Err(BytecodeVerifyError::func(
            func_idx,
            format!(
                "spans length ({}) does not match instructions length ({})",
                func.spans.len(),
                func.instructions.len()
            ),
        ));
    }
    let mut seen_params = BTreeSet::new();
    for &param_slot in &func.params {
        if param_slot >= func.slots {
            return Err(BytecodeVerifyError::func(
                func_idx,
                format!(
                    "parameter slot {param_slot} out of bounds (slots: {})",
                    func.slots
                ),
            ));
        }
        if !seen_params.insert(param_slot) {
            return Err(BytecodeVerifyError::func(
                func_idx,
                format!("duplicate parameter slot {param_slot}"),
            ));
        }
    }

    let mut ret_arity: Option<usize> = None;
    for (pc, instr) in func.instructions.iter().enumerate() {
        if let Instr::Field { site, .. } = instr {
            if *site != *read_sites {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    "invalid record field site index",
                ));
            }
            *read_sites += 1;
        }
        let this_ret = match instr {
            Instr::Return { .. } | Instr::ReturnUnit => Some(1),
            Instr::ReturnMulti { values } => Some(values.len()),
            _ => None,
        };
        if let Some(arity) = this_ret {
            if let Some(prev) = ret_arity
                && prev != arity
            {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!("inconsistent return arity ({arity} vs {prev})"),
                ));
            }
            ret_arity = Some(arity);
        }
        verify_instr(prepared, func_idx, func, pc, instr)?;
    }

    let last_pc = func.instructions.len() - 1;
    if !is_terminator(&func.instructions[last_pc]) {
        return Err(BytecodeVerifyError::at(
            func_idx,
            last_pc,
            "function body does not end with a control-flow terminator",
        ));
    }
    let expected_blocks = compute_block_lengths(&func.instructions);
    if func.block_len.as_ref() != expected_blocks.as_ref() {
        return Err(BytecodeVerifyError::func(
            func_idx,
            format!(
                "block_len table mismatch (got {} entries, expected {})",
                func.block_len.len(),
                expected_blocks.len()
            ),
        ));
    }
    Ok(())
}

const fn is_terminator(instr: &Instr) -> bool {
    instr.meta().control.ends_block()
}
