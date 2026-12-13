//! Static link-time capability verification over reachable memory-IR blocks.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::{
    Block, CodeId, Exit, Instruction, Intrinsic, MemorySpan, Name, Operation, Program,
};

use super::CapabilityDeniedError;
use super::capabilities::{
    Capability, CapabilitySet, classify_effect_name, required_capability_for_effect,
    required_capability_for_foreign_call, required_capability_for_host_primitive,
    required_capability_for_host_service,
};

/// Statically checks every function reachable from `roots` in `program` against
/// `capabilities` before linking or execution.
///
/// When `roots` is `None`, every global in `program` (excluding `Host.live`
/// unless it is the sole global) is checked. Returns the first denied
/// capability along with the binding name and source span from
/// [`Program::op_spans`] (falling back to the user callsite span when crossing
/// into helper functions).
///
/// # Errors
/// Returns [`CapabilityDeniedError`] if any reachable operation
/// requires a capability not present in `capabilities`.
pub fn check_program_capabilities(
    program: &Program,
    roots: Option<&[Name]>,
    capabilities: CapabilitySet,
) -> Result<(), CapabilityDeniedError> {
    if capabilities.is_all() {
        return Ok(());
    }

    let global_init: BTreeMap<&Name, CodeId> = program
        .globals
        .iter()
        .map(|g| (&g.name, g.initializer))
        .collect();

    let mut work: Vec<(CodeId, Option<MemorySpan>)> = Vec::new();
    if let Some(names) = roots {
        for name in names {
            if let Some(&code) = global_init.get(name) {
                work.push((code, None));
            }
        }
    } else {
        let skip_host_live = program.globals.len() > 1;
        for global in &program.globals {
            if skip_host_live && global.name.module == "Host" && global.name.name == "live" {
                continue;
            }
            work.push((global.initializer, None));
        }
    }

    let mut visited: BTreeSet<CodeId> = BTreeSet::new();
    while let Some((code, inherited_span)) = work.pop() {
        if !visited.insert(code) {
            continue;
        }
        let Some(func) = program.functions.get(&code) else {
            continue;
        };
        let mut op_idx = 0usize;
        scan_block(
            program,
            &global_init,
            code,
            &func.body,
            inherited_span,
            capabilities,
            &mut op_idx,
            &mut work,
        )?;
    }
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "pre-order block capability walk")]
fn scan_block(
    program: &Program,
    global_init: &BTreeMap<&Name, CodeId>,
    code: CodeId,
    block: &Block,
    inherited_span: Option<MemorySpan>,
    capabilities: CapabilitySet,
    op_idx: &mut usize,
    work: &mut Vec<(CodeId, Option<MemorySpan>)>,
) -> Result<(), CapabilityDeniedError> {
    for inst in &block.instructions {
        let current_idx = *op_idx;
        *op_idx += 1;
        let Instruction::Let { value, .. } = inst else {
            continue;
        };
        let op_span = program.op_spans.get(&(code, current_idx)).copied();
        let span = op_span.or(inherited_span);
        check_operation(value, span, capabilities)?;
        enqueue_callees(value, global_init, span, work);
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        scan_block(
            program,
            global_init,
            code,
            then_,
            inherited_span,
            capabilities,
            op_idx,
            work,
        )?;
        scan_block(
            program,
            global_init,
            code,
            else_,
            inherited_span,
            capabilities,
            op_idx,
            work,
        )?;
    }
    Ok(())
}

fn check_operation(
    op: &Operation,
    span: Option<MemorySpan>,
    capabilities: CapabilitySet,
) -> Result<(), CapabilityDeniedError> {
    let required: Option<(Capability, String)> = match op {
        Operation::Intrinsic {
            kind: Intrinsic::Host(prim),
            ..
        } => required_capability_for_host_primitive(*prim).map(|(c, b)| (c, b.to_owned())),
        Operation::Intrinsic {
            kind: Intrinsic::HostService(svc),
            ..
        } => required_capability_for_host_service(*svc),
        Operation::Perform { effect, op, .. } => required_capability_for_effect(effect, op),
        Operation::ForeignCall { spec, .. } => required_capability_for_foreign_call(spec),
        Operation::Global(name) => required_capability_for_external_global(name),
        _ => None,
    };
    if let Some((capability, binding)) = required
        && !capabilities.contains(capability)
    {
        return Err(CapabilityDeniedError {
            capability,
            binding,
            span,
        });
    }
    Ok(())
}

/// Checks references to external capability globals even when their defining
/// module is linked separately (e.g. a partial module image calling `Net.listen`
/// or `File.read_file` whose body lives outside this image slice).
fn required_capability_for_external_global(name: &Name) -> Option<(Capability, String)> {
    if name.module == "Host" && name.name == "live" {
        return None;
    }
    if name.module == "Host.Console" || name.module == "Console" {
        return None;
    }
    let cap = classify_effect_name(&name.module)?;
    Some((cap, format!("{}.{}", name.module, name.name)))
}

fn enqueue_callees(
    op: &Operation,
    global_init: &BTreeMap<&Name, CodeId>,
    span: Option<MemorySpan>,
    work: &mut Vec<(CodeId, Option<MemorySpan>)>,
) {
    match op {
        Operation::Closure { code, .. }
        | Operation::Task { code, .. }
        | Operation::Call { code, .. }
        | Operation::Within { code, .. }
        | Operation::WithOwnerEvidence { code, .. }
        | Operation::Loop { code, .. }
        | Operation::FunctionBoundary { code, .. }
        | Operation::GenerateStrict { code, .. }
        | Operation::GenerateLazy { code, .. } => {
            work.push((*code, span));
        }
        Operation::Global(name) => {
            if let Some(&code) = global_init.get(name) {
                work.push((code, span));
            }
        }
        _ => {}
    }
}
