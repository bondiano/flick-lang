//! Static link-time capability verification over reachable memory-IR blocks.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::convert::Infallible;
use std::slice;

use flick_core::ir::memory::{
    Block, CodeId, Exit, Instruction, Intrinsic, MemorySpan, Name, Operation, Program,
};

use super::CapabilityDeniedError;
use super::capabilities::{
    Capability, CapabilitySet, classify_effect_name, missing_host_service_capability,
    required_capability_for_effect, required_capability_for_foreign_call,
    required_capability_for_host_primitive,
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

    visit_reachable_operations(program, None, roots, &BTreeSet::new(), |op, span| {
        check_operation(op, span, capabilities)
    })
}

/// The capabilities that the code reachable from `entry` needs, in the order in
/// which [`check_program_capabilities`] meets them.
#[must_use]
pub fn needed_capabilities(program: &Program, entry: &Name) -> Vec<CapabilityDeniedError> {
    let mut needs = Vec::new();
    let roots = Some(slice::from_ref(entry));
    let Ok(()) = visit_reachable_operations(program, None, roots, &BTreeSet::new(), |op, span| {
        note_capabilities(op, span, &mut needs);
        Ok::<_, Infallible>(())
    });
    needs
}

/// Adds to `needs` the capabilities that `op` needs and that are not there yet,
/// each with the place that asked for it first.
pub fn note_capabilities(
    op: &Operation,
    span: Option<MemorySpan>,
    needs: &mut Vec<CapabilityDeniedError>,
) {
    let mut noted = CapabilitySet::pure();
    for need in needs.iter() {
        noted.grant(need.capability);
    }
    while let Err(need) = check_operation(op, span, noted) {
        noted.grant(need.capability);
        needs.push(need);
    }
}

/// Visit each operation reachable from the requested globals and snapshot
/// closures once. Before a live link, the two programs have independent code
/// ID spaces. Existing globals take precedence, as in `SessionProgram::load`.
pub fn visit_reachable_operations<E>(
    program: &Program,
    existing: Option<&Program>,
    roots: Option<&[Name]>,
    extra: &BTreeSet<CodeId>,
    mut visit: impl FnMut(&Operation, Option<MemorySpan>) -> Result<(), E>,
) -> Result<(), E> {
    // Share one graph walker across the permission, availability and image
    // checks, even when the visitors return different diagnostic types.
    let mut result = Ok(());
    let _ = walk(program, existing, roots, extra, &mut |op, span| {
        result = visit(op, span);
        result.as_ref().copied().map_err(|_| ())
    });
    result
}

type OperationVisitor<'a> = dyn FnMut(&Operation, Option<MemorySpan>) -> Result<(), ()> + 'a;

fn walk(
    program: &Program,
    existing: Option<&Program>,
    roots: Option<&[Name]>,
    extra: &BTreeSet<CodeId>,
    visit: &mut OperationVisitor<'_>,
) -> Result<(), ()> {
    fn initializers(source: &Program) -> HashMap<&Name, CodeId> {
        let globals = source.globals.iter();
        globals.map(|g| (&g.name, g.initializer)).collect()
    }
    let incoming = initializers(program);
    let live = existing.map_or_default(initializers);
    let lookup = |name: &Name| {
        live.get(name)
            .map(|&code| (1, code))
            .or_else(|| incoming.get(name).map(|&code| (0, code)))
    };
    let mut work = Vec::new();
    let mut enqueue = |name: &Name| {
        if let Some(site) = lookup(name) {
            work.push((site, None));
        }
    };
    if let Some(names) = roots {
        for name in names {
            enqueue(name);
        }
    } else {
        for global in &program.globals {
            if program.globals.len() > 1
                && global.name.module == "Host"
                && global.name.name == "live"
            {
                continue;
            }
            enqueue(&global.name);
        }
    }
    work.extend(extra.iter().map(|&code| ((0, code), None)));
    let sources = [program, existing.unwrap_or(program)];
    let mut visited = [HashSet::new(), HashSet::new()];
    while let Some(((index, code), inherited_span)) = work.pop() {
        if !visited[index].insert(code) {
            continue;
        }
        let source = sources[index];
        let Some(func) = source.functions.get(&code) else {
            continue;
        };
        let mut op_idx = 0usize;
        let mut spans = source.op_spans.range((code, 0)..=(code, usize::MAX));
        let mut next = spans.next();
        scan_block(&func.body, &mut |instruction| {
            let current = op_idx;
            op_idx += 1;
            while next.is_some_and(|((_, at), _)| *at < current) {
                next = spans.next();
            }
            if let Instruction::Let { value, .. } = instruction {
                let own = next.filter(|((_, at), _)| *at == current);
                let span = own.map(|(_, span)| *span).or(inherited_span);
                visit(value, span)?;
                let target = match value {
                    Operation::Global(name) => lookup(name),
                    _ => callee_code(value).map(|id| (index, id)),
                };
                if let Some(target) = target {
                    work.push((target, span));
                }
            }
            Ok(())
        })?;
    }
    Ok(())
}

fn scan_block<E>(
    block: &Block,
    visit: &mut impl FnMut(&Instruction) -> Result<(), E>,
) -> Result<(), E> {
    for instruction in &block.instructions {
        visit(instruction)?;
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        scan_block(then_, visit)?;
        scan_block(else_, visit)?;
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
        } => missing_host_service_capability(*svc, capabilities),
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

fn callee_code(op: &Operation) -> Option<CodeId> {
    match op {
        Operation::Closure { code, .. }
        | Operation::Task { code, .. }
        | Operation::Call { code, .. }
        | Operation::Within { code, .. }
        | Operation::WithOwnerEvidence { code, .. }
        | Operation::Loop { code, .. }
        | Operation::FunctionBoundary { code, .. }
        | Operation::GenerateStrict { code, .. }
        | Operation::GenerateLazy { code, .. } => Some(*code),
        _ => None,
    }
}
