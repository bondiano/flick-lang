//! Which capabilities and services a prepared program needs, said by its
//! manifest and checked in its code.

use std::collections::BTreeSet;

use flick_core::ir::memory::{Intrinsic, MemorySpan, Name, Operation, Program};
use serde::{Deserialize, Serialize};

use super::super::ImageError;
use super::corrupt;
use crate::engine::Prepared;
use crate::engine::opcode::Instr;
use crate::runtime::requirements::{Requirement, note_requirements};
use crate::sandbox::{
    Capability, CapabilityDeniedError, CapabilitySet, SandboxError, needed_capabilities,
    note_capabilities,
};

/// A capability with the first binding that needs it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct Need {
    capability: String,
    binding: String,
    span: Option<MemorySpan>,
}

/// The needs of `entry`, in the order in which a check of its program meets them.
pub(super) fn of_program(program: &Program, entry: &Name) -> Vec<Need> {
    let need = |need: CapabilityDeniedError| Need {
        capability: need.capability.to_string(),
        binding: need.binding,
        span: need.span,
    };
    (needed_capabilities(program, entry).into_iter())
        .map(need)
        .collect()
}

/// The first of `needs` that is not in `granted`, or that no VM knows.
pub(super) fn denied(needs: &[Need], granted: CapabilitySet) -> Option<SandboxError> {
    needs.iter().find_map(|need| {
        let capability = need.capability.parse::<Capability>().ok()?;
        (!granted.contains(capability)).then(|| SandboxError::CapabilityDenied {
            capability,
            binding: need.binding.clone(),
            span: need.span,
        })
    })
}

/// Checks that what the code uses is among what the manifest says.
pub(super) fn check(
    bytecode: &Prepared,
    capabilities: &[Need],
    services: &[Requirement],
) -> Result<(), ImageError> {
    let mut named = CapabilitySet::pure();
    for need in capabilities {
        match need.capability.parse() {
            Ok(capability) => named.grant(capability),
            Err(_) => return corrupt(format!("unknown capability `{}`", need.capability)),
        }
    }
    let (mut needed, mut used, mut reached) = (Vec::new(), Vec::new(), BTreeSet::new());
    visit_host_operations(bytecode, bytecode.entry, &mut reached, |op| {
        note_capabilities(op, None, &mut needed);
        note_requirements(op, None, &mut used);
    });
    if let Some(root) = bytecode.root {
        visit_host_operations(bytecode, root, &mut reached, |op| {
            note_requirements(op, None, &mut used);
        });
    }
    if let Some(need) = needed.iter().find(|need| !named.contains(need.capability)) {
        return corrupt(format!(
            "the code uses `{}`, which needs the capability `{}` that the manifest leaves out",
            need.binding, need.capability
        ));
    }
    let is_named = |req: &&Requirement| services.iter().any(|named| named.service == req.service);
    match used.iter().find(|req| !is_named(req)) {
        Some(req) => corrupt(format!(
            "the code uses `{}`, which needs the service `{}` that the manifest leaves out",
            req.binding, req.service
        )),
        None => Ok(()),
    }
}

/// Gives `visit` what the code reached from `global` and not yet in `reached`
/// asks of the host, as the operations of the IR that the checks of a program
/// know.
fn visit_host_operations(
    bytecode: &Prepared,
    global: usize,
    reached: &mut BTreeSet<usize>,
    mut visit: impl FnMut(&Operation),
) {
    let perform = |op_id: usize| {
        let op = &bytecode.operations[op_id];
        Operation::Perform {
            effect: op.effect.clone(),
            op: op.op.clone(),
            dicts: Vec::new(),
            args: Vec::new(),
        }
    };
    bytecode.visit_reached_from(global, reached, |instr| {
        let op = match instr {
            Instr::HostIntrinsic { kind, .. } | Instr::Primitive { kind, .. } => {
                Operation::Intrinsic {
                    kind: *kind,
                    args: Vec::new(),
                }
            }
            Instr::HostService { op, .. } => Operation::Intrinsic {
                kind: Intrinsic::HostService(*op),
                args: Vec::new(),
            },
            Instr::Perform { op_id, .. }
            | Instr::PerformScalar { op_id, .. }
            | Instr::PerformUnitMemo { op_id, .. } => perform(*op_id),
            Instr::Global { global, .. } => {
                Operation::Global(bytecode.global_names[*global].clone())
            }
            _ => return,
        };
        visit(&op);
    });
}
