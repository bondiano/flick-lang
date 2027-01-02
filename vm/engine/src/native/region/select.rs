//! Transitive dependency discovery and region entry selection.

#![cfg(feature = "wasm-region-emit")]

use std::collections::{BTreeMap, BTreeSet};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use std::sync::Arc;

use super::RegionEntryMeta;
use super::heap::generators::yielding;
use super::heap::operations::{arm_global, performed};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::hot::{HotFunction, HotSet};
use super::select_pure::{globals_read, is_entry_worthy};
use crate::opcode::{Instr, Prepared as EnginePrepared};

/// The functions of a module and those the machine can enter.
#[derive(Debug, Default)]
pub(crate) struct RegionPlan {
    pub(crate) functions: BTreeSet<usize>,
    pub(crate) entries: Vec<RegionEntryMeta>,
    /// The globals that the functions read, then the arms of the operations they
    /// perform.
    pub(crate) referenced_globals: Vec<usize>,
    /// The hot intrinsics the functions call, as the region takes them in.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(crate) hot: Vec<(String, String, Arc<HotFunction>)>,
}

impl RegionPlan {
    /// The entries among the functions of `bytecode` that `can_enter` admits. Those
    /// from `first_loop` on only run a loop. The other parts of the plan depend on
    /// what the entries run.
    pub(crate) fn entries(
        bytecode: &EnginePrepared,
        first_loop: usize,
        can_enter: impl Fn(usize) -> bool,
    ) -> Vec<RegionEntryMeta> {
        let functions = (0..bytecode.functions.len()).collect();
        let escaped_loops = compute_escaped_loop_exits(bytecode, &functions);
        let yielding = yielding(bytecode, &functions);
        let mut entries = Vec::new();
        for (code, function) in bytecode.functions.iter().enumerate() {
            let yields = yielding.contains(&code);
            if !can_enter(code)
                || !is_entry_worthy(&function.instructions)
                || !escaped_loops[&code].is_empty()
                || (yields && code < first_loop)
            {
                continue;
            }
            entries.push(RegionEntryMeta {
                code,
                param_count: function.params.len(),
                referenced_globals: globals_read(bytecode, code),
                yields,
                // the machine enters a loop turn by turn, and only when no numeric
                // loop took it
                integer_loop_candidates: if code < first_loop {
                    direct_loop_targets(&function.instructions)
                } else {
                    Vec::new()
                },
            });
        }
        entries
    }

    /// The plan of a module with `entries` and the `functions` they run.
    pub(crate) fn new(
        bytecode: &EnginePrepared,
        entries: Vec<RegionEntryMeta>,
        functions: BTreeSet<usize>,
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))] hot: &HotSet,
    ) -> Self {
        let instructions =
            || (functions.iter()).flat_map(|&code| bytecode.functions[code].instructions.iter());
        let mut globals = BTreeSet::new();
        for instr in instructions() {
            if let Instr::Global { global, .. } = instr {
                globals.insert(*global);
            } else if let Some((_, op, _)) = performed(instr) {
                globals.insert(arm_global(bytecode, op));
            }
        }
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        let used_hot = {
            let mut used_hot: Vec<(String, String, Arc<HotFunction>)> = Vec::new();
            for called in instructions().filter_map(|instr| hot_call(instr, hot)) {
                if !(used_hot.iter()).any(|(p, n, _)| (p, n) == (&called.0, &called.1)) {
                    used_hot.push(called.clone());
                }
            }
            used_hot
        };
        Self {
            entries,
            referenced_globals: globals.into_iter().collect(),
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            hot: used_hot,
            functions,
        }
    }
}

#[cfg(all(
    feature = "vm-plugins",
    feature = "native-regions",
    not(target_arch = "wasm32")
))]
pub(crate) fn hot_call<'a>(
    instr: &Instr,
    hot: &'a HotSet,
) -> Option<&'a (String, String, Arc<HotFunction>)> {
    let Instr::Plugin {
        plugin,
        name,
        intrinsic: true,
        args,
        ..
    } = instr
    else {
        return None;
    };
    hot.iter()
        .find(|(p, n, f)| p == plugin && n == name && f.arity == args.len())
}

#[cfg(all(
    not(feature = "vm-plugins"),
    feature = "native-regions",
    not(target_arch = "wasm32")
))]
pub(crate) const fn hot_call<'a>(
    _instr: &Instr,
    _hot: &'a HotSet,
) -> Option<&'a (String, String, Arc<HotFunction>)> {
    None
}

/// The loops that each function can leave without running them. A loop inside of
/// another can have the same number, so only the loop an exit comes to counts.
pub(super) fn compute_escaped_loop_exits(
    bytecode: &EnginePrepared,
    functions: &BTreeSet<usize>,
) -> BTreeMap<usize, BTreeSet<usize>> {
    let mut escaped: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for &code in functions {
        escaped.insert(code, BTreeSet::new());
    }
    loop {
        let mut changed = false;
        for &code in functions {
            let mut next = escaped[&code].clone();
            let instructions = &bytecode.functions[code].instructions;
            // `try` runs closures made next to it
            let runs_closures = (instructions.iter())
                .any(|instr| matches!(instr, Instr::Try { .. } | Instr::Recovery { .. }));
            for instr in instructions {
                let (target, stopped) = match instr {
                    Instr::LoopExit { id, .. } => {
                        next.insert(*id);
                        continue;
                    }
                    Instr::Loop { code, id, .. } => (code, Some(id)),
                    Instr::Call { code, .. }
                    | Instr::TailCall { code, .. }
                    | Instr::GenerateStrict { code, .. } => (code, None),
                    Instr::Closure { code, .. } if runs_closures => (code, None),
                    Instr::ClosureSpec(op) if runs_closures => (&op.base_code, None),
                    _ => continue,
                };
                if let Some(exits) = escaped.get(target) {
                    next.extend(exits.iter().filter(|&id| Some(id) != stopped));
                }
            }
            if next != escaped[&code] {
                escaped.insert(code, next);
                changed = true;
            }
        }
        if !changed {
            return escaped;
        }
    }
}

fn direct_loop_targets(instructions: &[Instr]) -> Vec<usize> {
    instructions
        .iter()
        .filter_map(|instr| match instr {
            Instr::Loop { code, .. } => Some(*code),
            _ => None,
        })
        .collect()
}
