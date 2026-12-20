//! Transitive purity verification for typed state-cell migrations.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::{
    Block, CodeId, Exit, Instruction, Intrinsic, Name, Operation, Program,
};

use super::program::collect_block_codes;
use super::program_swap::collect_block_global_names;

/// Verifies that a migration `Program` (and any session globals it calls
/// transitively) contains no disallowed side effects: `Perform`, `ForeignCall`,
/// `Ref` creation/mutation, `LazyForce`, host/IO/CLI/async/layer/scope/arena ops.
pub(crate) fn check_migration_purity(
    program: &Program,
    entry: &Name,
    session_program: &Program,
) -> Result<(), String> {
    let Some(init) = program
        .globals
        .iter()
        .find(|g| &g.name == entry)
        .map(|g| g.initializer)
    else {
        return Err(format!(
            "missing migration entry `{}.{}`",
            entry.module, entry.name
        ));
    };
    let mig_globals: BTreeMap<&Name, CodeId> = program
        .globals
        .iter()
        .map(|g| (&g.name, g.initializer))
        .collect();
    let sess_globals: BTreeMap<&Name, CodeId> = session_program
        .globals
        .iter()
        .map(|g| (&g.name, g.initializer))
        .collect();

    let mut visited: BTreeSet<(bool, CodeId)> = BTreeSet::new();
    let mut work: Vec<(bool, CodeId)> = vec![(true, init)];
    while let Some((in_mig, code)) = work.pop() {
        if !visited.insert((in_mig, code)) {
            continue;
        }
        let owner_prog = if in_mig { program } else { session_program };
        let Some(func) = owner_prog.functions.get(&code) else {
            continue;
        };
        check_block_purity(&func.body)?;
        let mut refs = BTreeSet::new();
        collect_block_codes(&func.body, &mut refs);
        for target in refs {
            work.push((in_mig, target));
        }
        let mut globals = BTreeSet::new();
        collect_block_global_names(&func.body, &mut globals);
        for gname in globals {
            if in_mig && let Some(&gid) = mig_globals.get(&gname) {
                work.push((true, gid));
            } else if let Some(&gid) = sess_globals.get(&gname) {
                work.push((false, gid));
            }
        }
    }
    Ok(())
}

fn check_block_purity(block: &Block) -> Result<(), String> {
    for inst in &block.instructions {
        let Instruction::Let { value, .. } = inst else {
            continue;
        };
        match value {
            Operation::Perform { effect, op, .. } => {
                return Err(format!("migration cannot perform effect `{effect}.{op}`"));
            }
            Operation::ForeignCall { spec, .. } => {
                return Err(format!(
                    "migration cannot call foreign binding `{}`",
                    spec.name
                ));
            }
            Operation::Intrinsic { kind, .. } => match kind {
                Intrinsic::RefSet | Intrinsic::RefModify | Intrinsic::RefMake => {
                    return Err("migration cannot mutate Ref cells".to_owned());
                }
                Intrinsic::LazyForce => {
                    return Err("migration cannot force lazy thunks".to_owned());
                }
                Intrinsic::Host(_)
                | Intrinsic::HostService(_)
                | Intrinsic::PrintLine
                | Intrinsic::Cli(_) => {
                    return Err(format!(
                        "migration cannot invoke host/IO intrinsic `{kind:?}`"
                    ));
                }
                Intrinsic::LocalArray(_)
                | Intrinsic::Async(_)
                | Intrinsic::Layer(_)
                | Intrinsic::LayerRun
                | Intrinsic::LayerSucceed
                | Intrinsic::LayerMerge
                | Intrinsic::ArenaMake
                | Intrinsic::ArenaAlloc
                | Intrinsic::Arena(_)
                | Intrinsic::ScopeRun
                | Intrinsic::ScopeCurrent
                | Intrinsic::ScopeAddFinalizer
                | Intrinsic::ScopeAddFinalizerExit
                | Intrinsic::ScopeAddClose
                | Intrinsic::AcquireRelease
                | Intrinsic::Bracket
                | Intrinsic::Uninterruptible => {
                    return Err(format!(
                        "migration cannot invoke runtime/effect intrinsic `{kind:?}`"
                    ));
                }
                _ => {}
            },
            _ => {}
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        check_block_purity(then_)?;
        check_block_purity(else_)?;
    }
    Ok(())
}
