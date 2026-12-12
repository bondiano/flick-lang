//! Structural detection of pure curried `Ref.get` / `Ref.set` global wrappers.

use crate::engine::opcode::{Instr, Prepared as EnginePrepared};

/// Verified global indices of pure curried `Ref.get` / `Ref.set` wrapper closures.
#[derive(Debug, Default)]
pub(crate) struct RefGlobals {
    ref_get: Vec<usize>,
    ref_set: Vec<usize>,
}

impl RefGlobals {
    /// Structurally identifies pure `Ref.get` and `Ref.set` global wrappers in `bytecode`.
    pub(crate) fn detect(bytecode: &EnginePrepared) -> Self {
        let mut ref_get = Vec::new();
        let mut ref_set = Vec::new();
        for (global_id, &init_code) in bytecode.globals.iter().enumerate() {
            if is_ref_get_wrapper(bytecode, init_code) {
                ref_get.push(global_id);
            } else if is_ref_set_wrapper(bytecode, init_code) {
                ref_set.push(global_id);
            }
        }
        Self { ref_get, ref_set }
    }

    #[must_use]
    pub(crate) fn is_ref_get(&self, global: usize) -> bool {
        self.ref_get.contains(&global)
    }

    #[must_use]
    pub(crate) fn is_ref_set(&self, global: usize) -> bool {
        self.ref_set.contains(&global)
    }
}

fn single_closure_init(bytecode: &EnginePrepared, init_code: usize) -> Option<usize> {
    let init = bytecode.functions.get(init_code)?;
    if !init.params.is_empty() {
        return None;
    }
    match init.instructions.as_slice() {
        [
            Instr::Closure {
                dst,
                code,
                captures,
            },
            Instr::Return { value },
        ] if captures.is_empty() && dst == value => Some(*code),
        _ => None,
    }
}

fn is_ref_get_wrapper(bytecode: &EnginePrepared, init_code: usize) -> bool {
    let Some(c1) = single_closure_init(bytecode, init_code) else {
        return false;
    };
    let Some(func) = bytecode.functions.get(c1) else {
        return false;
    };
    let [p0, p1] = func.params.as_slice() else {
        return false;
    };
    matches!(
        func.instructions.as_slice(),
        [
            Instr::Drop { src },
            Instr::RefGet { dst, cell },
            Instr::Return { value },
        ] if src == p0 && cell == p1 && dst == value
    )
}

fn is_ref_set_wrapper(bytecode: &EnginePrepared, init_code: usize) -> bool {
    let Some(c1) = single_closure_init(bytecode, init_code) else {
        return false;
    };
    let Some(f1) = bytecode.functions.get(c1) else {
        return false;
    };
    let [p0, p1] = f1.params.as_slice() else {
        return false;
    };
    let [
        Instr::Drop { src },
        Instr::Closure {
            dst,
            code: c2,
            captures,
        },
        Instr::Return { value },
    ] = f1.instructions.as_slice()
    else {
        return false;
    };
    if src != p0 || captures.as_slice() != [*p1] || dst != value {
        return false;
    }
    let Some(f2) = bytecode.functions.get(*c2) else {
        return false;
    };
    let [q0, q1] = f2.params.as_slice() else {
        return false;
    };
    matches!(
        f2.instructions.as_slice(),
        [
            Instr::ProjectOwned {
                dst: cell,
                object,
                field: 0,
            },
            Instr::RefSet {
                dst: out,
                cell: set_cell,
                value: set_val,
            },
            Instr::Return { value: ret },
        ] if object == q0 && set_cell == cell && set_val == q1 && out == ret
    ) || matches!(
        f2.instructions.as_slice(),
        [
            Instr::Project {
                dst: cell,
                object,
                field: 0,
            },
            Instr::Drop { src: drop_self },
            Instr::RefSet {
                dst: out,
                cell: set_cell,
                value: set_val,
            },
            Instr::Return { value: ret },
        ] if object == q0 && drop_self == q0 && set_cell == cell && set_val == q1 && out == ret
    )
}
