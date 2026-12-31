//! The code of a `machine` block that a breakpoint of it stops in.

use std::collections::BTreeSet;
use std::sync::Arc;

use flick_core::ir::memory::{
    CodeId, DebugFunctionKind, DebugSite, Exit, Instruction, Local, Operation, Program,
};

/// The functions of a block that decide a step, as `plugins/machine` names
/// them: `step` itself, or the one of the others that it calls. The label
/// `machine` is on another value and does not lead to them.
const STEP: &str = "step";
const CALLED: [&str; 2] = ["State$select", "State$decide"];

/// The debugger's name of the parameter `State$state` of generated code. The
/// name of a parameter in a source starts with a small letter.
const PARAMETER: &str = "State";

/// The module a chart asks for its steps through.
const LIBRARY: &str = "Machine";

/// The code that decides the steps of a machine once it has both arguments.
#[derive(Debug, Clone, Copy)]
pub(super) struct Decider {
    code: CodeId,
    /// Which capture is the state.
    pub(super) state: Option<usize>,
}

impl Decider {
    /// The closure that `entry`, a function of `module`, returns for its
    /// first argument: `None` unless a block generated it and it decides.
    fn applied(program: &Program, module: &str, entry: CodeId) -> Option<Self> {
        let state = *program.functions.get(&entry)?.params.get(1)?;
        let name = (program.debug.locals).get(&(entry, DebugSite::Param(state)))?;
        let (code, captures) = closure(program, entry)?;
        let calls_another = (program.functions.get(&code)?.body.instructions.iter()).any(|i| {
            matches!(i, Instruction::Let { value: Operation::Global(name), .. }
                if name.module == module && CALLED.contains(&name.name.as_str()))
        });
        (name.name == PARAMETER && !calls_another).then(|| Self {
            code,
            state: captures.iter().position(|captured| *captured == state),
        })
    }
}

/// The code and the captures of the closure `code` returns.
fn closure(program: &Program, code: CodeId) -> Option<(CodeId, &[Local])> {
    let body = &program.functions.get(&code)?.body;
    let Exit::Return(result) = &body.exit else {
        return None;
    };
    body.instructions.iter().find_map(|i| match i {
        Instruction::Let {
            binding,
            value: Operation::Closure { code, captures },
        } if binding == result => Some((*code, captures.as_slice())),
        _ => None,
    })
}

/// The code of a block that a machine breakpoint stops in.
#[derive(Debug, Clone)]
pub struct MachineCode {
    module: String,
    /// Its own decider, and those from before a reload that a value holds.
    deciders: Vec<Decider>,
    /// The package a chart asks for its steps through.
    library: Arc<BTreeSet<CodeId>>,
}

/// The modules of `program` whose `machine` block has code to stop in.
#[must_use]
pub fn machines(program: &Program) -> Vec<String> {
    let steps: BTreeSet<&str> = (program.debug.functions.values())
        .filter(|function| function.kind == DebugFunctionKind::Entry && function.name.name == STEP)
        .map(|function| function.name.module.as_str())
        .collect();
    (steps.into_iter())
        .filter(|module| MachineCode::of(program, module).is_ok())
        .map(str::to_owned)
        .collect()
}

impl MachineCode {
    /// The code of the block in `module`, which has at most one.
    ///
    /// # Errors
    /// `program` has no such code, or no debug names for `module`.
    pub fn of(program: &Program, module: &str) -> Result<Self, String> {
        let named = |module| {
            let functions = program.debug.functions.iter();
            functions.filter(move |(_, function)| function.name.module == module)
        };
        if named(module).next().is_none() && program.globals.iter().any(|g| g.name.module == module)
        {
            return Err(format!("the code of `{module}` has no debug names"));
        }
        let deciders: Vec<_> = named(module)
            .filter(|(_, function)| {
                let name = function.name.name.as_str();
                function.kind == DebugFunctionKind::Entry
                    && (name == STEP || CALLED.contains(&name))
            })
            .filter_map(|(&entry, _)| Decider::applied(program, module, entry))
            .collect();
        if deciders.is_empty() {
            return Err(format!(
                "no code in `{module}` decides the steps of a machine"
            ));
        }
        Ok(Self {
            module: module.to_owned(),
            deciders,
            library: Arc::new(named(LIBRARY).map(|(&code, _)| code).collect()),
        })
    }

    pub(super) fn module(&self) -> &str {
        &self.module
    }

    pub(super) fn decider(&self, code: CodeId) -> Option<&Decider> {
        self.deciders.iter().find(|decider| decider.code == code)
    }

    pub(in crate::debug) const fn library(&self) -> &Arc<BTreeSet<CodeId>> {
        &self.library
    }

    #[cfg(test)]
    pub(in crate::debug) fn for_tests(decider: CodeId, library: Vec<CodeId>) -> Self {
        Self {
            module: "Main".to_owned(),
            deciders: vec![Decider {
                code: decider,
                state: None,
            }],
            library: Arc::new(BTreeSet::from_iter(library)),
        }
    }
}
