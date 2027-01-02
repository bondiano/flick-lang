//! Programs put together from parts that were made apart.

use std::{error, fmt};

use super::{CodeId, MemorySpan, Operation, Program, code_mut, each_operation_mut};

/// What the label of a generated loop starts with; its number follows. The
/// numbers differ in a program, as an exit may leave a loop through the calls
/// of other functions.
pub const LOOP: &str = "$loop#";

/// The numbers a program has given out: those of the next part follow them.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Numbers {
    pub codes: CodeId,
    pub loops: u32,
    pub files: u32,
}

/// A part has a number that does not fit behind those before it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LinkError;

impl fmt::Display for LinkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the parts of the program do not fit together")
    }
}

impl error::Error for LinkError {}

/// Moves numbers behind those given out, and notes which ones a part uses.
struct Shift {
    by: Numbers,
    next: Numbers,
}

fn shift(number: &mut u32, by: u32, next: &mut u32) -> Result<(), LinkError> {
    *number = number.checked_add(by).ok_or(LinkError)?;
    *next = (*next).max(number.checked_add(1).ok_or(LinkError)?);
    Ok(())
}

impl Shift {
    fn code(&mut self, code: &mut CodeId) -> Result<(), LinkError> {
        shift(code, self.by.codes, &mut self.next.codes)
    }

    fn span(&mut self, span: &mut MemorySpan) -> Result<(), LinkError> {
        shift(&mut span.file, self.by.files, &mut self.next.files)
    }

    fn operation(&mut self, operation: &mut Operation) -> Result<(), LinkError> {
        if let Some(code) = code_mut(operation) {
            self.code(code)?;
        }
        match operation {
            Operation::Loop { id, .. } | Operation::LoopExit { id, .. } => {
                let number = id.strip_prefix(LOOP).and_then(|n| n.parse::<u32>().ok());
                if let Some(mut number) = number {
                    shift(&mut number, self.by.loops, &mut self.next.loops)?;
                    *id = format!("{LOOP}{number}");
                }
            }
            #[cfg(not(target_arch = "wasm32"))]
            Operation::ForeignCall { spec, .. } => {
                if let Some(span) = &mut spec.decl_span {
                    self.span(span)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
}

impl Program {
    /// Adds `part`, which counts its codes, loops and files from zero, behind
    /// a program that has given out the numbers below `at`. Returns the first
    /// numbers that are free then.
    ///
    /// # Errors
    ///
    /// Returns an error if a number of the part does not fit behind `at`, or
    /// both programs have C layouts, whose numbers stay as they are; the
    /// program then has a part of it.
    pub fn link(&mut self, part: Self, at: Numbers) -> Result<Numbers, LinkError> {
        let mut shift = Shift { by: at, next: at };
        for (mut code, mut function) in part.functions {
            shift.code(&mut code)?;
            let mut moved = Ok(());
            each_operation_mut(&mut function, |operation| {
                if moved.is_ok() {
                    moved = shift.operation(operation);
                }
            });
            moved?;
            self.functions.insert(code, function);
        }
        for mut global in part.globals {
            shift.code(&mut global.initializer)?;
            self.globals.push(global);
        }
        for ((mut code, index), mut span) in part.op_spans {
            shift.code(&mut code)?;
            shift.span(&mut span)?;
            self.op_spans.insert((code, index), span);
        }
        for ((mut code, index), evidence) in part.op_evidence {
            shift.code(&mut code)?;
            self.op_evidence.insert((code, index), evidence);
        }
        #[cfg(not(target_arch = "wasm32"))]
        for ((mut code, index), evidence) in part.op_ownership {
            shift.code(&mut code)?;
            self.op_ownership.insert((code, index), evidence);
        }
        for mut demand in part.no_alloc {
            shift.code(&mut demand.code)?;
            shift.span(&mut demand.span)?;
            self.no_alloc.push(demand);
        }
        for ((mut code, site), local) in part.debug.locals {
            shift.code(&mut code)?;
            self.debug.locals.insert((code, site), local);
        }
        for (mut code, mut function) in part.debug.functions {
            shift.code(&mut code)?;
            if let Some(span) = &mut function.span {
                shift.span(span)?;
            }
            self.debug.functions.insert(code, function);
        }
        if !part.c_structs.is_empty() {
            if !self.c_structs.is_empty() {
                return Err(LinkError);
            }
            self.c_structs = part.c_structs;
        }
        if !part.sole_tags.is_empty() {
            self.sole_tags.extend(part.sole_tags);
            self.sole_tags.sort_unstable();
            self.sole_tags.dedup();
        }
        Ok(shift.next)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Block, Exit, Function, Global, Instruction, Name};
    use super::{LinkError, MemorySpan, Numbers, Operation, Program};

    /// A global whose code runs a loop in another code, of which an exit leaves.
    fn part(name: &str, file: u32) -> Program {
        let mut program = Program::default();
        let run = Operation::Loop {
            id: "$loop#0".into(),
            code: 1,
            args: Vec::new(),
        };
        let leave = Operation::LoopExit {
            id: "$loop#0".into(),
            value: Some(0),
        };
        for (code, value) in [(0, run), (1, leave)] {
            let body = Block {
                instructions: vec![Instruction::Let { binding: 1, value }],
                exit: Exit::Return(1),
            };
            let params = Vec::new();
            program.functions.insert(code, Function { params, body });
            let (start, end) = (code, 9);
            (program.op_spans).insert((code, 0), MemorySpan { file, start, end });
        }
        program.globals.push(Global {
            name: Name::new("App", name),
            initializer: 0,
        });
        program.sole_tags = vec![format!("App.{name}"), "App.Both".into()];
        program
    }

    #[test]
    fn the_numbers_of_a_part_follow_those_before_it() {
        let mut program = Program::default();
        let first = (program.link(part("one", 0), Numbers::default())).expect("fits");
        assert_eq!(program.functions, part("one", 0).functions);
        let (codes, loops, files) = (2, 1, 1);
        assert_eq!(
            first,
            Numbers {
                codes,
                loops,
                files
            }
        );
        let second = program.link(part("another", 2), first).expect("fits");
        assert_eq!((second.codes, second.loops, second.files), (4, 2, 4));
        assert_eq!(program.globals[1].initializer, 2);
        let of = |code: u32| match &program.functions[&code].body.instructions[0] {
            Instruction::Let { value, .. } => value.clone(),
            other => panic!("{other:?}"),
        };
        assert!(matches!(of(2), Operation::Loop { id, code: 3, .. } if id == "$loop#1"));
        assert!(matches!(of(3), Operation::LoopExit { id, .. } if id == "$loop#1"));
        assert!(matches!(of(0), Operation::Loop { id, code: 1, .. } if id == "$loop#0"));
        assert_eq!(program.op_spans[&(1, 0)].file, 0);
        assert_eq!(program.op_spans[&(3, 0)].file, 3);
        assert_eq!(program.sole_tags, ["App.Both", "App.another", "App.one"]);
    }

    #[test]
    fn a_part_whose_numbers_do_not_fit_is_refused() {
        let codes = Numbers {
            codes: u32::MAX - 1,
            ..Numbers::default()
        };
        let files = Numbers {
            files: u32::MAX,
            ..Numbers::default()
        };
        for at in [codes, files] {
            let linked = Program::default().link(part("one", 0), at);
            assert_eq!(linked, Err(LinkError));
        }
    }
}
