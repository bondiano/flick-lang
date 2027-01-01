//! The numbers of source files in an image.

use std::collections::HashMap;

use flick_core::ir::memory::{Block, Exit, Instruction, Operation, Program};

/// Numbers the files that the spans of `program` name by their first use in it.
/// The numbers of a compilation follow the order its files were loaded in, which
/// a cache may change, and an image does not say which files they stand for.
pub(super) fn number_files(program: &mut Program) {
    let mut numbers = HashMap::new();
    let mut number = |file: &mut u32| {
        let next = u32::try_from(numbers.len()).expect("fewer files than numbers");
        *file = *numbers.entry(*file).or_insert(next);
    };
    for span in program.op_spans.values_mut() {
        number(&mut span.file);
    }
    for function in program.functions.values_mut() {
        number_block(&mut function.body, &mut number);
    }
}

fn number_block(block: &mut Block, number: &mut impl FnMut(&mut u32)) {
    for instruction in &mut block.instructions {
        if let Instruction::Let {
            value: Operation::ForeignCall { spec, .. },
            ..
        } = instruction
            && let Some(span) = &mut spec.decl_span
        {
            number(&mut span.file);
        }
    }
    if let Exit::Branch { then_, else_, .. } = &mut block.exit {
        number_block(then_, number);
        number_block(else_, number);
    }
}

#[cfg(test)]
mod tests {
    use flick_core::ir::memory::{MemorySpan, Program};

    use super::number_files;

    #[test]
    fn the_numbers_do_not_tell_in_which_order_files_were_loaded() {
        let numbered = |files: [u32; 3]| {
            let mut program = Program::default();
            for (index, file) in files.into_iter().enumerate() {
                let (start, end) = (3, 7);
                let span = MemorySpan { file, start, end };
                program.op_spans.insert((1, index), span);
            }
            number_files(&mut program);
            (program.op_spans.values())
                .map(|span| span.file)
                .collect::<Vec<_>>()
        };
        assert_eq!(numbered([5, 9, 5]), [0, 1, 0]);
        assert_eq!(numbered([12, 4, 12]), [0, 1, 0]);
    }
}
