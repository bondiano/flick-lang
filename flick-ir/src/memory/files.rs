//! The numbers of source files in a program.

use std::collections::HashMap;

use super::Program;
#[cfg(not(target_arch = "wasm32"))]
use super::{Operation, each_operation_mut};

impl Program {
    /// Numbers the files that the spans name by their first use, from zero.
    /// The numbers of a compilation follow the order its files were loaded in,
    /// which a cache may change, and an image does not say which files they
    /// stand for.
    pub fn number_files(&mut self) {
        let mut numbers = HashMap::new();
        let mut number = |file: &mut u32| {
            let next = u32::try_from(numbers.len()).expect("fewer files than numbers");
            *file = *numbers.entry(*file).or_insert(next);
        };
        for span in self.op_spans.values_mut() {
            number(&mut span.file);
        }
        for demand in &mut self.no_alloc {
            number(&mut demand.span.file);
        }
        #[cfg(not(target_arch = "wasm32"))]
        for function in self.functions.values_mut() {
            each_operation_mut(function, |operation| {
                if let Operation::ForeignCall { spec, .. } = operation
                    && let Some(span) = &mut spec.decl_span
                {
                    number(&mut span.file);
                }
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{MemorySpan, Program};

    #[test]
    fn the_numbers_do_not_tell_in_which_order_files_were_loaded() {
        let numbered = |files: [u32; 3]| {
            let mut program = Program::default();
            for (index, file) in files.into_iter().enumerate() {
                let (start, end) = (3, 7);
                let span = MemorySpan { file, start, end };
                program.op_spans.insert((1, index), span);
            }
            program.number_files();
            (program.op_spans.values())
                .map(|span| span.file)
                .collect::<Vec<_>>()
        };
        assert_eq!(numbered([5, 9, 5]), [0, 1, 0]);
        assert_eq!(numbered([12, 4, 12]), [0, 1, 0]);
    }
}
