//! The body of a function whose addresses count from the start of the heap.

#![cfg(feature = "wasm-region-emit")]

#[cfg(debug_assertions)]
use wasm_encoder::Encode;
use wasm_encoder::{Function, Instruction as I, ValType};

use super::layout::GL_HEAP_BASE;

/// Whether the memory of a region is that of the whole VM, as in a browser,
/// instead of the heap alone.
pub(super) const SHARES_MEMORY: bool = cfg!(target_arch = "wasm32");

pub(crate) struct Body {
    function: Function,
    /// The first of the locals that hold what is above an address: two `i32` and
    /// one `i64`.
    scratch: u32,
}

/// What an instruction takes after the address.
enum Access {
    Load,
    StoreI32,
    StoreI64,
    /// Another address and an `i32`.
    Copy,
}

impl Body {
    /// `params` counts the parameters, and `locals` declares the other locals.
    pub(crate) fn new<const N: usize>(params: usize, locals: [(u32, ValType); N]) -> Self {
        let params = u32::try_from(params).expect("params fit u32");
        let scratch = params + locals.iter().map(|(count, _)| count).sum::<u32>();
        let mut locals = locals.to_vec();
        if SHARES_MEMORY {
            locals.extend([(2, ValType::I32), (1, ValType::I64)]);
        }
        Self {
            function: Function::new(locals),
            scratch,
        }
    }

    pub(crate) fn instruction(&mut self, instruction: &I<'_>) -> &mut Self {
        let access = access(instruction);
        if SHARES_MEMORY && let Some(access) = access {
            self.add_base(&access);
        }
        self.function.instruction(instruction);
        self
    }

    /// Adds the base to the address below what `access` takes.
    fn add_base(&mut self, access: &Access) {
        let [first, second, wide] = [0, 1, 2].map(|at| self.scratch + at);
        let mut push = |instructions: &[I<'_>]| {
            for instruction in instructions {
                self.function.instruction(instruction);
            }
        };
        let (base, add) = (I::GlobalGet(GL_HEAP_BASE), I::I32Add);
        match access {
            Access::Load => push(&[base, add]),
            Access::StoreI32 => push(&[I::LocalSet(first), base, add, I::LocalGet(first)]),
            Access::StoreI64 => push(&[I::LocalSet(wide), base, add, I::LocalGet(wide)]),
            Access::Copy => push(&[
                I::LocalSet(first),
                base.clone(),
                add.clone(),
                I::LocalSet(second),
                base,
                add,
                I::LocalGet(second),
                I::LocalGet(first),
            ]),
        }
    }

    pub(crate) fn finish(self) -> Function {
        self.function
    }
}

/// How `instruction` uses the memory, `None` if it does not.
fn access(instruction: &I<'_>) -> Option<Access> {
    Some(match instruction {
        I::I32Load(_) | I::I32Load8U(_) | I::I32Load16U(_) | I::I64Load(_) | I::I64Load32U(_) => {
            Access::Load
        }
        I::I32Store(_) | I::I32Store8(_) | I::I32Store16(_) => Access::StoreI32,
        I::I64Store(_) => Access::StoreI64,
        I::MemoryCopy { .. } => Access::Copy,
        _ => {
            #[cfg(debug_assertions)]
            {
                let mut code = Vec::new();
                instruction.encode(&mut code);
                assert!(
                    !matches!(
                        code[..],
                        [0x28..=0x40 | 0xFD | 0xFE, ..] | [0xFC, 8..=11, ..]
                    ),
                    "{instruction:?} uses the memory"
                );
            }
            return None;
        }
    })
}
