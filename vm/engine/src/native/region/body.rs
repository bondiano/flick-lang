//! The body of a function whose addresses count from the start of the heap.

#![cfg(feature = "wasm-region-emit")]

use std::collections::BTreeSet;
use std::ops::Range;

use wasm_encoder::{BlockType, BranchHint, Encode, Function, Instruction as I, ValType};

use super::heap::reads_only;
use super::layout::GL_HEAP_BASE;

/// Whether the memory of a region is that of the whole VM, as in a browser,
/// instead of the heap alone.
pub(super) const SHARES_MEMORY: bool = cfg!(target_arch = "wasm32");

pub(crate) struct Body {
    function: Function,
    /// The first of the locals that hold what is above an address: two `i32` and
    /// one `i64`.
    scratch: u32,
    /// The bytes of the declarations of the locals.
    header: usize,
    /// How many blocks are open.
    depth: u32,
    /// How many blocks around the whole body wait for [`Self::close_exit`].
    exits: usize,
    /// Where the branches are that are hardly ever taken.
    unlikely: Vec<usize>,
    /// The locals whose values an exit passes on.
    pub(crate) slots: Range<u32>,
    /// Whether the instruction that is emitted has changed nothing so far.
    pub(crate) is_clean: bool,
    /// The functions it calls by their indices.
    pub(super) calls: BTreeSet<u32>,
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
        let function = Function::new(locals);
        Self {
            header: function.byte_len(),
            function,
            scratch,
            depth: 0,
            exits: 0,
            unlikely: Vec::new(),
            slots: 0..0,
            is_clean: false,
            calls: BTreeSet::new(),
        }
    }

    pub(crate) fn instruction(&mut self, instruction: &I<'_>) -> &mut Self {
        let access = access(instruction);
        if SHARES_MEMORY && let Some(access) = &access {
            self.add_base(access);
        }
        if let I::Call(function) | I::ReturnCall(function) = instruction {
            self.calls.insert(*function);
        }
        match instruction {
            I::If(_) | I::Block(_) => self.depth += 1,
            // the start of a loop comes after what its body does, too
            I::Loop(_) => {
                self.depth += 1;
                self.is_clean = false;
            }
            I::End => self.depth = self.depth.wrapping_sub(1),
            I::BrIf(label) if *label >= self.depth => self.hint_unlikely(),
            I::LocalSet(local) | I::LocalTee(local) if self.slots.contains(local) => {
                self.is_clean = false;
            }
            I::Call(function) if reads_only(*function) => {}
            I::Call(_) | I::CallIndirect { .. } => self.is_clean = false,
            _ if !matches!(access, None | Some(Access::Load)) => self.is_clean = false,
            _ => {}
        }
        self.function.instruction(instruction);
        self
    }

    /// Tells the compiler that the condition before the next branch hardly ever
    /// holds.
    pub(crate) fn hint_unlikely(&mut self) {
        self.unlikely.push(self.function.byte_len());
    }

    /// The places of these branches in the bytes of the function.
    #[expect(clippy::cast_possible_truncation, reason = "a function is that small")]
    pub(crate) fn hints(&self) -> Vec<BranchHint> {
        let mut block = Vec::new();
        I::Block(BlockType::Empty).encode(&mut block);
        let blocks = self.exits * block.len();
        (self.unlikely.iter())
            .map(|&at| BranchHint {
                branch_func_offset: (at + blocks) as u32,
                branch_hint_value: 0,
            })
            .collect()
    }

    /// Adds a block around the whole body and returns its number. The code after
    /// it is that of an exit.
    pub(crate) fn add_exit(&mut self) -> usize {
        self.exits += 1;
        self.exits - 1
    }

    /// The label of the exit with this number.
    #[expect(clippy::cast_possible_truncation, reason = "an exit is an instruction")]
    pub(crate) const fn exit_label(&self, exit: usize) -> u32 {
        self.depth + exit as u32
    }

    /// Ends the block of the next exit, in their order.
    pub(crate) fn close_exit(&mut self) {
        self.function.instruction(&I::End);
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

    /// The bytes of the function.
    pub(crate) fn finish(self) -> Vec<u8> {
        let body = self.function.into_raw_body();
        let (locals, code) = body.split_at(self.header);
        let mut bytes = locals.to_vec();
        for _ in 0..self.exits {
            I::Block(BlockType::Empty).encode(&mut bytes);
        }
        bytes.extend_from_slice(code);
        bytes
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
