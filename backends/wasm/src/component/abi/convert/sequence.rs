use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::{Body, Heap, Ids, Kind, Result, Shape, mem, word};

#[derive(Clone, Copy)]
enum Direction {
    Lift(Heap),
    Lower(u32),
}

#[derive(Clone, Copy)]
struct Element {
    stride: u32,
    align: u32,
}

impl Element {
    fn layouts(shape: &Shape, direction: Direction) -> Result<(Self, Self)> {
        let (canonical, flick) = match &shape.kind {
            Kind::String | Kind::Bytes => {
                let size = if matches!(shape.kind, Kind::String) {
                    2
                } else {
                    1
                };
                let layout = Self {
                    stride: size,
                    align: size,
                };
                (layout, layout)
            }
            Kind::List(child) => (
                Element {
                    stride: child.size,
                    align: child.align,
                },
                Element {
                    stride: word(child.flick.size)?,
                    align: word(child.flick.align)?,
                },
            ),
            _ => return Err("expected WIT sequence".into()),
        };
        Ok(match direction {
            Direction::Lift(_) => (canonical, flick),
            Direction::Lower(_) => (flick, canonical),
        })
    }
}

impl Body {
    pub(super) fn lift_sequence(&mut self, shape: &Shape, ids: Ids<'_>, heap: Heap) -> Result<()> {
        self.sequence(shape, ids, Direction::Lift(heap))
    }

    pub(super) fn lower_sequence(
        &mut self,
        shape: &Shape,
        ids: Ids<'_>,
        realloc: u32,
    ) -> Result<()> {
        self.check_at(0, 8, 4);
        self.sequence(shape, ids, Direction::Lower(realloc))
    }

    fn sequence(&mut self, shape: &Shape, ids: Ids<'_>, direction: Direction) -> Result<()> {
        let (from, to) = Element::layouts(shape, direction)?;
        self.extend([I::LocalGet(0), I::I32Load(mem(0, 2))]);
        let input = self.save(ValType::I32);
        self.extend([I::LocalGet(0), I::I32Load(mem(4, 2))]);
        let count = self.save(ValType::I32);
        self.check_sequence_range(input, count, from);
        if matches!(shape.kind, Kind::String) {
            self.check_utf16(input, count);
        }
        let bytes = self.byte_count(count, to.stride);
        match direction {
            Direction::Lift(heap) => self.extend([
                I::LocalGet(bytes),
                I::I32Const(to.align.cast_signed()),
                I::Call(heap.alloc),
            ]),
            Direction::Lower(realloc) => self.extend([
                I::I32Const(0),
                I::I32Const(0),
                I::I32Const(to.align.cast_signed()),
                I::LocalGet(bytes),
                I::Call(realloc),
            ]),
        }
        let output = self.save(ValType::I32);
        match &shape.kind {
            Kind::List(child) if from.stride != 0 || to.stride != 0 => {
                let index = self.begin_loop(count);
                match direction {
                    Direction::Lift(heap) => {
                        self.element_addr(output, index, to.stride);
                        self.element_addr(input, index, from.stride);
                        self.emit(I::Call(ids(child).0));
                        self.store_lifted(output, child, false, heap)?;
                    }
                    Direction::Lower(_) => {
                        self.element_addr(input, index, from.stride);
                        self.load_internal(&child.flick, false)?;
                        self.element_addr(output, index, to.stride);
                        self.emit(I::Call(ids(child).1));
                    }
                }
                self.end_loop(index);
            }
            Kind::List(_) => {} // A zero-size element occupies no storage on either side.
            _ => self.extend([
                I::LocalGet(output),
                I::LocalGet(input),
                I::LocalGet(bytes),
                I::MemoryCopy {
                    src_mem: 0,
                    dst_mem: 0,
                },
            ]),
        }
        let descriptor = match direction {
            Direction::Lift(heap) => {
                let ptr = self.heap_alloc(8, 4, heap);
                self.transfer_edge(ptr, output, heap.link, heap);
                ptr
            }
            Direction::Lower(_) => 1,
        };
        self.extend([
            I::LocalGet(descriptor),
            I::LocalGet(output),
            I::I32Store(mem(0, 2)),
            I::LocalGet(descriptor),
            I::LocalGet(count),
            I::I32Store(mem(4, 2)),
        ]);
        if matches!(direction, Direction::Lift(_)) {
            self.emit(I::LocalGet(descriptor));
        }
        Ok(())
    }

    fn check_sequence_range(&mut self, start: u32, count: u32, element: Element) {
        self.align_at(start, element.align);
        self.extend([
            I::LocalGet(count),
            I::I64ExtendI32U,
            I::I64Const(i64::from(element.stride)),
            I::I64Mul,
            I::LocalGet(start),
            I::I64ExtendI32U,
            I::I64Add,
        ]);
        self.check_end();
    }

    fn byte_count(&mut self, count: u32, stride: u32) -> u32 {
        if let Some(limit) = u32::MAX.checked_div(stride) {
            self.extend([
                I::LocalGet(count),
                I::I32Const(limit.cast_signed()),
                I::I32GtU,
            ]);
            self.trap_if();
        }
        self.extend([
            I::LocalGet(count),
            I::I32Const(stride.cast_signed()),
            I::I32Mul,
        ]);
        self.save(ValType::I32)
    }

    fn element_addr(&mut self, start: u32, index: u32, stride: u32) {
        self.extend([
            I::LocalGet(start),
            I::LocalGet(index),
            I::I32Const(stride.cast_signed()),
            I::I32Mul,
            I::I32Add,
        ]);
    }

    fn begin_loop(&mut self, count: u32) -> u32 {
        let index = self.local(ValType::I32);
        self.extend([
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(index),
            I::LocalGet(count),
            I::I32GeU,
            I::BrIf(1),
        ]);
        index
    }

    fn advance(&mut self, index: u32) {
        self.extend([
            I::LocalGet(index),
            I::I32Const(1),
            I::I32Add,
            I::LocalSet(index),
        ]);
    }

    fn end_loop(&mut self, index: u32) {
        self.advance(index);
        self.extend([I::Br(0), I::End, I::End]);
    }

    fn check_utf16(&mut self, data: u32, count: u32) {
        let index = self.begin_loop(count);
        self.element_addr(data, index, 2);
        self.emit(I::I32Load16U(mem(0, 1)));
        let unit = self.save(ValType::I32);
        self.extend([
            I::LocalGet(unit),
            I::I32Const(0xd800),
            I::I32Sub,
            I::I32Const(0x400),
            I::I32LtU,
            I::If(BlockType::Empty),
        ]);
        self.advance(index);
        self.extend([I::LocalGet(index), I::LocalGet(count), I::I32GeU]);
        self.trap_if();
        self.element_addr(data, index, 2);
        self.extend([
            I::I32Load16U(mem(0, 1)),
            I::I32Const(0xdc00),
            I::I32Sub,
            I::I32Const(0x400),
            I::I32GeU,
        ]);
        self.trap_if();
        self.extend([
            I::Else,
            I::LocalGet(unit),
            I::I32Const(0xdc00),
            I::I32Sub,
            I::I32Const(0x400),
            I::I32LtU,
        ]);
        self.trap_if();
        self.emit(I::End);
        self.end_loop(index);
    }
}
