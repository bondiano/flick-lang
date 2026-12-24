//! Budgeted arenas shared by the Reference and Engine VMs. A request costs
//! its padding, its payload and one slot record; a refused request leaves
//! the block and every earlier element unchanged.

use flick_core::ir::memory::ArenaIntrinsic as Op;
use flick_vm_core::flat::{FlatHeap, FlatId, FlatVal};
use flick_vm_core::{
    ArenaBlock, ArenaHandle, ArenaView, BufferDesc, DefectSpec, Error, Heap, ObjectId, Value,
};

use crate::buffer_pools;
use crate::kernel_heap::KernelHeap;
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::scopes::OwnerState;
use crate::value::KernelValue;

pub type Outcome<V> = Result<V, Result<DefectSpec, Error>>;

/// The VM reserves only managed memory; device locations need an embedder.
const LOCATIONS: [&str; 5] = [
    "",
    "WebAssembly linear memory",
    "internal RAM",
    "external RAM",
    "read-only flash",
];

/// Why the VM cannot allocate in location `code`, or "" when it can.
#[must_use]
pub fn location_support(code: i32) -> String {
    match usize::try_from(code).ok().and_then(|c| LOCATIONS.get(c)) {
        Some(&"") => String::new(),
        Some(name) => format!("the Flick VM has no allocator for {name}"),
        None => "the Flick VM has no allocator for this location".to_owned(),
    }
}

/// Heap access to budgeted arena blocks and fixed-width elements.
pub trait ArenaBlockHeap: KernelHeap {
    /// `(id, handle, root)` of a new budgeted arena, or `None` when nothing
    /// could be reserved.
    fn k_place_arena(
        &mut self,
        execution: usize,
        budget: usize,
    ) -> Option<(Self::Id, Self::Val, Self::Val)>;
    fn k_arena_block(&mut self, execution: usize, arena: &Self::Val) -> Outcome<&mut ArenaBlock>;
    fn k_buffer_block(
        &mut self,
        execution: usize,
        buffer: &Self::Val,
    ) -> Outcome<(&mut ArenaBlock, BufferDesc)>;
    fn k_buffer_handle(
        &mut self,
        execution: usize,
        arena: &Self::Val,
        index: usize,
    ) -> Result<Self::Val, Error>;
    /// The arena id, execution and index of a buffer handle.
    fn k_view_place(&self, buffer: &Self::Val) -> Result<(Self::Id, usize, usize), Error>;
    /// The bits of a scalar stored as element `code`.
    fn k_element_bits(&self, code: u8, value: &Self::Val) -> Result<u64, Error>;
    fn k_element_value(&mut self, code: u8, bits: u64) -> Self::Val;
}

fn int<V: KernelValue>(value: &V) -> Result<i32, Error> {
    value.as_int().ok_or(Error::ExpectedInt)
}

pub(crate) fn size<V: KernelValue>(value: &V) -> Result<usize, Error> {
    usize::try_from(int(value)?).map_err(|_| Error::ExpectedInt)
}

pub(crate) fn count(n: usize) -> i32 {
    i32::try_from(n).expect("arena sizes fit Int")
}

fn element<H: ArenaBlockHeap>(heap: &mut H, execution: usize, args: &[H::Val]) -> Outcome<u64> {
    let index = size(&args[1]).map_err(Err)?;
    let (block, buffer) = heap.k_buffer_block(execution, &args[0])?;
    block
        .load(buffer, index)
        .ok_or_else(|| Ok(DefectSpec::custom("arena index out of range")))
}

/// Reserves a buffer filled with one element, or `None` with nothing changed.
fn buffer_in<H: ArenaBlockHeap>(
    heap: &mut H,
    execution: usize,
    args: &[H::Val],
) -> Outcome<H::Val> {
    let spec = size(&args[1]).map_err(Err)?;
    let (align, code) = (spec / 8, u8::try_from(spec % 8).expect("below eight"));
    let elements = size(&args[2]).map_err(Err)?;
    let bits = heap.k_element_bits(code, &args[3]).map_err(Err)?;
    let block = heap.k_arena_block(execution, &args[0])?;
    let handle = match block.reserve_buffer(align, code, elements) {
        Some(index) => {
            let buffer = block.buffer(index).expect("reserved buffer");
            for i in 0..elements {
                block.store(buffer, i, bits).expect("in bounds");
            }
            Some(
                heap.k_buffer_handle(execution, &args[0], index)
                    .map_err(Err)?,
            )
        }
        None => None,
    };
    heap.k_construct_option(handle).map_err(Err)
}

/// Runs one arena operation. `Place` takes its value from the end of `args`;
/// the caller releases the rest. `cells` are the roots a session keeps.
pub fn arena_op<H: ArenaBlockHeap + KernelRuntimeHeap>(
    heap: &mut H,
    execution: usize,
    owners: &mut [OwnerState<H::Val, H::Cause, H::Id>],
    current_owner: usize,
    cells: &mut Vec<H::Val>,
    op: Op,
    args: &mut Vec<H::Val>,
) -> Outcome<H::Val> {
    if args.len() != op.arity() {
        return Err(Err(Error::ArgumentCount {
            expected: op.arity(),
            actual: args.len(),
        }));
    }
    let out = match op {
        Op::Support => heap.k_alloc_string(location_support(int(&args[0]).map_err(Err)?)),
        Op::MakeIn => {
            if owners[current_owner].is_closed() {
                return Err(Ok(DefectSpec::arena_owner_closed()));
            }
            // a budget below one byte is refused, as on every target
            let budget = usize::try_from(int(&args[1]).map_err(Err)?)
                .ok()
                .filter(|&b| b > 0);
            let supported = location_support(int(&args[0]).map_err(Err)?).is_empty();
            let placed = budget
                .filter(|_| supported)
                .and_then(|budget| heap.k_place_arena(execution, budget))
                .map(|(_, handle, root)| {
                    owners[current_owner].arenas.push(root);
                    handle
                });
            heap.k_construct_option(placed).map_err(Err)?
        }
        Op::Remaining => {
            let remaining = heap.k_arena_block(execution, &args[0])?.remaining();
            H::Val::from_int(count(remaining))
        }
        Op::Offset => H::Val::from_int(count(heap.k_arena_block(execution, &args[0])?.offset())),
        Op::Place => {
            let item = args.pop().expect("placed value");
            let reserved = match heap.k_arena_block(execution, &args[0]) {
                Ok(block) => block.reserve_slot(),
                Err(e) => {
                    heap.k_drop_values(vec![item]).map_err(Err)?;
                    return Err(e);
                }
            };
            if reserved {
                let view = heap.k_arena_push(execution, &args[0], item)?;
                heap.k_construct("Prelude.Result.Ok", vec![view])
                    .map_err(Err)?
            } else {
                heap.k_construct("Prelude.Result.Err", vec![item])
                    .map_err(Err)?
            }
        }
        Op::BufferIn => buffer_in(heap, execution, args)?,
        Op::Capacity => H::Val::from_int(count(heap.k_buffer_block(execution, &args[0])?.1.count)),
        Op::Alignment => {
            let (_, buffer) = heap.k_buffer_block(execution, &args[0])?;
            H::Val::from_int(count(ArenaBlock::alignment(buffer)))
        }
        Op::Read => {
            let bits = element(heap, execution, args)?;
            let code = heap.k_buffer_block(execution, &args[0])?.1.code;
            heap.k_element_value(code, bits)
        }
        Op::Write => {
            let index = size(&args[1]).map_err(Err)?;
            let code = heap.k_buffer_block(execution, &args[0])?.1.code;
            let bits = heap.k_element_bits(code, &args[2]).map_err(Err)?;
            let (block, buffer) = heap.k_buffer_block(execution, &args[0])?;
            block
                .store(buffer, index, bits)
                .ok_or_else(|| Ok(DefectSpec::custom("arena index out of range")))?;
            H::Val::unit()
        }
        Op::Elements => {
            let (block, buffer) = heap.k_buffer_block(execution, &args[0])?;
            let bits: Vec<u64> = (0..buffer.count)
                .map(|i| block.load(buffer, i).expect("in bounds"))
                .collect();
            let items = bits
                .into_iter()
                .map(|b| heap.k_element_value(buffer.code, b))
                .collect();
            heap.k_alloc_list(items).map_err(Err)?
        }
        Op::PoolMake => buffer_pools::make(heap, execution, args)?,
        Op::PoolFree => buffer_pools::free(heap, execution, &args[0])?,
        Op::PoolAcquire | Op::PoolAcquireZeroed => buffer_pools::acquire(
            heap,
            execution,
            owners,
            current_owner,
            &args[0],
            op == Op::PoolAcquireZeroed,
        )?,
        Op::PoolRelease => buffer_pools::release(heap, execution, &args[0])?,
        Op::StaticArea => buffer_pools::make_static(heap, execution, cells, args)?,
    };
    Ok(out)
}

fn closed(error: Error) -> Result<DefectSpec, Error> {
    match error {
        Error::ClosedArena => Ok(DefectSpec::arena_closed()),
        e => Err(e),
    }
}

impl ArenaBlockHeap for Heap {
    fn k_place_arena(
        &mut self,
        execution: usize,
        budget: usize,
    ) -> Option<(Self::Id, Value, Value)> {
        self.alloc_placed_arena(execution, budget)
    }
    fn k_arena_block(&mut self, execution: usize, arena: &Value) -> Outcome<&mut ArenaBlock> {
        let Value::Arena(handle) = arena else {
            return Err(Err(Error::ExpectedArena));
        };
        Ok(self.arena_block_mut(execution, handle).map_err(closed)?.0)
    }
    fn k_buffer_block(
        &mut self,
        execution: usize,
        buffer: &Value,
    ) -> Outcome<(&mut ArenaBlock, BufferDesc)> {
        let Value::ArenaView(view) = buffer else {
            return Err(Err(Error::ExpectedArenaView));
        };
        let (block, _) = self
            .arena_block_mut(execution, view.arena())
            .map_err(closed)?;
        let index = view.index();
        let desc = block
            .buffer(index)
            .ok_or(Err(Error::MissingArenaSlot(index)))?;
        Ok((block, desc))
    }
    fn k_buffer_handle(
        &mut self,
        _execution: usize,
        arena: &Value,
        index: usize,
    ) -> Result<Value, Error> {
        let Value::Arena(handle) = arena else {
            return Err(Error::ExpectedArena);
        };
        Ok(Value::ArenaView(ArenaView::from_raw(
            ArenaHandle::from_raw(handle.id(), handle.execution()),
            index,
        )))
    }
    fn k_view_place(&self, buffer: &Value) -> Result<(ObjectId, usize, usize), Error> {
        let Value::ArenaView(view) = buffer else {
            return Err(Error::ExpectedArenaView);
        };
        Ok((view.arena().id(), view.arena().execution(), view.index()))
    }
    fn k_element_bits(&self, code: u8, value: &Value) -> Result<u64, Error> {
        Ok(match (code, value) {
            (0, Value::UInt8(n)) => u64::from(*n),
            (1, Value::UInt16(n)) => u64::from(*n),
            (2, Value::UInt32(n)) => u64::from(*n),
            (3, Value::Int(n)) => u64::from(n.cast_unsigned()),
            (4, Value::Int64(n)) => n.cast_unsigned(),
            (5, Value::Float32(f)) => u64::from(f.to_bits()),
            (6, Value::Float(f)) => f.to_bits(),
            _ => return Err(Error::ExpectedInt),
        })
    }
    #[allow(clippy::cast_possible_truncation)]
    fn k_element_value(&mut self, code: u8, bits: u64) -> Value {
        match code {
            0 => Value::UInt8(bits as u8),
            1 => Value::UInt16(bits as u16),
            2 => Value::UInt32(bits as u32),
            3 => Value::Int((bits as u32).cast_signed()),
            4 => Value::Int64(bits.cast_signed()),
            5 => Value::Float32(f32::from_bits(bits as u32)),
            _ => Value::Float(f64::from_bits(bits)),
        }
    }
}

impl ArenaBlockHeap for FlatHeap {
    fn k_place_arena(
        &mut self,
        execution: usize,
        budget: usize,
    ) -> Option<(FlatId, FlatVal, FlatVal)> {
        self.place_arena(execution, budget)
    }
    fn k_arena_block(&mut self, execution: usize, arena: &FlatVal) -> Outcome<&mut ArenaBlock> {
        Ok(self.arena_block_mut(execution, *arena)?.0)
    }
    fn k_buffer_block(
        &mut self,
        execution: usize,
        buffer: &FlatVal,
    ) -> Outcome<(&mut ArenaBlock, BufferDesc)> {
        let view = self.get_arena_view(*buffer).map_err(Err)?;
        if view.closed {
            return Err(Ok(DefectSpec::arena_closed()));
        }
        if view.execution != execution {
            return Err(Err(Error::ForeignArena));
        }
        let (arena, index) = (view.arena.to_ptr_val(), view.index);
        let (block, _) = self.arena_block_mut(execution, arena)?;
        let desc = block
            .buffer(index)
            .ok_or(Err(Error::MissingArenaSlot(index)))?;
        Ok((block, desc))
    }
    fn k_buffer_handle(
        &mut self,
        execution: usize,
        arena: &FlatVal,
        index: usize,
    ) -> Result<FlatVal, Error> {
        let id = FlatId::from_ptr_val(*arena).ok_or(Error::ExpectedArena)?;
        Ok(self.alloc_arena_view(id, execution, index))
    }
    fn k_view_place(&self, buffer: &FlatVal) -> Result<(FlatId, usize, usize), Error> {
        let view = self.get_arena_view(*buffer)?;
        Ok((view.arena, view.execution, view.index))
    }
    fn k_element_bits(&self, code: u8, value: &FlatVal) -> Result<u64, Error> {
        let bits = match code {
            0 => value.as_uint8().map(u64::from),
            1 => value.as_uint16().map(u64::from),
            2 => value.as_uint32().map(u64::from),
            3 => value.as_int().map(|n| u64::from(n.cast_unsigned())),
            4 => Some(self.as_int64(*value)?.cast_unsigned()),
            5 => value.as_float32().map(|f| u64::from(f.to_bits())),
            _ => Some(self.as_float(*value)?.to_bits()),
        };
        bits.ok_or(Error::ExpectedInt)
    }
    #[allow(clippy::cast_possible_truncation)]
    fn k_element_value(&mut self, code: u8, bits: u64) -> FlatVal {
        match code {
            0 => FlatVal::from_uint8(bits as u8),
            1 => FlatVal::from_uint16(bits as u16),
            2 => FlatVal::from_uint32(bits as u32),
            3 => FlatVal::from_int((bits as u32).cast_signed()),
            4 => self.from_int64(bits.cast_signed()),
            5 => FlatVal::from_float32(f32::from_bits(bits as u32)),
            _ => self.from_float(f64::from_bits(bits)),
        }
    }
}
