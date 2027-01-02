//! Budgeted arenas: one block per arena pays for every request with its
//! padding, its payload and a slot record of `SLOT_BYTES`. A refused request
//! changes nothing, and a write never changes the budget.

use std::collections::BTreeMap;

use super::{Control, Machine, Outcome, Step, stuck};
use crate::native::{data, prelude};
use crate::syntax::{Lit, Path, RegionOp, Term};

/// The bytes each request charges for its slot record.
pub(super) const SLOT_BYTES: i64 = 16;

/// The width of each element code: u8 u16 u32 i32 i64 f32 f64.
pub(super) const WIDTHS: [i64; 7] = [1, 2, 4, 4, 8, 4, 8];

/// The budget of an arena of `make_in` and what it has given out.
#[derive(Clone, Debug)]
pub struct Block {
    pub budget: i64,
    pub offset: i64,
    pub requests: i64,
    /// Each buffer, by the object of its handle.
    pub buffers: BTreeMap<usize, Buffer>,
    /// Each pool, by the object of its handle.
    pub pools: BTreeMap<usize, Pool>,
    /// The generation of the last host operation. None is used again.
    pub generation: u64,
}

/// Slots of a pool: the handles of their buffers and the region holding each.
#[derive(Clone, Debug)]
pub struct Pool {
    pub slots: Vec<Term>,
    pub holders: Vec<Option<Holder>>,
    /// The typed value represented by all-zero bytes in this pool.
    pub zero: Lit,
}

#[derive(Clone, Copy, Debug)]
pub struct Holder {
    pub region: usize,
    pub zeroed: bool,
}

/// Elements at an offset of a block.
#[derive(Clone, Debug)]
pub struct Buffer {
    pub start: i64,
    pub elements: Vec<Term>,
    /// The generation of the host operation that works with it now.
    pub flight: Option<u64>,
}

impl Block {
    pub(super) fn remaining(&self) -> i64 {
        self.budget - self.offset - SLOT_BYTES * self.requests
    }
}

pub(super) fn int(t: &Term) -> Result<i64, Outcome> {
    match t {
        Term::Lit(Lit::Int(n)) => Ok(i64::from(*n)),
        other => Err(stuck(format!("an arena size of {other:?}"))),
    }
}

pub(super) fn lit(n: i64) -> Term {
    Term::Lit(Lit::Int(i32::try_from(n).expect("arena sizes fit Int")))
}

pub(super) fn option(value: Option<Term>) -> Term {
    match value {
        Some(v) => data(prelude("Option", "Some", 1), vec![v]),
        None => data(prelude("Option", "None", 0), Vec::new()),
    }
}

/// Why the model cannot allocate in location `code`, or "" when it can.
fn support(code: i64) -> String {
    match code {
        0 => String::new(),
        1 => "the model has no allocator for WebAssembly linear memory".into(),
        2 => "the model has no allocator for internal RAM".into(),
        3 => "the model has no allocator for external RAM".into(),
        4 => "the model has no allocator for read-only flash".into(),
        _ => "the model has no allocator for this location".into(),
    }
}

impl Machine<'_> {
    /// The block of the live budgeted arena `id` of `owner`.
    pub(super) fn block(&mut self, owner: usize, id: usize) -> Result<&mut Block, Outcome> {
        if self.lambda.regions.get(owner).is_none_or(|r| !r.live) {
            return Err(stuck(format!("use after close of arena {id}")));
        }
        self.lambda
            .arenas
            .get_mut(&id)
            .filter(|arena| arena.owner == owner)
            .and_then(|arena| arena.block.as_mut())
            .ok_or_else(|| stuck(format!("not a budgeted arena: object {id}")))
    }

    /// The live buffer whose handle is object `id` of `owner`.
    fn buffer(&mut self, owner: usize, id: usize) -> Result<&mut Buffer, Outcome> {
        let arena = *self
            .lambda
            .views
            .get(&id)
            .ok_or_else(|| stuck(format!("not an arena buffer: object {id}")))?;
        self.block(owner, arena)?
            .buffers
            .get_mut(&id)
            .ok_or_else(|| stuck(format!("not an arena buffer: object {id}")))
    }

    /// `Arena.make_in` and the operations on what it makes.
    pub(super) fn placed_step(&mut self, p: &Path, op: RegionOp, args: &[Term]) -> Step {
        Ok(Control::Ret(match (op, args) {
            (RegionOp::ArenaCertify, [buffer]) => buffer.clone(),
            (RegionOp::ArenaLend, [handle, callback]) => {
                return Ok(Control::Eval(Term::app(callback.clone(), handle.clone())));
            }
            (RegionOp::ArenaSupport, [code]) => Term::Lit(Lit::String(support(int(code)?).into())),
            (RegionOp::ArenaMakeIn, [code, bytes]) => {
                let owner = self
                    .owner()
                    .ok_or_else(|| stuck(format!("`{p}` outside every region")))?;
                let owner = self.live(owner)?;
                let budget = int(bytes)?;
                if budget < 1 || !support(int(code)?).is_empty() {
                    return Ok(Control::Ret(option(None)));
                }
                let cap = self.object(p, Some(owner));
                let Term::Cap(_, _, id) = cap else {
                    unreachable!("an arena capability")
                };
                let block = Block {
                    budget,
                    offset: 0,
                    requests: 0,
                    buffers: BTreeMap::new(),
                    pools: BTreeMap::new(),
                    generation: 0,
                };
                self.lambda
                    .arenas
                    .insert(id, Self::arena(owner, Some(block)));
                self.lambda.regions[owner].arenas.push(id);
                option(Some(Term::Cap(p.clone(), Some(owner), id)))
            }
            (RegionOp::ArenaRemaining, [Term::Cap(_, Some(owner), id)]) => {
                lit(self.block(*owner, *id)?.remaining())
            }
            (RegionOp::ArenaOffset, [Term::Cap(_, Some(owner), id)]) => {
                lit(self.block(*owner, *id)?.offset)
            }
            (RegionOp::ArenaPlace, [Term::Cap(_, Some(owner), id), value]) => {
                let block = self.block(*owner, *id)?;
                if block.remaining() < SLOT_BYTES {
                    data(prelude("Result", "Err", 1), vec![value.clone()])
                } else {
                    block.requests += 1;
                    let view = self.slot(p, *owner, *id, value.clone());
                    data(prelude("Result", "Ok", 1), vec![view])
                }
            }
            (RegionOp::ArenaBufferIn, [Term::Cap(_, Some(owner), id), spec, count, fill]) => {
                self.buffer_in(p, *owner, *id, (int(spec)?, int(count)?), fill)?
            }
            (RegionOp::ArenaCapacity, [Term::Cap(_, Some(owner), id)]) => {
                lit(i64::try_from(self.buffer(*owner, *id)?.elements.len()).expect("a count"))
            }
            (RegionOp::ArenaAlignment, [Term::Cap(_, Some(owner), id)]) => {
                let start = self.buffer(*owner, *id)?.start;
                lit([8, 4, 2, 1]
                    .into_iter()
                    .find(|a| start % a == 0)
                    .unwrap_or(1))
            }
            (RegionOp::ArenaRead, [Term::Cap(_, Some(owner), id), index]) => {
                let index = usize::try_from(int(index)?).ok();
                let buffer = self.buffer(*owner, *id)?;
                index
                    .and_then(|i| buffer.elements.get(i))
                    .cloned()
                    .ok_or_else(|| stuck(format!("an arena index out of range in {id}")))?
            }
            (RegionOp::ArenaWrite, [Term::Cap(_, Some(owner), id), index, value]) => {
                let index = usize::try_from(int(index)?).ok();
                let buffer = self.buffer(*owner, *id)?;
                let slot = index
                    .and_then(|i| buffer.elements.get_mut(i))
                    .ok_or_else(|| stuck(format!("an arena index out of range in {id}")))?;
                *slot = value.clone();
                Term::unit()
            }
            (RegionOp::ArenaElements, [Term::Cap(_, Some(owner), id)]) => {
                Term::List(self.buffer(*owner, *id)?.elements.clone().into())
            }
            (
                RegionOp::PoolMake
                | RegionOp::PoolFree
                | RegionOp::PoolAcquire
                | RegionOp::PoolAcquireZeroed
                | RegionOp::PoolRelease
                | RegionOp::StaticArea,
                args,
            ) => return self.pool_step(p, op, args),
            (op, args) => return Err(stuck(format!("{op:?} of {args:?}"))),
        }))
    }

    /// A buffer of `count` elements filled with `fill`, or `None` when the
    /// layout is invalid or the request does not fit.
    fn buffer_in(
        &mut self,
        p: &Path,
        owner: usize,
        id: usize,
        layout: (i64, i64),
        fill: &Term,
    ) -> Result<Term, Outcome> {
        Ok(option(self.reserve_buffer(p, owner, id, layout, fill)?))
    }

    /// The handle of a new buffer, as [`Self::buffer_in`] reserves it.
    pub(super) fn reserve_buffer(
        &mut self,
        p: &Path,
        owner: usize,
        id: usize,
        (spec, count): (i64, i64),
        fill: &Term,
    ) -> Result<Option<Term>, Outcome> {
        if spec < 0 || count < 0 {
            return Err(stuck(format!("an arena layout {spec} of {count}")));
        }
        let (align, code) = (spec / 8, spec % 8);
        let block = self.block(owner, id)?;
        // An invalid layout is refused like an exhausted budget.
        let width = WIDTHS.get(usize::try_from(code).expect("below eight"));
        let Some(&width) = width.filter(|&&w| align >= w && align.count_ones() == 1) else {
            return Ok(None);
        };
        let pad = (align - block.offset % align) % align;
        if pad + count * width + SLOT_BYTES > block.remaining() {
            return Ok(None);
        }
        let start = block.offset + pad;
        block.offset = start + count * width;
        block.requests += 1;
        let handle = self.object(p, Some(owner));
        let Term::Cap(_, _, handle_id) = handle else {
            unreachable!("a buffer capability")
        };
        self.lambda.views.insert(handle_id, id);
        let elements = vec![fill.clone(); usize::try_from(count).expect("a count")];
        let buffer = Buffer {
            start,
            elements,
            flight: None,
        };
        self.block(owner, id)?.buffers.insert(handle_id, buffer);
        Ok(Some(Term::Cap(p.clone(), Some(owner), handle_id)))
    }
}
