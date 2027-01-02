//! Buffer pools: one request of a budgeted arena reserves a slot record for
//! the pool and a buffer for each slot, or nothing. A slot is leased to one
//! region at a time; the region returns the slots it still holds when it
//! closes, before any of its own arenas detach.

use std::mem;

use std::collections::BTreeMap;

use super::arena_blocks::{Block, Buffer, Holder, Pool, SLOT_BYTES, WIDTHS, int, lit, option};
use super::regions::Region;
use super::{Control, Machine, Step, stuck};
use crate::syntax::{Lit, Path, RegionOp, Term};

type Buffers = BTreeMap<usize, Buffer>;

impl Pool {
    /// Both transitions of a zeroed lease clear only its own elements.
    fn set_holder(&mut self, i: usize, next: Option<Holder>, buffers: &mut Buffers) {
        if self.holders[i].or(next).is_some_and(|h| h.zeroed) {
            let Term::Cap(_, _, id) = &self.slots[i] else {
                unreachable!("pool slots are buffer handles")
            };
            let slot = buffers.get_mut(id).expect("a reserved slot");
            slot.elements.fill(Term::Lit(self.zero.clone()));
        }
        self.holders[i] = next;
    }

    /// Whether slot `i` is held by no lease and no host operation.
    fn is_free(&self, i: usize, buffers: &Buffers) -> bool {
        let Term::Cap(_, _, id) = &self.slots[i] else {
            unreachable!("pool slots are buffer handles")
        };
        self.holders[i].is_none() && buffers[id].flight.is_none()
    }
}

impl Machine<'_> {
    /// The pool whose handle is object `id` of `owner`.
    fn pool(
        &mut self,
        owner: usize,
        id: usize,
    ) -> Result<(&mut Pool, &mut Buffers), super::Outcome> {
        let arena = *self
            .lambda
            .pools
            .get(&id)
            .ok_or_else(|| stuck(format!("not a buffer pool: object {id}")))?;
        let block = self.block(owner, arena)?;
        let pool = block
            .pools
            .get_mut(&id)
            .ok_or_else(|| stuck(format!("not a buffer pool: object {id}")))?;
        Ok((pool, &mut block.buffers))
    }

    /// `BufferPool.make_in` and the leases of what it makes.
    pub(super) fn pool_step(&mut self, p: &Path, op: RegionOp, args: &[Term]) -> Step {
        Ok(Control::Ret(match (op, args) {
            (
                RegionOp::PoolMake,
                [
                    Term::Cap(_, Some(owner), id),
                    spec,
                    Term::Tuple(shape),
                    fill,
                ],
            ) => {
                let [count, slots] = &shape[..] else {
                    return Err(stuck(format!("a pool shape of {} items", shape.len())));
                };
                let shape = (int(spec)?, int(count)?, int(slots)?);
                option(self.make_pool(p, *owner, *id, shape, fill)?)
            }
            (RegionOp::StaticArea, [spec, count, fill]) => {
                let (spec, count) = (int(spec)?, int(count)?);
                let width = usize::try_from(spec % 8).ok().and_then(|c| WIDTHS.get(c));
                let Some(&width) = width.filter(|_| count >= 0) else {
                    return Err(stuck(format!(
                        "a static area of spec {spec} and {count} elements"
                    )));
                };
                let owner = self.static_region();
                let Term::Cap(_, _, id) = self.object(p, Some(owner)) else {
                    unreachable!("an arena capability")
                };
                // the pool's record, then its slot's record and elements
                let block = Block {
                    budget: 2 * SLOT_BYTES + count * width,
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
                self.make_pool(p, owner, id, (spec, count, 1), fill)?
                    .ok_or_else(|| stuck("a checked static area did not fit"))?
            }
            (RegionOp::PoolFree, [Term::Cap(_, Some(owner), id)]) => {
                let (pool, buffers) = self.pool(*owner, *id)?;
                let free = (0..pool.slots.len()).filter(|&i| pool.is_free(i, buffers));
                lit(i64::try_from(free.count()).expect("a count"))
            }
            (
                RegionOp::PoolAcquire | RegionOp::PoolAcquireZeroed,
                [Term::Cap(_, Some(owner), id)],
            ) => {
                let holder = self
                    .owner()
                    .ok_or_else(|| stuck(format!("`{p}` outside every region")))?;
                let holder = self.live(holder)?;
                let (pool, buffers) = self.pool(*owner, *id)?;
                let Some(i) = (0..pool.slots.len()).find(|&i| pool.is_free(i, buffers)) else {
                    return Ok(Control::Ret(option(None)));
                };
                let zeroed = op == RegionOp::PoolAcquireZeroed;
                pool.set_holder(
                    i,
                    Some(Holder {
                        region: holder,
                        zeroed,
                    }),
                    buffers,
                );
                let lease = pool.slots[i].clone();
                let leased = &mut self.lambda.regions[holder].pools;
                if !leased.contains(id) {
                    leased.push(*id);
                }
                option(Some(lease))
            }
            (RegionOp::PoolRelease, [Term::Cap(_, Some(owner), id)]) => {
                let arena = *self
                    .lambda
                    .views
                    .get(id)
                    .ok_or_else(|| stuck(format!("not a lease: object {id}")))?;
                let block = self.block(*owner, arena)?;
                let held = block.pools.values_mut().find_map(|pool| {
                    let i = pool
                        .slots
                        .iter()
                        .position(|s| matches!(s, Term::Cap(_, _, x) if x == id))?;
                    pool.holders[i].map(|_| (pool, i))
                });
                let Some((pool, i)) = held else {
                    return Err(stuck(format!("the lease {id} is not held")));
                };
                pool.set_holder(i, None, &mut block.buffers);
                Term::unit()
            }
            (op, args) => return Err(stuck(format!("{op:?} of {args:?}"))),
        }))
    }

    /// Reserves a pool of `slots` slots of `count` elements in the arena
    /// `id` of `owner`, every element `fill`, or nothing when it does not fit.
    fn make_pool(
        &mut self,
        p: &Path,
        owner: usize,
        id: usize,
        (spec, count, slots): (i64, i64, i64),
        fill: &Term,
    ) -> Result<Option<Term>, super::Outcome> {
        let (align, code) = (spec / 8, spec % 8);
        let width = usize::try_from(code).ok().and_then(|c| WIDTHS.get(c));
        let valid = width.filter(|&&w| align >= w && align.count_ones() == 1);
        let (Some(&width), true) = (valid, count >= 0 && slots >= 1) else {
            return Ok(None);
        };
        let block = self.block(owner, id)?;
        let (mut at, mut cost) = (block.offset, SLOT_BYTES);
        for _ in 0..slots {
            let step = (align - at % align) % align + count * width;
            at += step;
            cost += step + SLOT_BYTES;
        }
        if cost > block.remaining() {
            return Ok(None);
        }
        block.requests += 1;
        let mut handles = Vec::new();
        for _ in 0..slots {
            let slot = self.reserve_buffer(p, owner, id, (spec, count), fill)?;
            handles.push(slot.ok_or_else(|| stuck("a checked pool slot did not fit"))?);
        }
        let Term::Cap(_, _, pool) = self.object(p, Some(owner)) else {
            unreachable!("a pool capability")
        };
        let holders = vec![None; handles.len()];
        let zero = match code {
            0 => Lit::UInt8(0),
            1 => Lit::UInt16(0),
            2 => Lit::UInt32(0),
            3 => Lit::Int(0),
            4 => Lit::Int64(0),
            5 => Lit::Float32(0.0),
            6 => Lit::Float(0.0),
            _ => unreachable!("checked element code"),
        };
        let pools = &mut self.block(owner, id)?.pools;
        pools.insert(
            pool,
            Pool {
                slots: handles,
                holders,
                zero,
            },
        );
        self.lambda.pools.insert(pool, id);
        Ok(Some(Term::Cap(p.clone(), Some(owner), pool)))
    }

    /// The region every static area's block belongs to: opened once, at the
    /// first area, and never closed.
    fn static_region(&mut self) -> usize {
        if let Some(pi) = self.lambda.static_region {
            return pi;
        }
        let pi = self.lambda.regions.len();
        self.lambda.regions.push(Region {
            live: true,
            parent: None,
            finalizers: Vec::new(),
            children: Vec::new(),
            arenas: Vec::new(),
            pools: Vec::new(),
        });
        self.lambda.static_region = Some(pi);
        pi
    }

    /// Returns every slot region `pi` still holds. A pool whose arena closed
    /// first has nothing to return.
    pub(super) fn reclaim_leases(&mut self, pi: usize) {
        for pool in mem::take(&mut self.lambda.regions[pi].pools) {
            let Some(&arena) = self.lambda.pools.get(&pool) else {
                continue;
            };
            let block = self
                .lambda
                .arenas
                .get_mut(&arena)
                .and_then(|a| a.block.as_mut());
            if let Some(block) = block
                && let Some(slots) = block.pools.get_mut(&pool)
            {
                for i in 0..slots.holders.len() {
                    if slots.holders[i].is_some_and(|h| h.region == pi) {
                        slots.set_holder(i, None, &mut block.buffers);
                    }
                }
            }
        }
    }
}
