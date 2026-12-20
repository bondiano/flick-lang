//! Buffer pools: one request of a budgeted arena reserves a slot record for
//! the pool and a buffer for each slot, or nothing. A slot is leased to one
//! region at a time; the region returns the slots it still holds when it
//! closes, before any of its own arenas detach.

use std::mem;

use super::arena_blocks::{Pool, SLOT_BYTES, WIDTHS, int, lit, option};
use super::{Control, Machine, Step, stuck};
use crate::syntax::{Path, RegionOp, Term};

impl Machine<'_> {
    /// The pool whose handle is object `id` of `owner`.
    fn pool(&mut self, owner: usize, id: usize) -> Result<&mut Pool, super::Outcome> {
        let arena = *self
            .lambda
            .pools
            .get(&id)
            .ok_or_else(|| stuck(format!("not a buffer pool: object {id}")))?;
        self.block(owner, arena)?
            .pools
            .get_mut(&id)
            .ok_or_else(|| stuck(format!("not a buffer pool: object {id}")))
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
                let (spec, count, slots) = (int(spec)?, int(count)?, int(slots)?);
                let (align, code) = (spec / 8, spec % 8);
                let width = usize::try_from(code).ok().and_then(|c| WIDTHS.get(c));
                let valid = width.filter(|&&w| align >= w && align.count_ones() == 1);
                let (Some(&width), true) = (valid, count >= 0 && slots >= 1) else {
                    return Ok(Control::Ret(option(None)));
                };
                let block = self.block(*owner, *id)?;
                let (mut at, mut cost) = (block.offset, SLOT_BYTES);
                for _ in 0..slots {
                    let step = (align - at % align) % align + count * width;
                    at += step;
                    cost += step + SLOT_BYTES;
                }
                if cost > block.remaining() {
                    return Ok(Control::Ret(option(None)));
                }
                block.requests += 1;
                let mut handles = Vec::new();
                for _ in 0..slots {
                    let slot = self.reserve_buffer(p, *owner, *id, (spec, count), fill)?;
                    handles.push(slot.ok_or_else(|| stuck("a checked pool slot did not fit"))?);
                }
                let Term::Cap(_, _, pool) = self.object(p, Some(*owner)) else {
                    unreachable!("a pool capability")
                };
                let holders = vec![None; handles.len()];
                let pools = &mut self.block(*owner, *id)?.pools;
                pools.insert(
                    pool,
                    Pool {
                        slots: handles,
                        holders,
                    },
                );
                self.lambda.pools.insert(pool, *id);
                option(Some(Term::Cap(p.clone(), Some(*owner), pool)))
            }
            (RegionOp::PoolFree, [Term::Cap(_, Some(owner), id)]) => {
                let pool = self.pool(*owner, *id)?;
                lit(
                    i64::try_from(pool.holders.iter().filter(|h| h.is_none()).count())
                        .expect("a count"),
                )
            }
            (RegionOp::PoolAcquire, [Term::Cap(_, Some(owner), id)]) => {
                let holder = self
                    .owner()
                    .ok_or_else(|| stuck(format!("`{p}` outside every region")))?;
                let holder = self.live(holder)?;
                let pool = self.pool(*owner, *id)?;
                let Some(i) = pool.holders.iter().position(Option::is_none) else {
                    return Ok(Control::Ret(option(None)));
                };
                pool.holders[i] = Some(holder);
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
                    Some(&mut pool.holders[i])
                });
                match held {
                    Some(holder @ Some(_)) => *holder = None,
                    _ => return Err(stuck(format!("the lease {id} is not held"))),
                }
                Term::unit()
            }
            (op, args) => return Err(stuck(format!("{op:?} of {args:?}"))),
        }))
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
            if let Some(slots) = block.and_then(|b| b.pools.get_mut(&pool)) {
                for holder in &mut slots.holders {
                    if *holder == Some(pi) {
                        *holder = None;
                    }
                }
            }
        }
    }
}
