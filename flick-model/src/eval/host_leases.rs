//! Leases in the hands of the host. A host function that got a lease may go on
//! working with the slot after the program stopped waiting for it. No step of
//! the program starts or ends such an operation: the host does, between two
//! steps. One machine is one VM, so a lease has no VM to check here.

use super::Machine;
use super::arena_blocks::Block;
use crate::syntax::Term;

impl Block {
    /// Whether a host operation works with any slot.
    pub(super) fn in_flight(&self) -> bool {
        self.buffers.values().any(|buffer| buffer.flight.is_some())
    }

    fn is_held(&self, slot: usize) -> bool {
        let mut slots = (self.pools.values()).flat_map(|pool| pool.slots.iter().zip(&pool.holders));
        slots.any(|(it, holder)| {
            holder.is_some() && matches!(it, Term::Cap(_, _, id) if *id == slot)
        })
    }
}

impl Machine<'_> {
    /// The block of the slot `lease` names, also after its arena closed.
    fn leased(&mut self, lease: &Term) -> Option<(&mut Option<Block>, usize, bool)> {
        let Term::Cap(_, Some(owner), slot) = lease else {
            return None;
        };
        let live = self.lambda.regions.get(*owner)?.live;
        let arena = self.lambda.views.get(slot)?;
        let arena = self.lambda.arenas.get_mut(arena)?;
        Some((&mut arena.block, *slot, live))
    }

    /// Lets a host operation work with the slot of `lease`: its generation,
    /// or `None` when the slot is not leased or an operation works with it.
    pub fn hand_over(&mut self, lease: &Term) -> Option<u64> {
        let (block, slot, live) = self.leased(lease)?;
        let block = block.as_mut().filter(|block| live && block.is_held(slot))?;
        let buffer = block.buffers.get_mut(&slot)?;
        if buffer.flight.is_some() {
            return None;
        }
        block.generation += 1;
        buffer.flight = Some(block.generation);
        buffer.flight
    }

    /// Ends operation `generation` on the slot of `lease`, which wrote
    /// `received` to its start. The elements of a lease that went back stay as
    /// they are. `false`, with nothing changed, when no such operation goes on.
    pub fn complete(&mut self, lease: &Term, generation: u64, received: &[Term]) -> bool {
        let Some((place, slot, live)) = self.leased(lease) else {
            return false;
        };
        let Some(block) = place.as_mut() else {
            return false;
        };
        let held = block.is_held(slot);
        let buffer = block.buffers.get_mut(&slot);
        let Some(buffer) = buffer
            .filter(|it| it.flight == Some(generation) && received.len() <= it.elements.len())
        else {
            return false;
        };
        buffer.flight = None;
        if held {
            buffer.elements[..received.len()].clone_from_slice(received);
        }
        if !live && !block.in_flight() {
            *place = None;
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use std::slice;

    use super::super::{Control, Frame, Machine, Program};
    use crate::syntax::{Lit, Path, RegionOp, Term};

    const U8: i32 = 8;

    fn int(n: i32) -> Term {
        Term::Lit(Lit::Int(n))
    }

    fn byte(n: u8) -> Term {
        Term::Lit(Lit::UInt8(n))
    }

    fn ret(m: &mut Machine<'_>, op: RegionOp, args: &[Term]) -> Term {
        match m.region_step(&Path::new("Host", "test"), op, args) {
            Ok(Control::Ret(value)) => value,
            other => panic!("{op:?} returns, not {other:?}"),
        }
    }

    /// The payload of an option.
    fn some(value: &Term) -> Option<Term> {
        match value {
            Term::Apply(_, args) => args.first().cloned(),
            other => panic!("not an option: {other:?}"),
        }
    }

    /// Enters a new region.
    fn open(m: &mut Machine<'_>) -> usize {
        m.open_scope("s".into(), &Term::unit());
        m.owner().expect("open")
    }

    /// Leaves the innermost region, which has no children or finalizers.
    fn close(m: &mut Machine<'_>) {
        let Some(Frame::Inside(pi, s)) = m.frames.pop() else {
            panic!("inside a region")
        };
        assert!(matches!(m.close(pi, s, Ok(Term::unit())), Control::Ret(_)));
    }

    /// A pool of two bytes in each of `slots` slots, all 5.
    fn pool(m: &mut Machine<'_>, slots: i32) -> Term {
        let arena = ret(m, RegionOp::ArenaMakeIn, &[int(0), int(128)]);
        let shape = Term::Tuple([int(2), int(slots)].into());
        let args = [some(&arena).expect("an arena"), int(U8), shape, byte(5)];
        some(&ret(m, RegionOp::PoolMake, &args)).expect("a pool")
    }

    fn acquire(m: &mut Machine<'_>, pool: &Term) -> Option<Term> {
        some(&ret(m, RegionOp::PoolAcquire, slice::from_ref(pool)))
    }

    fn free(m: &mut Machine<'_>, pool: &Term) -> i32 {
        match ret(m, RegionOp::PoolFree, slice::from_ref(pool)) {
            Term::Lit(Lit::Int(n)) => n,
            other => panic!("not a count: {other:?}"),
        }
    }

    fn elements(m: &mut Machine<'_>, lease: &Term) -> Vec<u8> {
        let Term::List(items) = ret(m, RegionOp::ArenaElements, slice::from_ref(lease)) else {
            panic!("a list of elements")
        };
        let byte = |it: &Term| match it {
            Term::Lit(Lit::UInt8(n)) => *n,
            other => panic!("not a byte: {other:?}"),
        };
        items.iter().map(byte).collect()
    }

    #[test]
    fn a_slot_in_flight_is_not_reissued_after_its_region_closed() {
        let program = Program::default();
        let mut m = Machine::new(&program, 0);
        open(&mut m);
        let pool = pool(&mut m, 1);
        open(&mut m);
        let lease = acquire(&mut m, &pool).expect("free");
        let sent = m.hand_over(&lease).expect("leased");
        assert_eq!(m.hand_over(&lease), None, "one operation at a time");
        // the region of the lease closes, as a cancelled one does
        close(&mut m);
        assert_eq!(free(&mut m, &pool), 0);
        assert!(acquire(&mut m, &pool).is_none());
        assert_eq!(m.hand_over(&lease), None, "no lease holds the slot");
        assert!(m.complete(&lease, sent, &[byte(9)]));
        assert!(!m.complete(&lease, sent, &[byte(9)]), "twice");
        assert_eq!(free(&mut m, &pool), 1);
        let next = acquire(&mut m, &pool).expect("free again");
        assert_eq!(elements(&mut m, &next), [5, 5], "late elements are dropped");
        // the same slot under a later generation
        let again = m.hand_over(&next).expect("leased");
        assert_ne!(again, sent);
        assert!(!m.complete(&next, sent, &[byte(9)]));
        assert!(m.complete(&next, again, &[byte(9)]));
        assert_eq!(elements(&mut m, &next), [9, 5]);
    }

    #[test]
    fn a_closed_arena_keeps_its_block_until_the_last_operation_ends() {
        let program = Program::default();
        let mut m = Machine::new(&program, 0);
        open(&mut m);
        let slots = pool(&mut m, 2);
        let [first, second] = [(), ()].map(|()| acquire(&mut m, &slots).expect("free"));
        let one = m.hand_over(&first).expect("leased");
        let two = m.hand_over(&second).expect("leased");
        close(&mut m);
        let kept = |m: &Machine<'_>| m.lambda.arenas.values().any(|it| it.block.is_some());
        assert!(!m.complete(&first, two, &[]), "of the other slot");
        assert!(m.complete(&first, one, &[]));
        assert!(kept(&m), "the second operation goes on");
        assert!(m.complete(&second, two, &[]));
        assert!(!kept(&m));
        assert!(!m.complete(&second, two, &[]));
        // another arena after it lends its slots as ever
        open(&mut m);
        let slots = pool(&mut m, 1);
        assert!(acquire(&mut m, &slots).is_some());
        close(&mut m);
        assert!(!kept(&m));
    }
}
