//! Iterators. One of a list is a cell with the index of the next item, whose
//! list, end and spare object come after the words native code has in a cell.
//! Those words read as numbers, so all of them count as slots. One of a
//! generator is only its number.

#![expect(
    clippy::cast_possible_truncation,
    reason = "execution ID fits u32 FlatHeap header aux field"
)]

use super::cold::ColdObject;
use super::heap::{FlatHeap, FlatId};
use super::layout::{
    CELL_BEFORE, CELL_NEXT, HEADER_WORDS, ITER_END, ITER_ITEMS, ITER_SPARE, ITER_WORDS,
    OBJ_FLAG_COLD_PAYLOAD, OBJ_LIST_ITER, payload32_of_bits, word0_flags, word0_kind, word1_aux_id,
};
use super::ops_kernel_lazy::{FlatListIterBranch, FlatSeqNext};
use super::val::FlatVal;
use crate::heap::Error;

const SLOTS: u16 = (ITER_WORDS - HEADER_WORDS) as u16;
const ITEMS_SLOT: usize = ITER_ITEMS - HEADER_WORDS;
const END_SLOT: usize = ITER_END - HEADER_WORDS;
const SPARE_SLOT: usize = ITER_SPARE - HEADER_WORDS;

/// An iterator an execution may use.
enum Iter {
    /// The words of one over a list.
    List(u32),
    /// The number of the generator, `None` once it was closed.
    Generator(Option<usize>),
}

fn index(at: usize) -> FlatVal {
    FlatVal::from_int(i32::try_from(at).expect("a list the heap can hold"))
}

impl FlatHeap {
    /// An iterator over the items of `backing` from `next` to `end`.
    pub fn alloc_list_iter(
        &mut self,
        execution: usize,
        backing: FlatVal,
        next: usize,
        end: usize,
    ) -> (FlatId, FlatVal) {
        let iter =
            self.alloc_inline_header(OBJ_LIST_ITER, 0, SLOTS, execution as u32, ITER_WORDS, 0);
        let ptr = iter.ptr_word_idx().expect("an iterator");
        self.set_slot(ptr, 0, index(next));
        self.words[ptr as usize + CELL_NEXT] = 0;
        self.words[ptr as usize + CELL_BEFORE] = 0;
        self.set_slot(ptr, ITEMS_SLOT, backing);
        self.set_slot(ptr, END_SLOT, index(end));
        self.set_slot(ptr, SPARE_SLOT, FlatVal::UNIT);
        (FlatId::from_ptr_val(iter).expect("iter id"), iter)
    }

    pub fn alloc_generator_iter(&mut self, execution: usize, id: Option<usize>) -> FlatVal {
        self.alloc_cold(
            OBJ_LIST_ITER,
            OBJ_FLAG_COLD_PAYLOAD,
            ColdObject::Iterator { execution, id },
        )
    }

    /// The items of the list iterator at `ptr`, the index of the next one and
    /// where they end.
    pub(super) fn list_iter(&self, ptr: u32) -> (FlatVal, usize, usize) {
        let at = |slot| payload32_of_bits(self.slot(ptr, slot).raw()) as usize;
        (self.slot(ptr, ITEMS_SLOT), at(0), at(END_SLOT))
    }

    fn open_iter(&self, execution: usize, iter: FlatVal) -> Result<Iter, Error> {
        let ptr = self.check_ptr(iter).map_err(|_| Error::ExpectedIterator)?;
        let (w0, aux) = (self.word0(ptr), word1_aux_id(self.word1(ptr)));
        if word0_kind(w0) != OBJ_LIST_ITER {
            return Err(Error::ExpectedIterator);
        }
        let (owner, found) = if word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD == 0 {
            (aux as usize, Iter::List(ptr))
        } else {
            let Some(ColdObject::Iterator { execution, id }) = self.cold_get(aux) else {
                return Err(Error::ExpectedIterator);
            };
            (*execution, Iter::Generator(*id))
        };
        if owner == execution {
            Ok(found)
        } else {
            Err(Error::ForeignIterator)
        }
    }

    /// Moves the list iterator at `ptr` on and returns the list and the index of
    /// the item it was at.
    fn next_of(&mut self, ptr: u32) -> Option<(FlatVal, usize)> {
        let (items, next, end) = self.list_iter(ptr);
        (next < end).then(|| {
            self.set_slot(ptr, 0, index(next + 1));
            (items, next)
        })
    }

    /// The item `at` of the list `items` for the iterator at `ptr`.
    fn item_for(&mut self, ptr: u32, items: FlatVal, at: usize) -> Result<FlatVal, Error> {
        let list = self.check_ptr(items)?;
        if self.items_header(list).is_none() {
            return self.project(items, at);
        }
        let mut spare = self.slot(ptr, SPARE_SLOT);
        let item = self.lend_item(list, at, &mut spare);
        self.set_slot(ptr, SPARE_SLOT, spare);
        item
    }

    pub fn advance_iter(&mut self, execution: usize, iter: FlatVal) -> Result<FlatSeqNext, Error> {
        Ok(match self.open_iter(execution, iter)? {
            Iter::List(ptr) => match self.next_of(ptr) {
                Some((items, at)) => FlatSeqNext::Element(self.item_for(ptr, items, at)?),
                None => FlatSeqNext::Exhausted,
            },
            Iter::Generator(Some(id)) => FlatSeqNext::DriveGenerator(id),
            Iter::Generator(None) => FlatSeqNext::Exhausted,
        })
    }

    /// Fast-path list-iterator step for `Instr::SeqNextBranch`: advances in place
    /// without allocating an `Option` (and without touching element refcounts when
    /// `!need_elem`), returning `Fallback` untouched for generators, foreign
    /// executions, or non-iterators.
    pub fn advance_list_iter_branch(
        &mut self,
        execution: usize,
        iter: FlatVal,
        need_elem: bool,
    ) -> Result<FlatListIterBranch, Error> {
        Ok(match self.open_iter(execution, iter) {
            Ok(Iter::List(ptr)) => match self.next_of(ptr) {
                Some((items, at)) if need_elem => {
                    FlatListIterBranch::Element(Some(self.item_for(ptr, items, at)?))
                }
                Some(_) => FlatListIterBranch::Element(None),
                None => FlatListIterBranch::Exhausted,
            },
            Ok(Iter::Generator(None)) => FlatListIterBranch::Exhausted,
            Ok(Iter::Generator(Some(_))) | Err(_) => FlatListIterBranch::Fallback,
        })
    }

    pub fn close_iter(&mut self, execution: usize, iter: FlatVal) -> Result<(), Error> {
        self.open_iter(execution, iter)?;
        self.detach_iter(iter)?;
        Ok(())
    }

    /// Closes the iterator and returns the number of its generator.
    pub fn detach_iter(&mut self, iter: FlatVal) -> Result<Option<usize>, Error> {
        let Ok(ptr) = self.check_ptr(iter) else {
            return Ok(None);
        };
        let w0 = self.word0(ptr);
        if word0_kind(w0) != OBJ_LIST_ITER {
            return Ok(None);
        }
        if word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD == 0 {
            let (items, _, end) = self.list_iter(ptr);
            self.set_slot(ptr, 0, index(end));
            let spare = self.slot(ptr, SPARE_SLOT);
            self.set_slot(ptr, ITEMS_SLOT, FlatVal::UNIT);
            self.set_slot(ptr, SPARE_SLOT, FlatVal::UNIT);
            self.drop_val(items)?;
            self.drop_val(spare)?;
            return Ok(None);
        }
        let cold = word1_aux_id(self.word1(ptr));
        Ok(match self.cold_get_mut(cold) {
            Some(ColdObject::Iterator { id, .. }) => id.take(),
            _ => None,
        })
    }
}
