//! Changing the items of a list one after another without an object for each.
//!
//! Code that hands the items of a flat list to a function needs an object to
//! pass. The functions here take a `spare`: the object of an earlier item, or
//! [`FlatVal::UNIT`]. As long as nothing else keeps that object, the next item
//! moves into it.

use std::mem;

use super::flat_items::ItemHeader;
use super::heap::FlatHeap;
use super::interners::TAG_TUPLE;
use super::layout::{HEADER_WORDS, MAX_ITEM_FIELDS, block_size, item_words, word1_cap_words};
use super::ops::tagged_header;
use super::val::FlatVal;
use crate::heap::Error;

impl FlatHeap {
    /// The object `spare` when nothing else has it and it has this header.
    fn usable_spare(&self, spare: FlatVal, header: ItemHeader) -> Option<usize> {
        let ptr = spare.ptr_word_idx()?;
        ([self.word0(ptr), self.word1(ptr)] == header).then_some(ptr as usize + HEADER_WORDS)
    }

    /// Releases the values in the `len` words from `first` on.
    fn release_words(&mut self, first: usize, len: usize) -> Result<(), Error> {
        for at in first..first + len {
            let value = mem::replace(&mut self.words[at], FlatVal::UNIT.raw());
            self.drop_val(FlatVal::from_raw(value))?;
        }
        Ok(())
    }

    /// The item `at` of the list at `ptr`, which keeps it. An object made for it
    /// stays in `spare` as well.
    pub fn lend_item(
        &mut self,
        ptr: u32,
        at: usize,
        spare: &mut FlatVal,
    ) -> Result<FlatVal, Error> {
        let Some(header) = self.items_header(ptr) else {
            return self.dup(self.slot(ptr, at));
        };
        let (from, stride) = self.item_place(ptr, at);
        if let Some(to) = self.usable_spare(*spare, header) {
            self.release_words(to, stride)?;
            self.copy_counted(from..from + stride, to);
        } else {
            let item = self.item(ptr, at)?;
            self.drop_val(mem::replace(spare, item))?;
        }
        self.dup(*spare)
    }

    /// Takes the item `at` out of `list`, which nothing else has, and leaves
    /// nothing in its place.
    pub fn take_item(
        &mut self,
        list: FlatVal,
        at: usize,
        spare: &mut FlatVal,
    ) -> Result<FlatVal, Error> {
        let ptr = self.check_ptr(list)?;
        let (from, stride) = self.item_place(ptr, at);
        let Some(header) = self.items_header(ptr) else {
            let item = mem::replace(&mut self.words[from], FlatVal::UNIT.raw());
            return Ok(FlatVal::from_raw(item));
        };
        let item = if self.usable_spare(*spare, header).is_some() {
            mem::replace(spare, FlatVal::UNIT)
        } else {
            self.alloc_item(header)
        };
        let to = item.ptr_word_idx().expect("an object") as usize + HEADER_WORDS;
        self.words.copy_within(from..from + stride, to);
        self.words[from..from + stride].fill(FlatVal::UNIT.raw());
        Ok(item)
    }

    /// Whether `list` has the layout of a list that starts with `item`.
    #[must_use]
    pub fn list_fits(&self, list: FlatVal, item: FlatVal) -> bool {
        match list.ptr_word_idx().and_then(|ptr| self.items_header(ptr)) {
            Some(header) => self.fits(header, item),
            None => self.flat_header(item).is_none(),
        }
    }

    /// Puts `item` in the place `at` of `list`, which nothing else has, and
    /// releases what was there. An emptied object goes to `spare`.
    pub fn put_item(
        &mut self,
        list: FlatVal,
        at: usize,
        item: FlatVal,
        spare: &mut FlatVal,
    ) -> Result<(), Error> {
        let ptr = self.check_ptr(list)?;
        let fitting = (self.items_header(ptr)).filter(|&header| self.fits(header, item));
        if fitting.is_none() {
            self.box_items(ptr);
        }
        let (to, stride) = self.item_place(ptr, at);
        self.release_words(to, stride)?;
        let Some(header) = fitting else {
            self.words[to] = item.raw();
            return Ok(());
        };
        if *spare == FlatVal::UNIT
            && let Some(from) = self.usable_spare(item, header)
        {
            self.words.copy_within(from..from + stride, to);
            self.words[from..from + stride].fill(FlatVal::UNIT.raw());
            *spare = item;
        } else {
            self.take_apart(item, to);
        }
        Ok(())
    }

    /// Makes room for `more` items after those of `list`, which nothing else
    /// has.
    fn grow_list(&mut self, list: FlatVal, more: usize) -> Result<FlatVal, Error> {
        let ptr = self.check_ptr(list)?;
        let (first, stride) = item_words(self.word0(ptr));
        let used = first + self.list_len(ptr) * stride;
        let needed = used + more * stride;
        if needed <= word1_cap_words(self.word1(ptr)) {
            return Ok(list);
        }
        let words = block_size(needed.max(2 * used));
        self.reserve_growth_bytes(words * 8)?;
        let len = self.list_len(ptr);
        let ptr = self.move_to_larger_block(ptr, used, words);
        self.set_list_len(ptr, len);
        let gen14 = self.stamp_gen(ptr);
        Ok(FlatVal::ptr(ptr, gen14))
    }
}

/// The items of a list in the making. While all of them fit in a flat list they
/// go straight into one.
#[derive(Debug, Default)]
pub struct ListOut {
    items: Vec<FlatVal>,
    list: Option<FlatVal>,
    room: usize,
}

impl ListOut {
    /// For a list of about `room` items.
    #[must_use]
    pub const fn new(room: usize) -> Self {
        Self {
            items: Vec::new(),
            list: None,
            room,
        }
    }

    /// Adds `item`. When this fails the item is released, and the others stay.
    #[inline]
    pub fn push(&mut self, heap: &mut FlatHeap, item: FlatVal) -> Result<(), Error> {
        if self.list.is_none() && !(self.items.is_empty() && heap.flat_header(item).is_some()) {
            if self.items.is_empty() {
                self.items.reserve(self.room);
            }
            self.items.push(item);
            return Ok(());
        }
        self.push_flat(heap, item)
    }

    fn push_flat(&mut self, heap: &mut FlatHeap, item: FlatVal) -> Result<(), Error> {
        let list = match (self.list, heap.flat_header(item)) {
            (Some(list), _) => list,
            (None, Some(header)) => heap.alloc_flat_list(header, self.room.max(1)),
            (None, None) => heap.alloc_list(&[]),
        };
        self.list = Some(list);
        let list = match heap.grow_list(list, 1) {
            Ok(list) => list,
            Err(err) => {
                heap.drop_val(item)?;
                return Err(err);
            }
        };
        self.list = Some(list);
        let ptr = heap.check_ptr(list)?;
        let at = heap.list_len(ptr);
        if (heap.items_header(ptr)).is_some_and(|header| heap.fits(header, item)) {
            let (to, _) = heap.item_place(ptr, at);
            heap.take_apart(item, to);
        } else {
            heap.box_items(ptr);
            heap.set_slot(ptr, at, item);
        }
        heap.set_list_len(ptr, at + 1);
        Ok(())
    }

    /// Adds the item `at` of the list at `ptr`, which keeps it.
    pub fn push_from(&mut self, heap: &mut FlatHeap, ptr: u32, at: usize) -> Result<(), Error> {
        if let Some(header) = heap.items_header(ptr) {
            if self.items.is_empty() && self.list.is_none() {
                self.list = Some(heap.alloc_flat_list(header, self.room.max(1)));
            }
            if let Some(to) = self.next_place(heap, header, &[])? {
                let (from, stride) = heap.item_place(ptr, at);
                heap.copy_counted(from..from + stride, to);
                return Ok(());
            }
        }
        let item = heap.item(ptr, at)?;
        self.push(heap, item)
    }

    /// Adds a tuple of `fields`, which it takes in any case.
    pub fn push_tuple(&mut self, heap: &mut FlatHeap, fields: &[FlatVal]) -> Result<(), Error> {
        let len = fields.len();
        let header = tagged_header(TAG_TUPLE, len, len, block_size(HEADER_WORDS + len))
            .filter(|_| (1..=usize::from(MAX_ITEM_FIELDS)).contains(&len));
        if let Some(header) = header {
            if self.items.is_empty() && self.list.is_none() {
                self.list = Some(heap.alloc_flat_list(header, self.room.max(1)));
            }
            if let Some(to) = self.next_place(heap, header, fields)? {
                for (word, field) in heap.words[to..to + len].iter_mut().zip(fields) {
                    *word = field.raw();
                }
                return Ok(());
            }
        }
        let tuple = heap.construct_tagged(TAG_TUPLE, len, fields);
        self.push(heap, tuple)
    }

    /// The first word of a new item after the others, when the list is flat and
    /// its items have this header. Without memory for it, `fields` are released.
    fn next_place(
        &mut self,
        heap: &mut FlatHeap,
        header: ItemHeader,
        fields: &[FlatVal],
    ) -> Result<Option<usize>, Error> {
        let Some(list) = self.list else {
            return Ok(None);
        };
        if heap.items_header(heap.check_ptr(list)?) != Some(header) {
            return Ok(None);
        }
        let list = match heap.grow_list(list, 1) {
            Ok(list) => list,
            Err(err) => {
                heap.drop_values(fields.to_vec())?;
                return Err(err);
            }
        };
        self.list = Some(list);
        let ptr = heap.check_ptr(list)?;
        let len = heap.list_len(ptr);
        heap.set_list_len(ptr, len + 1);
        Ok(Some(heap.item_place(ptr, len).0))
    }

    /// The list of all items.
    pub fn finish(&mut self, heap: &mut FlatHeap) -> Result<FlatVal, Error> {
        let list = match self.list.take() {
            Some(list) => list,
            None => heap.alloc_list(&mem::take(&mut self.items)),
        };
        if let Err(err) = heap.check_byte_limit() {
            let _ = heap.drop_val(list);
            return Err(err);
        }
        Ok(list)
    }

    /// Releases all items after an error.
    pub fn release(&mut self, heap: &mut FlatHeap) {
        let mut roots = Vec::new();
        self.drain_into(&mut roots);
        let _ = heap.drop_values(roots);
    }

    /// Hands over all values this has.
    pub fn drain_into(&mut self, roots: &mut Vec<FlatVal>) {
        roots.append(&mut self.items);
        roots.extend(self.list.take());
    }
}
