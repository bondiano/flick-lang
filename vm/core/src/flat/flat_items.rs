//! Lists that keep the fields of their items side by side.
//!
//! The first item of a list picks its layout: when it is a record, a tuple or
//! the only constructor of a type and has a few plain fields, and all others
//! have the same header, the list takes the items apart. One with a `Ref` stays
//! an object: what changes is in its cells, and code that writes to them needs
//! it as a whole. The header they share
//! follows that of the list, so an item can become an object again without
//! knowing its type. An item with another header turns the whole list back into
//! an [`OBJ_LIST`], in the same block, which its slices and iterators cannot
//! tell: both layouts count items.

use std::ops::Range;
use std::sync::Arc;

use super::heap::FlatHeap;
use super::interners::{TAG_TUPLE, TagId};
use super::layout::{
    HEADER_WORDS, ITEM_HEADER_WORDS, MAX_ITEM_FIELDS, OBJ_CELL, OBJ_FLAG_ORDINARY_TAG,
    OBJ_FLAG_REORDERED_RECORD, OBJ_FLAG_REUSE_ELIGIBLE, OBJ_FLAG_SCRATCH_ARENA, OBJ_FLAT_LIST,
    OBJ_LIST, OBJ_RECORD, OBJ_TAGGED, item_words, pack_word0, pack_word1, word0_flags, word0_kind,
    word0_refcount, word0_slot_count, word0_with_refcount, word1_aux_id, word1_cap_words,
    word1_meta,
};
use super::val::FlatVal;
use crate::heap::Error;

/// The two words an object starts with, for an object with one owner in a block
/// of its size.
pub type ItemHeader = [u64; 2];

/// The flags that say something about the fields.
const KEPT_FLAGS: u8 = OBJ_FLAG_ORDINARY_TAG | OBJ_FLAG_REORDERED_RECORD;
/// The flags of objects a list can take apart.
const PLAIN_FLAGS: u8 = KEPT_FLAGS | OBJ_FLAG_SCRATCH_ARENA | OBJ_FLAG_REUSE_ELIGIBLE;

impl FlatHeap {
    /// Tells the heap the constructors that are the only one of their type, in
    /// the order of their numbers. Without them, new lists hold objects.
    pub fn set_sole_tags(&mut self, tags: Option<Arc<[TagId]>>) {
        self.sole_tags = tags;
    }

    /// The object of `item` and its header in a list that could take it apart.
    fn item_header(&self, item: FlatVal) -> Option<(u32, ItemHeader)> {
        let ptr = item.ptr_word_idx()?;
        let (w0, w1) = (self.word0(ptr), self.word1(ptr));
        let (kind, flags, fields) = (word0_kind(w0), word0_flags(w0), word0_slot_count(w0));
        let is_plain = matches!(kind, OBJ_RECORD | OBJ_TAGGED)
            && flags & !PLAIN_FLAGS == 0
            && (1..=MAX_ITEM_FIELDS).contains(&fields);
        is_plain.then(|| {
            let words = HEADER_WORDS + usize::from(fields);
            let w0 = pack_word0(kind, flags & KEPT_FLAGS, fields, 1);
            (
                ptr,
                [w0, pack_word1(word1_aux_id(w1), words, word1_meta(w1))],
            )
        })
    }

    /// The header all of `items` have in common, if a list of them is flat.
    pub(super) fn shared_header(&self, items: &[FlatVal]) -> Option<ItemHeader> {
        let (first, others) = items.split_first()?;
        let header = self.flat_header(*first)?;
        others
            .iter()
            .all(|&item| self.fits(header, item))
            .then_some(header)
    }

    /// The header of the items of a list that starts with `item`, if it is flat.
    pub(super) fn flat_header(&self, item: FlatVal) -> Option<ItemHeader> {
        let sole_tags = self.sole_tags.as_ref()?;
        let (ptr, header) = self.item_header(item)?;
        let tag = TagId::from_raw(word1_aux_id(header[1]));
        let is_flat = word0_kind(header[0]) == OBJ_RECORD
            || tag == TAG_TUPLE
            || sole_tags.binary_search(&tag).is_ok();
        (is_flat && !self.has_ref(ptr)).then_some(header)
    }

    fn has_ref(&self, ptr: u32) -> bool {
        let first = ptr as usize + HEADER_WORDS;
        let fields = usize::from(word0_slot_count(self.word0(ptr)));
        self.words[first..first + fields].iter().any(|&field| {
            let field = FlatVal::from_raw(field).ptr_word_idx();
            field.is_some_and(|cell| word0_kind(self.word0(cell)) == OBJ_CELL)
        })
    }

    pub(super) fn fits(&self, header: ItemHeader, item: FlatVal) -> bool {
        self.item_header(item).is_some_and(|(_, own)| own == header)
    }

    /// The header of the items of the list at `ptr`, if it is flat.
    #[must_use]
    pub fn items_header(&self, ptr: u32) -> Option<ItemHeader> {
        let first = ptr as usize + HEADER_WORDS;
        (word0_kind(self.word0(ptr)) == OBJ_FLAT_LIST)
            .then(|| [self.words[first], self.words[first + 1]])
    }

    /// The word of the item `at` of the list at `ptr`, and the words it has.
    pub(super) fn item_place(&self, ptr: u32, at: usize) -> (usize, usize) {
        let (first, stride) = item_words(self.word0(ptr));
        (ptr as usize + first + at * stride, stride)
    }

    /// The item `at` of the list at `ptr` as an object: its slots follow
    /// [`HEADER_WORDS`] after the returned word, which is inside the list when
    /// that is flat, and its header is the returned one. `None` when the item is
    /// no object.
    #[expect(
        clippy::cast_possible_truncation,
        reason = "addresses in the heap have 32 bits"
    )]
    #[must_use]
    pub fn item_object(&self, ptr: u32, at: usize) -> Option<(u32, ItemHeader)> {
        let (place, _) = self.item_place(ptr, at);
        if let Some(header) = self.items_header(ptr) {
            return Some(((place - HEADER_WORDS) as u32, header));
        }
        let object = FlatVal::from_raw(self.words[place]).ptr_word_idx()?;
        Some((object, [self.word0(object), self.word1(object)]))
    }

    /// An empty flat list with room for `room` items.
    pub(super) fn alloc_flat_list(&mut self, header: ItemHeader, room: usize) -> FlatVal {
        let stride = word0_slot_count(header[0]);
        let words = HEADER_WORDS + ITEM_HEADER_WORDS + room * usize::from(stride);
        let list = self.alloc_inline_header(OBJ_FLAT_LIST, 0, stride, 0, words, 0);
        let first = list.ptr_word_idx().expect("a new object") as usize + HEADER_WORDS;
        self.words[first..first + ITEM_HEADER_WORDS].copy_from_slice(&header);
        list
    }

    /// Makes a flat list of `items`, which have this header.
    pub(super) fn alloc_flat_items(&mut self, header: ItemHeader, items: &[FlatVal]) -> FlatVal {
        let list = self.alloc_flat_list(header, items.len());
        let ptr = list.ptr_word_idx().expect("a new object");
        for (at, &item) in items.iter().enumerate() {
            let (to, _) = self.item_place(ptr, at);
            self.take_apart(item, to);
        }
        self.set_list_len(ptr, items.len());
        list
    }

    /// Moves the fields of `item` to the words from `to` on. Only when something
    /// else has the item too are they copied.
    pub(super) fn take_apart(&mut self, item: FlatVal, to: usize) {
        let ptr = item.ptr_word_idx().expect("an item that fits");
        let w0 = self.word0(ptr);
        let first = ptr as usize + HEADER_WORDS;
        let fields = usize::from(word0_slot_count(w0));
        if word0_refcount(w0) == 1 {
            self.words.copy_within(first..first + fields, to);
            self.stats.drops += 1;
            self.free_emptied(ptr);
        } else {
            self.copy_counted(first..first + fields, to);
            self.drop_val(item).expect("an item that fits");
        }
    }

    /// Frees the object at `ptr`, whose fields went elsewhere.
    fn free_emptied(&mut self, ptr: u32) {
        let words = word1_cap_words(self.word1(ptr));
        self.stats.frees += 1;
        self.stats.live_objects -= 1;
        self.sub_live_bytes(words * 8);
        self.free_block(ptr, words);
    }

    /// Copies the values in the words `from` to the words from `to` on.
    pub(super) fn copy_counted(&mut self, from: Range<usize>, to: usize) {
        for (to, from) in (to..).zip(from) {
            let value = FlatVal::from_raw(self.words[from]);
            self.dup(value).expect("a value of this heap");
            self.words[to] = value.raw();
        }
    }

    /// The item `at` of the list at `ptr`, which keeps it.
    #[inline]
    pub fn item(&mut self, ptr: u32, at: usize) -> Result<FlatVal, Error> {
        let Some(header) = self.items_header(ptr) else {
            return self.dup(self.slot(ptr, at));
        };
        let (from, stride) = self.item_place(ptr, at);
        let item = self.alloc_item(header);
        let to = item.ptr_word_idx().expect("a new object") as usize + HEADER_WORDS;
        self.copy_counted(from..from + stride, to);
        Ok(item)
    }

    /// An object with this header whose fields hold anything.
    pub(super) fn alloc_item(&mut self, [w0, w1]: ItemHeader) -> FlatVal {
        let (kind, flags, fields) = (word0_kind(w0), word0_flags(w0), word0_slot_count(w0));
        let words = word1_cap_words(w1);
        self.alloc_inline_header(kind, flags, fields, word1_aux_id(w1), words, word1_meta(w1))
    }

    /// The items of `list`, which keeps them.
    pub fn items(&mut self, list: FlatVal) -> Result<Vec<FlatVal>, Error> {
        let (_, _, len) = self.list_view(list)?;
        self.items_in(list, 0..len)
    }

    /// The items of `list` in `range`, which is inside of it.
    pub fn items_in(&mut self, list: FlatVal, range: Range<usize>) -> Result<Vec<FlatVal>, Error> {
        let (backing, offset, _) = self.list_view(list)?;
        let ptr = self.check_id(backing)?;
        let mut items = Vec::with_capacity(range.len());
        for at in offset + range.start..offset + range.end {
            match self.item(ptr, at) {
                Ok(item) => items.push(item),
                Err(err) => {
                    self.drop_values(items)?;
                    return Err(err);
                }
            }
        }
        Ok(items)
    }

    /// `list` with an object for each item, for code that compares or moves the
    /// items often.
    pub fn list_of_objects(&mut self, list: FlatVal) -> Result<FlatVal, Error> {
        let (backing, _, len) = self.list_view(list)?;
        let ptr = self.check_id(backing)?;
        if self.items_header(ptr).is_none() {
            return Ok(list);
        }
        if self.is_unique_flat_list(list)?.is_some() {
            self.box_items(ptr);
            return Ok(list);
        }
        let items = self.items(list)?;
        let objects = self.alloc_inline_header(OBJ_LIST, 0, 0, 0, HEADER_WORDS + len, 0);
        let ptr = objects.ptr_word_idx().expect("a new object");
        for (at, item) in items.into_iter().enumerate() {
            self.set_slot(ptr, at, item);
        }
        self.set_list_len(ptr, len);
        self.drop_val(list)?;
        Ok(objects)
    }

    /// Makes an object of each item of the list at `ptr`, if it is flat. The
    /// list stays where it is, whoever has it.
    pub(super) fn box_items(&mut self, ptr: u32) {
        let Some(header) = self.items_header(ptr) else {
            return;
        };
        for at in 0..self.list_len(ptr) {
            let (from, stride) = self.item_place(ptr, at);
            let item = self.alloc_item(header);
            let to = item.ptr_word_idx().expect("a new object") as usize + HEADER_WORDS;
            self.words.copy_within(from..from + stride, to);
            // this word is before those of the items still to move
            self.words[ptr as usize + HEADER_WORDS + at] = item.raw();
        }
        let owners = word0_refcount(self.word0(ptr));
        self.words[ptr as usize] = word0_with_refcount(pack_word0(OBJ_LIST, 0, 0, 0), owners);
    }
}
