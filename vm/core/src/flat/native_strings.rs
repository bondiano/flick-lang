//! The texts of strings that native code makes.
//!
//! The words of a string only tell the index of its text, which is outside
//! them. Native code writes those words itself, as for any new object, and asks
//! here for the texts. It names a text by its index, because the heap does not
//! have the words of a new string yet.

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::native_objects::state;
use crate::heap::{AsciiState, StringUnits};

/// The texts of the running native call.
#[derive(Default)]
pub(super) struct NewTexts {
    made: Vec<u32>,
    /// Those of `made` whose string is gone.
    free: Vec<u32>,
}

/// What the text of a string is made of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextKind {
    Utf8 = 0,
    Ascii = 1,
    /// Units that are no valid text, such as half of a pair.
    Utf16 = 2,
    /// The digits of a `BigInt`.
    Digits = 3,
}

/// The bytes a loop may read before it pauses, a few milliseconds of it.
const MOST_READ: usize = 16 << 20;

/// The index of a new text and its kind.
pub type NewText = (u32, TextKind);

impl FlatHeap {
    /// Keeps `text` for a new string. `None` when new objects may not take that
    /// many bytes any more.
    pub fn new_text(&mut self, text: String) -> Option<NewText> {
        self.new_string(string(text))
    }

    /// Like [`Self::new_text`] for units, which become a text if they can.
    pub fn new_units(&mut self, units: Vec<u16>) -> Option<NewText> {
        self.new_string(string_of_units(units))
    }

    /// Keeps `digits` for a new `BigInt`.
    pub fn new_digits(&mut self, digits: String) -> Option<NewText> {
        self.new_string((ColdObject::BigInt(digits), TextKind::Digits))
    }

    /// The digits of a `BigInt`, new or not.
    #[must_use]
    pub fn digits(&self, idx: u32) -> Option<&str> {
        match self.cold_get(idx)? {
            ColdObject::BigInt(digits) => Some(digits),
            _ => None,
        }
    }

    fn new_string(&mut self, (object, kind): (ColdObject, TextKind)) -> Option<NewText> {
        self.take_new_bytes(object.byte_size())?;
        let idx = if let Some(idx) = self.native.texts.free.pop() {
            self.cold[idx as usize] = Some(object);
            idx
        } else {
            let idx = self.push_cold(object);
            self.native.texts.made.push(idx);
            idx
        };
        Some((idx, kind))
    }

    /// The first string followed by the second. `None` when there is no room.
    pub fn join_texts(&mut self, first: u32, second: u32) -> Option<NewText> {
        if let (Some(first), Some(second)) = (self.text(first), self.text(second)) {
            return self.new_text([first, second].concat());
        }
        let units = [self.units(first)?, self.units(second)?].concat();
        self.new_units(units)
    }

    /// The UTF-16 units of a string, new or not.
    #[must_use]
    pub fn units(&self, idx: u32) -> Option<Vec<u16>> {
        match self.cold_get(idx)? {
            ColdObject::String { text, .. } => Some(text.encode_utf16().collect()),
            ColdObject::Utf16(units) => Some(units.clone()),
            _ => None,
        }
    }

    /// The text of a string, new or not. `None` when its units are no text.
    #[must_use]
    pub fn text(&self, idx: u32) -> Option<&str> {
        match self.cold_get(idx)? {
            ColdObject::String { text, .. } => Some(text),
            _ => None,
        }
    }

    /// The count of UTF-16 units in a string, new or not.
    #[must_use]
    pub fn text_len(&self, idx: u32) -> Option<usize> {
        match self.cold_get(idx)? {
            ColdObject::String { text, .. } if text.is_ascii() => Some(text.len()),
            ColdObject::String { text, .. } => Some(text.encode_utf16().count()),
            ColdObject::Utf16(units) => Some(units.len()),
            _ => None,
        }
    }

    /// The UTF-16 units of the text `idx`, which a new string has or an older one.
    /// `None` when there is no room for them.
    pub fn text_units(&mut self, idx: u32, is_new: bool) -> Option<StringUnits<'_>> {
        if matches!(self.cold_get(idx), Some(ColdObject::Utf16(_))) {
            // the units are there already
        } else if is_new {
            let left = self.words[self.native.state + state::LEFT];
            let bytes = self.make_units(idx, usize::try_from(left).ok()?).ok()??;
            self.take_new_bytes(bytes)?;
        } else {
            let room =
                (self.byte_limit).map_or(usize::MAX, |cap| cap.saturating_sub(self.live_bytes));
            let bytes = self.make_units(idx, room).ok()??;
            if bytes > 0 {
                self.add_live_bytes(bytes);
                // a call that makes nothing may have no state
                if self.native.state != 0 {
                    let left = self.native.state + state::LEFT;
                    self.words[left] = self.words[left].saturating_sub(bytes as u64);
                }
            }
        }
        self.units_of_text(idx).ok()
    }

    /// Appends the text `more` to the text `idx`, which one new string has.
    pub fn extend_text(&mut self, idx: u32, more: u32) -> Option<NewText> {
        if self.text(idx).is_none() || self.text(more).is_none() {
            let units = [self.units(idx)?, self.units(more)?].concat();
            let (object, kind) = string_of_units(units);
            self.take_new_bytes(object.byte_size())?;
            self.give_back(idx);
            self.cold[idx as usize] = Some(object);
            return Some((idx, kind));
        }
        self.take_new_bytes(self.text(more)?.len())?;
        let Some(ColdObject::String { mut text, .. }) = self.cold[idx as usize].take() else {
            return None;
        };
        text.push_str(self.text(more)?);
        let (object, kind) = string(text);
        self.cold[idx as usize] = Some(object);
        Some((idx, kind))
    }

    /// Frees the text of a new string that is gone.
    pub fn free_text(&mut self, idx: u32) {
        if self.give_back(idx) {
            self.native.texts.free.push(idx);
        }
    }

    /// Removes a text and lets new objects have its bytes; `false` when it is gone.
    fn give_back(&mut self, idx: u32) -> bool {
        let Some(object) = self.cold[idx as usize].take() else {
            return false;
        };
        let left = self.native.state + state::LEFT;
        let bytes = self.words[left] + object.byte_size() as u64;
        self.words[left] = bytes.min(u32::MAX.into());
        true
    }

    /// Counts the bytes of the texts `idx` that an import reads. That takes time
    /// but no fuel, so a loop pauses before its next turn after too many.
    pub fn count_native_reads(&mut self, idx: &[u32]) {
        let sizes = idx.iter().filter_map(|&idx| self.cold_get(idx));
        let read: usize = sizes.map(ColdObject::byte_size).sum();
        self.native.read = self.native.read.saturating_add(read);
        // a call that makes nothing may have no state
        if self.native.read > MOST_READ && self.native.state != 0 {
            self.pause_loops_below(i64::MAX);
        }
    }

    /// Leaves for native code what the call of an import used up.
    pub fn set_native_work(&mut self, work: usize) {
        self.words[self.native.state + state::WORK] = work as u64;
    }

    fn take_new_bytes(&mut self, bytes: usize) -> Option<()> {
        let left = self.native.state + state::LEFT;
        self.words[left] = self.words[left].checked_sub(bytes as u64)?;
        Some(())
    }

    /// Leaves the texts of the new objects to the heap.
    pub(super) fn adopt_texts(&mut self) {
        let texts = &mut self.native.texts;
        texts.made.clear();
        self.flat_stats.cold_objects_allocated -= texts.free.len();
        self.cold_free.append(&mut texts.free);
    }

    /// Forgets the texts of the new objects.
    pub(super) fn abandon_texts(&mut self) {
        let texts = &mut self.native.texts;
        texts.free.clear();
        self.flat_stats.cold_objects_allocated -= texts.made.len();
        for &idx in &texts.made {
            self.cold[idx as usize] = None;
        }
        self.cold_free.append(&mut texts.made);
    }
}

fn string(text: String) -> (ColdObject, TextKind) {
    let (ascii, kind) = if text.is_ascii() {
        (AsciiState::Ascii, TextKind::Ascii)
    } else {
        (AsciiState::Unknown, TextKind::Utf8)
    };
    let object = ColdObject::String {
        text,
        ascii,
        utf16_cache: None,
    };
    (object, kind)
}

fn string_of_units(units: Vec<u16>) -> (ColdObject, TextKind) {
    match String::from_utf16(&units) {
        Ok(text) => string(text),
        Err(_) => (ColdObject::Utf16(units), TextKind::Utf16),
    }
}

#[cfg(test)]
#[path = "native_strings_tests.rs"]
mod tests;
