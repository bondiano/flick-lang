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

/// The index of a new text, and whether it is ASCII.
pub type NewText = (u32, bool);

impl FlatHeap {
    /// Keeps `text` for a new string. `None` when new objects may not take that
    /// many bytes any more.
    pub fn new_text(&mut self, text: String) -> Option<NewText> {
        let is_ascii = text.is_ascii();
        let object = string(text, is_ascii);
        self.take_new_bytes(object.byte_size())?;
        let idx = if let Some(idx) = self.native.texts.free.pop() {
            self.cold[idx as usize] = Some(object);
            idx
        } else {
            let idx = self.push_cold(object);
            self.native.texts.made.push(idx);
            idx
        };
        Some((idx, is_ascii))
    }

    /// The text of a string, new or not.
    #[must_use]
    pub fn text(&self, idx: u32) -> Option<&str> {
        match self.cold_get(idx)? {
            ColdObject::String { text, .. } => Some(text),
            _ => None,
        }
    }

    /// The UTF-16 units of the text `idx`, which a new string has or an older one.
    /// `None` when there is no room for them.
    pub fn text_units(&mut self, idx: u32, is_new: bool) -> Option<StringUnits<'_>> {
        if is_new {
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
        self.take_new_bytes(self.text(more)?.len())?;
        let Some(ColdObject::String { mut text, .. }) = self.cold[idx as usize].take() else {
            return None;
        };
        text.push_str(self.text(more)?);
        let is_ascii = text.is_ascii();
        self.cold[idx as usize] = Some(string(text, is_ascii));
        Some((idx, is_ascii))
    }

    /// Frees the text of a new string that is gone.
    pub fn free_text(&mut self, idx: u32) {
        if let Some(object) = self.cold[idx as usize].take() {
            let left = self.native.state + state::LEFT;
            let bytes = self.words[left] + object.byte_size() as u64;
            self.words[left] = bytes.min(u32::MAX.into());
            self.native.texts.free.push(idx);
        }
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

fn string(text: String, is_ascii: bool) -> ColdObject {
    ColdObject::String {
        text,
        ascii: if is_ascii {
            AsciiState::Ascii
        } else {
            AsciiState::Unknown
        },
        utf16_cache: None,
    }
}

#[cfg(test)]
#[path = "native_strings_tests.rs"]
mod tests;
