//! Class dictionaries. Like a record, a dictionary has its values in the words
//! of the heap and shares its labels with all that have the same ones.

use std::sync::RwLock;

use crate::dict_labels::DictLabelId;
use crate::heap::Error;

use super::heap::FlatHeap;
use super::layout::{HEADER_WORDS, OBJ_DICT, word0_kind, word1_aux_id};
use super::val::FlatVal;

/// The labels of a dictionary in the order of its values, each with whether its
/// value is a getter, which makes the method from the dictionary.
pub type DictEntries = [(DictLabelId, bool)];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DictShapeId(u32);

/// All shapes by their ids. A program has one or two for each class, so a
/// search of the list is enough.
static SHAPES: RwLock<Vec<&'static DictEntries>> = RwLock::new(Vec::new());

impl DictShapeId {
    #[must_use]
    pub fn intern(entries: &DictEntries) -> Self {
        let find = |shapes: &[&DictEntries]| shapes.iter().position(|&shape| shape == entries);
        let known = find(&SHAPES.read().expect("dictionary shapes"));
        let id = known.unwrap_or_else(|| {
            let mut shapes = SHAPES.write().expect("dictionary shapes");
            find(&shapes).unwrap_or_else(|| {
                shapes.push(Box::leak(entries.into()));
                shapes.len() - 1
            })
        });
        Self(u32::try_from(id).expect("too many dictionary shapes"))
    }

    #[must_use]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }

    #[must_use]
    pub fn entries(self) -> &'static DictEntries {
        SHAPES.read().expect("dictionary shapes")[self.0 as usize]
    }
}

impl FlatHeap {
    /// Makes a dictionary of `values`, which it takes, one for each entry of
    /// `shape`.
    ///
    /// # Errors
    ///
    /// When there are too many for one object. They are dropped then.
    pub fn alloc_dict(&mut self, shape: DictShapeId, values: &[FlatVal]) -> Result<FlatVal, Error> {
        debug_assert_eq!(shape.entries().len(), values.len());
        let Some(count) = u16::try_from(values.len())
            .ok()
            .filter(|&count| count < u16::MAX)
        else {
            self.drop_values(values.to_vec())?;
            let what = format!("a dictionary of {} entries", values.len());
            return Err(Error::UnsupportedPrimitive(what));
        };
        let words = HEADER_WORDS + values.len();
        let dict = self.alloc_inline_header(OBJ_DICT, 0, count, shape.raw(), words, 0);
        let first = dict.ptr_word_idx().expect("a new object") as usize + HEADER_WORDS;
        for (word, value) in self.words[first..].iter_mut().zip(values) {
            *word = value.raw();
        }
        Ok(dict)
    }

    /// The address of the dictionary `val` and its entries. The value of an
    /// entry is in the slot with the same number.
    ///
    /// # Errors
    ///
    /// When `val` is no dictionary.
    #[inline]
    pub fn dictionary(&self, val: FlatVal) -> Result<(u32, &'static DictEntries), Error> {
        let ptr = self.check_ptr(val)?;
        if word0_kind(self.word0(ptr)) != OBJ_DICT {
            return Err(Error::ExpectedDictionary);
        }
        Ok((
            ptr,
            DictShapeId::from_raw(word1_aux_id(self.word1(ptr))).entries(),
        ))
    }
}
