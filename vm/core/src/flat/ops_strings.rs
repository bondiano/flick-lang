//! Borrowed string and byte views and O(1) UTF-16 indexing helpers on [`FlatHeap`].

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::layout::{OBJ_BYTES, OBJ_STRING, OBJ_UTF16, word0_kind, word1_aux_id};
use super::val::FlatVal;
use crate::heap::{AsciiState, Data, Error, StringRef, StringUnits};
use crate::sandbox::LimitKind;
use crate::shared_bytes::SharedBytes;

impl FlatHeap {
    /// The contents of a `Bytes` value, in place; a plugin's are taken out of
    /// it the first time. `Bytes` never change, and the buffer stays put while
    /// a reference to `val` is held.
    pub fn bytes_slice(&self, val: FlatVal) -> Result<&[u8], Error> {
        self.shared_bytes(val).map(|bytes| &**bytes)
    }

    /// The contents of a `Bytes` value, to slice or keep without a copy.
    pub fn shared_bytes(&self, val: FlatVal) -> Result<&SharedBytes, Error> {
        let ptr = self.check_ptr(val)?;
        if word0_kind(self.word0(ptr)) != OBJ_BYTES {
            return Err(Error::ExpectedObject);
        }
        match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::Bytes(bytes)) => bytes.bytes(),
            _ => Err(Error::ExpectedObject),
        }
    }

    /// The length of a `Bytes` value, known without a plugin's contents.
    pub fn bytes_len(&self, val: FlatVal) -> Result<usize, Error> {
        let ptr = self.check_ptr(val)?;
        match Self::cold_idx_of_header(self.word0(ptr), self.word1(ptr))
            .and_then(|idx| self.cold_get(idx))
        {
            Some(ColdObject::Bytes(bytes)) => Ok(bytes.len()),
            _ => Err(Error::ExpectedObject),
        }
    }

    /// Returns a read-only view of a string without mutating `FlatHeap`.
    pub fn string_ref(&self, val: FlatVal) -> Result<StringRef<'_>, Error> {
        self.admit_ordinary(val)?;
        let ptr = self.check_ptr(val)?;
        let kind = word0_kind(self.word0(ptr));
        let aux = word1_aux_id(self.word1(ptr));
        match (kind, self.cold_get(aux)) {
            (OBJ_STRING, Some(ColdObject::String { text, ascii, .. })) => {
                Ok(StringRef::Utf8(text.as_str(), *ascii))
            }
            (OBJ_UTF16, Some(ColdObject::Utf16(units))) => Ok(StringRef::Utf16(units.as_slice())),
            _ => Err(Error::ExpectedString),
        }
    }

    /// Returns cached UTF-16 code units for a string without mutating `FlatHeap`.
    #[must_use]
    pub fn cached_utf16(&self, val: FlatVal) -> Option<&[u16]> {
        let ptr = self.check_ptr(val).ok()?;
        let kind = word0_kind(self.word0(ptr));
        let aux = word1_aux_id(self.word1(ptr));
        match (kind, self.cold_get(aux)) {
            (OBJ_UTF16, Some(ColdObject::Utf16(units))) => Some(units.as_slice()),
            (
                OBJ_STRING,
                Some(ColdObject::String {
                    utf16_cache: Some(units),
                    ..
                }),
            ) => Some(units),
            _ => None,
        }
    }

    /// Returns an O(1)-indexable [`StringUnits`] view of `val`, classifying
    /// ASCII strings in place and lazily populating the per-string UTF-16 cache
    /// for non-ASCII strings.
    pub fn string_units(&mut self, val: FlatVal) -> Result<StringUnits<'_>, Error> {
        self.admit_ordinary(val)?;
        let ptr = self.check_ptr(val)?;
        let kind = word0_kind(self.word0(ptr));
        let aux = word1_aux_id(self.word1(ptr));
        match kind {
            OBJ_UTF16 => self.units_of_text(aux),
            OBJ_STRING => {
                let room =
                    (self.byte_limit).map_or(usize::MAX, |cap| cap.saturating_sub(self.live_bytes));
                let Some(bytes) = self.make_units(aux, room)? else {
                    self.byte_limit_exceeded = true;
                    return Err(Error::LimitExceeded(LimitKind::HeapMemory));
                };
                if bytes > 0 {
                    self.add_live_bytes(bytes);
                }
                self.units_of_text(aux)
            }
            _ => Err(Error::ExpectedString),
        }
    }

    /// Finds out whether the text `idx` is ASCII and makes the UTF-16 units of one
    /// that is not. Tells the bytes they take, or `None` when that is over `room`.
    pub(super) fn make_units(&mut self, idx: u32, room: usize) -> Result<Option<usize>, Error> {
        let Some(ColdObject::String {
            text,
            ascii,
            utf16_cache,
        }) = self.cold_get_mut(idx)
        else {
            return Err(Error::ExpectedString);
        };
        if *ascii == AsciiState::Unknown && text.is_ascii() {
            *ascii = AsciiState::Ascii;
        }
        if *ascii == AsciiState::Ascii || utf16_cache.is_some() {
            return Ok(Some(0));
        }
        *ascii = AsciiState::NonAscii;
        let units: Box<[u16]> = text.encode_utf16().collect();
        let bytes = units.len().saturating_mul(2);
        if bytes > room {
            return Ok(None);
        }
        *utf16_cache = Some(units);
        Ok(Some(bytes))
    }

    /// The units of the text `idx`, which [`Self::make_units`] has seen.
    pub(super) fn units_of_text(&self, idx: u32) -> Result<StringUnits<'_>, Error> {
        match self.cold_get(idx) {
            Some(ColdObject::String {
                text,
                ascii: AsciiState::Ascii,
                ..
            }) => Ok(StringUnits::Ascii(text.as_bytes())),
            Some(ColdObject::String {
                utf16_cache: Some(units),
                ..
            }) => Ok(StringUnits::Utf16(units)),
            Some(ColdObject::Utf16(units)) => Ok(StringUnits::Utf16(units)),
            _ => Err(Error::ExpectedString),
        }
    }

    pub fn alloc_string_slice_data(
        &mut self,
        data: Data,
        ascii: AsciiState,
    ) -> Result<FlatVal, Error> {
        let out = match data {
            Data::String(text) => self.alloc_string_with_ascii(text, ascii),
            Data::Utf16(units) => self.alloc_utf16(units),
            _ => return Err(Error::ExpectedString),
        };
        if let Err(err) = self.check_byte_limit() {
            let _ = self.drop_val(out);
            return Err(err);
        }
        Ok(out)
    }

    pub fn alloc_utf16_unit(&mut self, unit: u16) -> Result<FlatVal, Error> {
        let out = if let Ok(byte) = u8::try_from(unit)
            && byte.is_ascii()
        {
            let mut s = String::with_capacity(1);
            s.push(char::from(byte));
            self.alloc_string_with_ascii(s, AsciiState::Ascii)
        } else if let Some(ch) = char::from_u32(u32::from(unit)) {
            let mut s = String::with_capacity(ch.len_utf8());
            s.push(ch);
            self.alloc_string_with_ascii(s, AsciiState::NonAscii)
        } else {
            self.alloc_utf16(vec![unit])
        };
        if let Err(err) = self.check_byte_limit() {
            let _ = self.drop_val(out);
            return Err(err);
        }
        Ok(out)
    }
}
