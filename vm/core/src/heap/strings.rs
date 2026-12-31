// Zero-copy ASCII fast path and lazy non-ASCII UTF-16 side-cache on `Heap`.

/// Borrowed code-unit view of a VM string (`Data::String` or `Data::Utf16`).
///
/// Invariant: for valid UTF-8 `Data::String(s)`, `s.len() == utf16_len(s)` iff
/// `s.is_ascii()`. Pure-ASCII strings borrow their UTF-8 bytes directly with
/// zero extra allocation; non-ASCII `Data::String` values lazily populate
/// `Heap::utf16_cache`, and `Data::Utf16` borrows its inline `Vec<u16>`.
#[derive(Clone, Copy, Debug)]
pub enum StringUnits<'a> {
    Ascii(&'a [u8]),
    Utf16(&'a [u16]),
}

impl StringUnits<'_> {
    #[inline]
    pub fn len(self) -> usize {
        match self {
            Self::Ascii(bytes) => bytes.len(),
            Self::Utf16(units) => units.len(),
        }
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn get(self, idx: usize) -> Option<u16> {
        match self {
            Self::Ascii(bytes) => bytes.get(idx).copied().map(u16::from),
            Self::Utf16(units) => units.get(idx).copied(),
        }
    }

    #[inline]
    pub fn code_point_at(self, idx: usize) -> Option<i32> {
        match self {
            Self::Ascii(bytes) => bytes.get(idx).copied().map(i32::from),
            Self::Utf16(units) => {
                let first = u32::from(*units.get(idx)?);
                if (0xD800..=0xDBFF).contains(&first)
                    && let Some(&next) = units.get(idx + 1)
                {
                    let second = u32::from(next);
                    if (0xDC00..=0xDFFF).contains(&second) {
                        let cp = 0x10000 + ((first - 0xD800) << 10) + (second - 0xDC00);
                        return i32::try_from(cp).ok();
                    }
                }
                i32::try_from(first).ok()
            }
        }
    }

    /// Materializes `self[lo..hi]` into `(Data, AsciiState)` with zero
    /// intermediate `Vec<u16>` allocation on ASCII and valid UTF-16 slices.
    pub fn slice_to_data(self, lo: usize, hi: usize) -> (Data, AsciiState) {
        if lo >= hi {
            return (Data::String(String::new()), AsciiState::Ascii);
        }
        match self {
            Self::Ascii(bytes) => {
                let slice = str::from_utf8(&bytes[lo..hi]).expect("ASCII bytes are valid UTF-8");
                (Data::String(slice.to_owned()), AsciiState::Ascii)
            }
            Self::Utf16(units) => utf16_slice_to_data(&units[lo..hi]),
        }
    }
}

/// Read-only borrowed view of a VM string without mutating `Heap`.
#[derive(Clone, Copy, Debug)]
pub enum StringRef<'a> {
    Utf8(&'a str, AsciiState),
    Utf16(&'a [u16]),
}

fn utf16_slice_to_data(units: &[u16]) -> (Data, AsciiState) {
    match String::from_utf16(units) {
        Ok(s) => {
            // Every non-ASCII scalar encodes to strictly more UTF-8 bytes than UTF-16 code units.
            let state = if s.len() == units.len() {
                AsciiState::Ascii
            } else {
                AsciiState::Unknown
            };
            (Data::String(s), state)
        }
        Err(_) => (Data::Utf16(units.to_vec()), AsciiState::Unknown),
    }
}

fn utf16_unit_to_data(unit: u16) -> (Data, AsciiState) {
    if let Ok(byte) = u8::try_from(unit)
        && byte.is_ascii()
    {
        let mut s = String::with_capacity(1);
        s.push(char::from(byte));
        (Data::String(s), AsciiState::Ascii)
    } else if let Some(ch) = char::from_u32(u32::from(unit)) {
        let mut s = String::with_capacity(ch.len_utf8());
        s.push(ch);
        (Data::String(s), AsciiState::Unknown)
    } else {
        (Data::Utf16(vec![unit]), AsciiState::Unknown)
    }
}

impl Heap {
    pub fn bytes(&self, value: &Value) -> Result<&[u8], Error> {
        self.shared_bytes(value).map(|bytes| &**bytes)
    }

    /// The contents of a `Bytes` value, to slice or keep without a copy.
    pub fn shared_bytes(&self, value: &Value) -> Result<&SharedBytes, Error> {
        self.admit_ordinary(value)?;
        let Value::Object(id) = value else {
            return Err(Error::PatternKind("bytes"));
        };
        match &self.object(id.id)?.data {
            Data::Bytes(buf) => Ok(buf),
            _ => Err(Error::PatternKind("bytes")),
        }
    }

    /// Returns a read-only view of `value` as UTF-8 (`Data::String`) or UTF-16 (`Data::Utf16`).
    pub fn string_ref(&self, value: &Value) -> Result<StringRef<'_>, Error> {
        self.admit_ordinary(value)?;
        let Value::Object(id) = value else {
            return Err(Error::ExpectedString);
        };
        let object = self.object(id.id)?;
        match &object.data {
            Data::String(s) => Ok(StringRef::Utf8(s.as_str(), object.ascii_state)),
            Data::Utf16(units) => Ok(StringRef::Utf16(units.as_slice())),
            _ => Err(Error::ExpectedString),
        }
    }

    /// Returns cached UTF-16 code units for `value` without mutating `Heap`, if already available.
    pub fn cached_utf16(&self, value: &Value) -> Option<&[u16]> {
        let Value::Object(id) = value else {
            return None;
        };
        let object = self.object(id.id).ok()?;
        match &object.data {
            Data::Utf16(units) => Some(units.as_slice()),
            Data::String(_) if object.ascii_state == AsciiState::NonAscii => {
                self.utf16_cache.get(&id.id.index).map(AsRef::as_ref)
            }
            _ => None,
        }
    }

    /// Returns an O(1)-indexable [`StringUnits`] view of `value`, classifying
    /// ASCII strings in place and lazily populating `utf16_cache` for non-ASCII strings.
    pub fn string_units(&mut self, value: &Value) -> Result<StringUnits<'_>, Error> {
        let id = self.ensure_string_units_pinned(value, None)?;
        self.string_units_by_id(id)
    }

    /// Returns O(1)-indexable [`StringUnits`] views for two strings simultaneously,
    /// pinning the first slot against tight-limit eviction while preparing the second.
    pub fn string_units_pair(
        &mut self,
        first: &Value,
        second: &Value,
    ) -> Result<(StringUnits<'_>, StringUnits<'_>), Error> {
        let id_a = self.ensure_string_units_pinned(first, None)?;
        let id_b = self.ensure_string_units_pinned(second, Some(id_a.index))?;
        Ok((self.string_units_by_id(id_a)?, self.string_units_by_id(id_b)?))
    }

    fn ensure_string_units_pinned(
        &mut self,
        value: &Value,
        pin_slot: Option<usize>,
    ) -> Result<ObjectId, Error> {
        self.admit_ordinary(value)?;
        let Value::Object(token) = value else {
            return Err(Error::ExpectedString);
        };
        let id = token.id;
        let index = id.index;
        let need_encode = {
            let object = self.object_mut(id)?;
            match &object.data {
                Data::Utf16(_) => false,
                Data::String(s) => match object.ascii_state {
                    AsciiState::Ascii => false,
                    AsciiState::Unknown => {
                        if s.is_ascii() {
                            object.ascii_state = AsciiState::Ascii;
                            false
                        } else {
                            object.ascii_state = AsciiState::NonAscii;
                            true
                        }
                    }
                    AsciiState::NonAscii => !self.utf16_cache.contains_key(&index),
                },
                _ => return Err(Error::ExpectedString),
            }
        };
        if need_encode {
            self.populate_utf16_cache(id, pin_slot)?;
        }
        Ok(id)
    }

    #[cold]
    fn populate_utf16_cache(
        &mut self,
        id: ObjectId,
        pin_slot: Option<usize>,
    ) -> Result<(), Error> {
        let index = id.index;
        let units: Box<[u16]> = if let Some(cap) = self.byte_limit {
            let utf16_len = {
                let Data::String(s) = &self.object(id)?.data else {
                    unreachable!("verified Data::String");
                };
                s.encode_utf16().count()
            };
            let entry_bytes = utf16_len.saturating_mul(2);
            if self.live_bytes.saturating_add(entry_bytes) > cap {
                self.byte_limit_exceeded = true;
                return Err(Error::LimitExceeded(LimitKind::HeapMemory));
            }
            if self
                .live_bytes
                .saturating_add(self.utf16_cache_bytes)
                .saturating_add(entry_bytes)
                > cap
            {
                if let Some(pin) = pin_slot {
                    self.utf16_cache.retain(|&k, _| k == pin);
                    self.utf16_cache_bytes = self
                        .utf16_cache
                        .values()
                        .map(|v| v.len().saturating_mul(2))
                        .sum();
                    if self
                        .live_bytes
                        .saturating_add(self.utf16_cache_bytes)
                        .saturating_add(entry_bytes)
                        > cap
                    {
                        self.byte_limit_exceeded = true;
                        return Err(Error::LimitExceeded(LimitKind::HeapMemory));
                    }
                } else {
                    self.utf16_cache.clear();
                    self.utf16_cache_bytes = 0;
                }
            }
            let Data::String(s) = &self.object(id)?.data else {
                unreachable!("verified Data::String");
            };
            let mut buf = Vec::with_capacity(utf16_len);
            buf.extend(s.encode_utf16());
            buf.into_boxed_slice()
        } else {
            let Data::String(s) = &self.object(id)?.data else {
                unreachable!("verified Data::String");
            };
            s.encode_utf16().collect::<Vec<u16>>().into_boxed_slice()
        };
        let entry_bytes = units.len().saturating_mul(2);
        if let Some(old) = self.utf16_cache.insert(index, units) {
            self.utf16_cache_bytes = self
                .utf16_cache_bytes
                .saturating_sub(old.len().saturating_mul(2));
        }
        self.utf16_cache_bytes = self.utf16_cache_bytes.saturating_add(entry_bytes);
        Ok(())
    }

    fn string_units_by_id(&self, id: ObjectId) -> Result<StringUnits<'_>, Error> {
        let object = self.object(id)?;
        match &object.data {
            Data::Utf16(units) => Ok(StringUnits::Utf16(units.as_slice())),
            Data::String(s) => match object.ascii_state {
                AsciiState::Ascii => Ok(StringUnits::Ascii(s.as_bytes())),
                AsciiState::NonAscii => {
                    let cached = self
                        .utf16_cache
                        .get(&id.index)
                        .expect("non-ASCII string cached by ensure_string_units_pinned");
                    Ok(StringUnits::Utf16(cached.as_ref()))
                }
                AsciiState::Unknown => {
                    unreachable!("ascii_state resolved by ensure_string_units_pinned")
                }
            },
            _ => Err(Error::ExpectedString),
        }
    }

    pub fn evict_utf16_cache(&mut self, index: usize) {
        if !self.utf16_cache.is_empty()
            && let Some(removed) = self.utf16_cache.remove(&index)
        {
            self.utf16_cache_bytes = self
                .utf16_cache_bytes
                .saturating_sub(removed.len().saturating_mul(2));
        }
    }

    pub fn enforce_utf16_cache_limit(&mut self) {
        if let Some(cap) = self.byte_limit
            && self.utf16_cache_bytes > 0
            && self.live_bytes.saturating_add(self.utf16_cache_bytes) > cap
        {
            self.utf16_cache.clear();
            self.utf16_cache_bytes = 0;
        }
    }

    /// Returns the UTF-16 code-unit length of `value` without mutating `Heap`.
    pub fn utf16_len_readonly(&self, value: &Value) -> Result<usize, Error> {
        self.admit_ordinary(value)?;
        let Value::Object(id) = value else {
            return Err(Error::ExpectedString);
        };
        let object = self.object(id.id)?;
        match &object.data {
            Data::String(s) => match object.ascii_state {
                AsciiState::Ascii => Ok(s.len()),
                AsciiState::NonAscii => {
                    if let Some(cached) = self.utf16_cache.get(&id.id.index) {
                        Ok(cached.len())
                    } else {
                        Ok(s.encode_utf16().count())
                    }
                }
                AsciiState::Unknown => {
                    if s.is_ascii() {
                        Ok(s.len())
                    } else {
                        Ok(s.encode_utf16().count())
                    }
                }
            },
            Data::Utf16(units) => Ok(units.len()),
            _ => Err(Error::ExpectedString),
        }
    }

    pub fn utf16_units(&self, value: &Value) -> Result<Vec<u16>, Error> {
        self.admit_ordinary(value)?;
        let Value::Object(id) = value else {
            return Err(Error::ExpectedString);
        };
        let object = self.object(id.id)?;
        match &object.data {
            Data::String(s) => {
                if object.ascii_state == AsciiState::NonAscii
                    && let Some(cached) = self.utf16_cache.get(&id.id.index)
                {
                    return Ok(cached.to_vec());
                }
                Ok(s.encode_utf16().collect())
            }
            Data::Utf16(units) => Ok(units.clone()),
            _ => Err(Error::ExpectedString),
        }
    }

    pub fn try_alloc_string(
        &mut self,
        s: String,
        ascii_state: AsciiState,
    ) -> Result<Value, Error> {
        self.try_allocate_with_ascii_state(Data::String(s), ascii_state)
    }

    pub fn try_alloc_utf16_unit(&mut self, unit: u16) -> Result<Value, Error> {
        let (data, state) = utf16_unit_to_data(unit);
        self.try_allocate_with_ascii_state(data, state)
    }

    pub fn try_alloc_utf16_slice(&mut self, units: &[u16]) -> Result<Value, Error> {
        let (data, state) = utf16_slice_to_data(units);
        self.try_allocate_with_ascii_state(data, state)
    }

    pub fn alloc_utf16(&mut self, units: Vec<u16>) -> Value {
        match String::from_utf16(&units) {
            Ok(s) => {
                let state = if s.len() == units.len() {
                    AsciiState::Ascii
                } else {
                    AsciiState::Unknown
                };
                self.allocate_with_ascii_state(Data::String(s), state)
            }
            Err(_) => self.allocate(Data::Utf16(units)),
        }
    }

    pub fn string_lossy(&self, value: &Value) -> Result<String, Error> {
        self.admit_ordinary(value)?;
        let Value::Object(id) = value else {
            return Err(Error::ExpectedString);
        };
        match &self.object(id.id)?.data {
            Data::String(s) => Ok(s.clone()),
            Data::Utf16(units) => Ok(String::from_utf16_lossy(units)),
            _ => Err(Error::ExpectedString),
        }
    }
}
