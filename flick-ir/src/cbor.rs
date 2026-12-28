//! Reads the CBOR that `ciborium` writes for this project, from memory.
//!
//! `ciborium` reads any CBOR from any stream, and serde compiles that reading into
//! each type. Browser modules pay for all of it, so this reader keeps the generic
//! methods small: shared functions read the headers, and a name is only ever text.

use std::borrow::Cow;
use std::error;
use std::fmt::{self, Display};
use std::str;

use serde::de::{self, DeserializeOwned, DeserializeSeed, Visitor};

/// How deep values may nest, which bounds the stack: the limit of `ciborium`.
const DEPTH: usize = 256;

const TAG_BIG: u64 = 2;
const TAG_BIG_NEGATIVE: u64 = 3;

/// Why the bytes are not the value that was asked for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error(Box<str>);

impl Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl error::Error for Error {}

impl de::Error for Error {
    #[cold]
    fn custom<T: Display>(message: T) -> Self {
        Self(message.to_string().into())
    }
}

/// Reads one value from the start of `bytes`, which then starts after it.
pub fn read<T: DeserializeOwned>(bytes: &mut &[u8]) -> Result<T, Error> {
    let mut reader = Reader {
        rest: bytes,
        depth: DEPTH,
    };
    let value = T::deserialize(&mut reader)?;
    *bytes = reader.rest;
    Ok(value)
}

/// The start of a value. A length that is absent ends with a [`Header::Break`].
#[derive(Debug, Clone, Copy)]
enum Header {
    Unsigned(u64),
    /// Stands for `-1 - x`.
    Negative(u64),
    Bytes(Option<usize>),
    Text(Option<usize>),
    Array(Option<usize>),
    Map(Option<usize>),
    /// The bytes of a magnitude follow.
    Big {
        is_negative: bool,
    },
    Bool(bool),
    Null,
    Float(f64),
    Break,
}

struct Reader<'de> {
    rest: &'de [u8],
    depth: usize,
}

impl<'de> Reader<'de> {
    fn take(&mut self, len: usize) -> Result<&'de [u8], Error> {
        let (taken, rest) = self
            .rest
            .split_at_checked(len)
            .ok_or_else(|| self.fail("more bytes"))?;
        self.rest = rest;
        Ok(taken)
    }

    #[cold]
    fn fail(&self, expected: &str) -> Error {
        Error(
            format!(
                "expected {expected}, {} bytes before the end",
                self.rest.len()
            )
            .into(),
        )
    }

    /// Reads a header, without the tags before it, which nothing here needs.
    fn header(&mut self) -> Result<Header, Error> {
        loop {
            let first = self.take(1)?[0];
            let info = first & 31;
            let argument = match info {
                0..=23 => Some(u64::from(info)),
                24..=27 => {
                    let bytes = self.take(1 << (info - 24))?;
                    Some(bytes.iter().fold(0, |x, &b| x << 8 | u64::from(b)))
                }
                31 => None,
                _ => return Err(self.fail("a header")),
            };
            let len = argument
                .map(usize::try_from)
                .transpose()
                .map_err(|_| self.fail("a length that fits in memory"));
            return Ok(match (first >> 5, argument) {
                (0, Some(x)) => Header::Unsigned(x),
                (1, Some(x)) => Header::Negative(x),
                (2, _) => Header::Bytes(len?),
                (3, _) => Header::Text(len?),
                (4, _) => Header::Array(len?),
                (5, _) => Header::Map(len?),
                (6, Some(tag @ (TAG_BIG | TAG_BIG_NEGATIVE))) => Header::Big {
                    is_negative: tag == TAG_BIG_NEGATIVE,
                },
                (6, Some(_)) => continue,
                (7, None) => Header::Break,
                (7, Some(bits)) => match info {
                    20 => Header::Bool(false),
                    21 => Header::Bool(true),
                    22 | 23 => Header::Null,
                    25 => Header::Float(half(bits)),
                    26 => Header::Float(single(bits)),
                    27 => Header::Float(f64::from_bits(bits)),
                    _ => return Err(self.fail("a known simple value")),
                },
                _ => return Err(self.fail("a header")),
            });
        }
    }

    /// The `len` bytes of a string, or its parts up to the break.
    fn string(&mut self, len: Option<usize>) -> Result<Cow<'de, [u8]>, Error> {
        if let Some(len) = len {
            return self.take(len).map(Cow::Borrowed);
        }
        let mut whole = Vec::new();
        loop {
            match self.header()? {
                Header::Bytes(Some(len)) | Header::Text(Some(len)) => {
                    whole.extend_from_slice(self.take(len)?);
                }
                Header::Break => return Ok(Cow::Owned(whole)),
                _ => return Err(self.fail("a part of a string")),
            }
        }
    }

    fn text_of(&mut self, len: Option<usize>) -> Result<Cow<'de, str>, Error> {
        match self.string(len)? {
            Cow::Borrowed(bytes) => str::from_utf8(bytes).ok().map(Cow::Borrowed),
            Cow::Owned(bytes) => String::from_utf8(bytes).ok().map(Cow::Owned),
        }
        .ok_or_else(|| self.fail("text in UTF-8"))
    }

    fn text(&mut self) -> Result<Cow<'de, str>, Error> {
        match self.header()? {
            Header::Text(len) => self.text_of(len),
            _ => Err(self.fail("text")),
        }
    }

    fn enter(&mut self) -> Result<(), Error> {
        self.depth = self
            .depth
            .checked_sub(1)
            .ok_or_else(|| Error("the values nest too deep".into()))?;
        Ok(())
    }

    /// Enters an array for its length.
    fn array(&mut self) -> Result<Option<usize>, Error> {
        match self.header()? {
            Header::Array(len) => self.enter().map(|()| len),
            _ => Err(self.fail("an array")),
        }
    }

    /// Enters a map for its length.
    fn map(&mut self) -> Result<Option<usize>, Error> {
        match self.header()? {
            Header::Map(len) => self.enter().map(|()| len),
            _ => Err(self.fail("a map")),
        }
    }

    /// Enters a variant: its name alone, or a map from the name to what it has.
    fn variant(&mut self) -> Result<(), Error> {
        let start = self.rest;
        match self.header()? {
            Header::Map(Some(1)) => {}
            Header::Text(_) => self.rest = start,
            _ => return Err(self.fail("a variant")),
        }
        self.enter()
    }

    /// Reads an integer of up to 128 bits.
    fn wide(&mut self, header: Header) -> Result<i128, Error> {
        let too_large = |_| Error("the integer is too large".into());
        match header {
            Header::Unsigned(x) => Ok(x.into()),
            Header::Negative(x) => Ok(!i128::from(x)),
            Header::Big { is_negative } => {
                let Header::Bytes(len) = self.header()? else {
                    return Err(self.fail("the bytes of an integer"));
                };
                let bytes = self.string(len)?;
                let zeros = bytes.iter().take_while(|&&b| b == 0).count();
                let digits = &bytes[zeros..];
                if digits.len() > 16 {
                    return Err(Error("the integer is too large".into()));
                }
                let size = digits.iter().fold(0, |x, &b| x << 8 | u128::from(b));
                let size = i128::try_from(size).map_err(too_large)?;
                Ok(if is_negative { !size } else { size })
            }
            _ => Err(self.fail("an integer")),
        }
    }

    /// Whether a value of `left` more ones follows, which the caller then reads.
    fn has_more(&mut self, left: &mut Option<usize>) -> Result<bool, Error> {
        if let Some(count) = left {
            let has_more = *count > 0;
            *count = count.saturating_sub(1);
            return Ok(has_more);
        }
        let is_end = self.rest.first() == Some(&0xff);
        if is_end {
            self.take(1)?;
            *left = Some(0);
        }
        Ok(!is_end)
    }

    /// Whether the value is there; `null` stands for one that is not.
    fn is_some(&mut self) -> Result<bool, Error> {
        let start = self.rest;
        let is_some = !matches!(self.header()?, Header::Null);
        if is_some {
            self.rest = start;
        }
        Ok(is_some)
    }

    fn skip(&mut self) -> Result<(), Error> {
        let (mut left, values) = match self.header()? {
            Header::Bytes(len) | Header::Text(len) => return self.string(len).map(|_| ()),
            Header::Array(len) => (len, 1),
            Header::Map(len) => (len, 2),
            Header::Big { .. } => return self.skip(),
            Header::Break => return Err(self.fail("a value")),
            _ => return Ok(()),
        };
        self.enter()?;
        while self.has_more(&mut left)? {
            for _ in 0..values {
                self.skip()?;
            }
        }
        self.depth += 1;
        Ok(())
    }
}

/// The binary32 number with these bits, which are 32.
#[allow(clippy::cast_possible_truncation)]
fn single(bits: u64) -> f64 {
    f64::from(f32::from_bits(bits as u32))
}

/// The binary16 number with these bits.
#[allow(clippy::cast_precision_loss)] // of a fraction of 10 bits
fn half(bits: u64) -> f64 {
    let sign = (bits >> 15) << 63;
    let exponent = bits >> 10 & 31;
    let fraction = bits & 1023;
    let size = match exponent {
        // too small for a leading one: a count of the smallest steps
        0 => (fraction as f64 * f64::from_bits((1023 - 24) << 52)).to_bits(),
        31 => 0x7ff << 52 | fraction << 42,
        _ => (exponent + 1023 - 15) << 52 | fraction << 42,
    };
    f64::from_bits(sign | size)
}

macro_rules! forward {
    ($to:ident: $($from:ident($($unused:ident: $ty:ty),*))*) => {$(
        fn $from<V: Visitor<'de>>(self, $($unused: $ty,)* visitor: V) -> Result<V::Value, Error> {
            $(let _ = $unused;)*
            self.$to(visitor)
        }
    )*};
}

impl<'de> de::Deserializer<'de> for &mut Reader<'de> {
    type Error = Error;

    fn deserialize_any<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        match self.header()? {
            Header::Unsigned(x) => visitor.visit_u64(x),
            header @ (Header::Negative(_) | Header::Big { .. }) => {
                let x = self.wide(header)?;
                match i64::try_from(x) {
                    Ok(x) => visitor.visit_i64(x),
                    Err(_) => visitor.visit_i128(x),
                }
            }
            Header::Bytes(len) => visitor.visit_bytes(&self.string(len)?),
            Header::Text(len) => visitor.visit_str(&self.text_of(len)?),
            Header::Array(len) => {
                self.enter()?;
                self.leave(|items| visitor.visit_seq(items), len)
            }
            Header::Map(len) => {
                self.enter()?;
                self.leave(|items| visitor.visit_map(items), len)
            }
            Header::Bool(x) => visitor.visit_bool(x),
            Header::Null => visitor.visit_none(),
            Header::Float(x) => visitor.visit_f64(x),
            Header::Break => Err(self.fail("a value")),
        }
    }

    fn deserialize_u64<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        match self.header()? {
            Header::Unsigned(x) => visitor.visit_u64(x),
            _ => Err(self.fail("a natural number")),
        }
    }

    fn deserialize_i64<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        let header = self.header()?;
        let x = self.wide(header)?;
        match i64::try_from(x) {
            Ok(x) => visitor.visit_i64(x),
            Err(_) => Err(self.fail("an integer of 64 bits")),
        }
    }

    fn deserialize_i128<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        let header = self.header()?;
        visitor.visit_i128(self.wide(header)?)
    }

    fn deserialize_f64<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        match self.header()? {
            Header::Float(x) => visitor.visit_f64(x),
            _ => Err(self.fail("a number")),
        }
    }

    fn deserialize_bool<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        match self.header()? {
            Header::Bool(x) => visitor.visit_bool(x),
            _ => Err(self.fail("a boolean")),
        }
    }

    fn deserialize_str<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        visitor.visit_str(&self.text()?)
    }

    fn deserialize_bytes<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        match self.header()? {
            Header::Bytes(len) => visitor.visit_bytes(&self.string(len)?),
            _ => Err(self.fail("bytes")),
        }
    }

    fn deserialize_option<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        if self.is_some()? {
            visitor.visit_some(self)
        } else {
            visitor.visit_none()
        }
    }

    fn deserialize_unit<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        if self.is_some()? {
            return Err(self.fail("a unit"));
        }
        visitor.visit_unit()
    }

    fn deserialize_seq<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        let len = self.array()?;
        self.leave(|items| visitor.visit_seq(items), len)
    }

    fn deserialize_map<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        let len = self.map()?;
        self.leave(|items| visitor.visit_map(items), len)
    }

    fn deserialize_enum<V: Visitor<'de>>(
        self,
        _name: &'static str,
        _variants: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Error> {
        self.variant()?;
        self.leave(|items| visitor.visit_enum(items), Some(0))
    }

    fn deserialize_newtype_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        visitor: V,
    ) -> Result<V::Value, Error> {
        visitor.visit_newtype_struct(self)
    }

    fn deserialize_ignored_any<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        self.skip()?;
        visitor.visit_unit()
    }

    fn is_human_readable(&self) -> bool {
        false
    }

    forward!(deserialize_u64: deserialize_u8() deserialize_u16() deserialize_u32());
    forward!(deserialize_i64: deserialize_i8() deserialize_i16() deserialize_i32());
    forward!(deserialize_i128: deserialize_u128());
    forward!(deserialize_f64: deserialize_f32());
    forward!(deserialize_str: deserialize_string() deserialize_char() deserialize_identifier());
    forward!(deserialize_bytes: deserialize_byte_buf());
    forward!(deserialize_unit: deserialize_unit_struct(name: &'static str));
    forward!(deserialize_seq:
        deserialize_tuple(len: usize)
        deserialize_tuple_struct(name: &'static str, len: usize)
    );
    forward!(deserialize_map:
        deserialize_struct(name: &'static str, fields: &'static [&'static str])
    );
}

impl<'de> Reader<'de> {
    /// Gives `read` the `len` items of what was entered, and leaves it.
    fn leave<T>(
        &mut self,
        read: impl FnOnce(Items<'_, 'de>) -> Result<T, Error>,
        left: Option<usize>,
    ) -> Result<T, Error> {
        let depth = self.depth;
        let value = read(Items { reader: self, left });
        self.depth = depth + 1;
        value
    }
}

/// The items of an array or a map that are left, or what a variant has.
struct Items<'a, 'de> {
    reader: &'a mut Reader<'de>,
    left: Option<usize>,
}

impl<'de> de::SeqAccess<'de> for Items<'_, 'de> {
    type Error = Error;

    fn next_element_seed<S: DeserializeSeed<'de>>(
        &mut self,
        seed: S,
    ) -> Result<Option<S::Value>, Error> {
        if self.reader.has_more(&mut self.left)? {
            seed.deserialize(&mut *self.reader).map(Some)
        } else {
            Ok(None)
        }
    }

    fn size_hint(&self) -> Option<usize> {
        self.left
    }
}

impl<'de> de::MapAccess<'de> for Items<'_, 'de> {
    type Error = Error;

    fn next_key_seed<S: DeserializeSeed<'de>>(
        &mut self,
        seed: S,
    ) -> Result<Option<S::Value>, Error> {
        de::SeqAccess::next_element_seed(self, seed)
    }

    fn next_value_seed<S: DeserializeSeed<'de>>(&mut self, seed: S) -> Result<S::Value, Error> {
        seed.deserialize(&mut *self.reader)
    }

    fn size_hint(&self) -> Option<usize> {
        self.left
    }
}

impl<'de> de::EnumAccess<'de> for Items<'_, 'de> {
    type Error = Error;
    type Variant = Self;

    fn variant_seed<S: DeserializeSeed<'de>>(self, seed: S) -> Result<(S::Value, Self), Error> {
        let name = seed.deserialize(&mut *self.reader)?;
        Ok((name, self))
    }
}

impl<'de> de::VariantAccess<'de> for Items<'_, 'de> {
    type Error = Error;

    fn unit_variant(self) -> Result<(), Error> {
        Ok(())
    }

    fn newtype_variant_seed<S: DeserializeSeed<'de>>(self, seed: S) -> Result<S::Value, Error> {
        seed.deserialize(self.reader)
    }

    fn tuple_variant<V: Visitor<'de>>(self, _len: usize, visitor: V) -> Result<V::Value, Error> {
        de::Deserializer::deserialize_seq(self.reader, visitor)
    }

    fn struct_variant<V: Visitor<'de>>(
        self,
        _fields: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Error> {
        de::Deserializer::deserialize_map(self.reader, visitor)
    }
}

#[cfg(all(test, feature = "cbor"))]
mod tests;
