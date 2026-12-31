use std::str;

use serde::de::{self, DeserializeSeed, IntoDeserializer as _, Visitor};

use super::{CodecError, fail};

/// How deep values may nest, which bounds the stack.
const DEPTH: usize = 256;

pub(super) struct Reader<'de> {
    rest: &'de [u8],
    depth: usize,
    /// How many more values it reads.
    pub(super) budget: usize,
}

/// Tells the test that pins the format which names the numbers in it stand for.
#[cfg(test)]
use super::super::tests::note_names;
#[cfg(not(test))]
const fn note_names(_of: &'static str, _names: &'static [&'static str]) {}

impl<'de> Reader<'de> {
    pub(super) const fn new(bytes: &'de [u8], budget: usize) -> Self {
        Self {
            rest: bytes,
            depth: DEPTH,
            budget,
        }
    }

    /// How many bytes nothing has read.
    pub(super) const fn left(&self) -> usize {
        self.rest.len()
    }

    fn take(&mut self, len: usize) -> Result<&'de [u8], CodecError> {
        let Some((taken, rest)) = self.rest.split_at_checked(len) else {
            return fail("the bytes end inside a value");
        };
        self.rest = rest;
        Ok(taken)
    }

    /// The integer that starts each value but a boolean and a float.
    fn number(&mut self) -> Result<u64, CodecError> {
        self.budget = match self.budget.checked_sub(1) {
            Some(left) => left,
            None => return fail("more values than an image may have"),
        };
        let mut x = 0;
        for shift in (0..64).step_by(7) {
            let byte = self.take(1)?[0];
            let bits = u64::from(byte & 0x7f);
            // one form for each number: no bits past the 64th, no zeros on top
            if bits << shift >> shift != bits || (byte == 0 && shift > 0) {
                return fail("an integer in no known form");
            }
            x |= bits << shift;
            if byte < 0x80 {
                return Ok(x);
            }
        }
        fail("an integer in no known form")
    }

    fn len(&mut self) -> Result<usize, CodecError> {
        usize::try_from(self.number()?)
            .map_err(|_| CodecError("a length that does not fit in memory".into()))
    }

    fn flag(&mut self) -> Result<bool, CodecError> {
        match self.take(1)?[0] {
            0 => Ok(false),
            1 => Ok(true),
            _ => fail("a byte that is neither yes nor no"),
        }
    }

    /// Gives `read` the reader one level deeper.
    fn nested<T>(
        &mut self,
        read: impl FnOnce(&mut Self) -> Result<T, CodecError>,
    ) -> Result<T, CodecError> {
        let depth = self.depth;
        let Some(inner) = depth.checked_sub(1) else {
            return fail("the values nest too deep");
        };
        self.depth = inner;
        let value = read(self);
        self.depth = depth;
        value
    }

    fn items<V: Visitor<'de>>(&mut self, left: usize, visitor: V) -> Result<V::Value, CodecError> {
        self.nested(|reader| visitor.visit_seq(Left { reader, left }))
    }

    fn fields<V: Visitor<'de>>(
        &mut self,
        absent: u64,
        count: usize,
        visitor: V,
    ) -> Result<V::Value, CodecError> {
        if count < 64 && absent >> count != 0 {
            return fail("a record without a field that it does not have");
        }
        self.nested(|reader| {
            visitor.visit_map(Present {
                reader,
                next: 0,
                count,
                absent,
            })
        })
    }
}

macro_rules! numbers {
    ($($name:ident)*) => {$(
        fn $name<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
            visitor.visit_u64(self.number()?)
        }
    )*};
}

macro_rules! signed_numbers {
    ($($name:ident)*) => {$(
        fn $name<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
            let x = self.number()?;
            visitor.visit_i64((x >> 1).cast_signed() ^ -(x & 1).cast_signed())
        }
    )*};
}

impl<'de> de::Deserializer<'de> for &mut Reader<'de> {
    type Error = CodecError;

    numbers!(deserialize_u8 deserialize_u16 deserialize_u32 deserialize_u64);
    signed_numbers!(deserialize_i8 deserialize_i16 deserialize_i32 deserialize_i64);

    /// The bytes do not say what they are. Of the types in an image only a
    /// float asks, since a format of text has no number for some.
    fn deserialize_any<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
        self.deserialize_f64(visitor)
    }

    fn deserialize_bool<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
        visitor.visit_bool(self.flag()?)
    }

    fn deserialize_char<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
        let x = u32::try_from(self.number()?).ok().and_then(char::from_u32);
        visitor.visit_char(x.ok_or_else(|| CodecError("no such character".into()))?)
    }

    fn deserialize_f32<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
        self.deserialize_f64(visitor)
    }

    fn deserialize_f64<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
        let mut bits = [0; 8];
        bits.copy_from_slice(self.take(8)?);
        visitor.visit_f64(f64::from_bits(u64::from_le_bytes(bits)))
    }

    fn deserialize_str<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
        let len = self.len()?;
        match str::from_utf8(self.take(len)?) {
            Ok(text) => visitor.visit_borrowed_str(text),
            Err(_) => fail("text that is not UTF-8"),
        }
    }

    fn deserialize_string<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
        self.deserialize_str(visitor)
    }

    fn deserialize_bytes<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
        let len = self.len()?;
        visitor.visit_borrowed_bytes(self.take(len)?)
    }

    fn deserialize_byte_buf<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
        self.deserialize_bytes(visitor)
    }

    fn deserialize_option<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
        if self.flag()? {
            visitor.visit_some(self)
        } else {
            visitor.visit_none()
        }
    }

    fn deserialize_unit<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
        visitor.visit_unit()
    }

    fn deserialize_unit_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        visitor: V,
    ) -> Result<V::Value, CodecError> {
        visitor.visit_unit()
    }

    fn deserialize_newtype_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        visitor: V,
    ) -> Result<V::Value, CodecError> {
        self.nested(|reader| visitor.visit_newtype_struct(reader))
    }

    fn deserialize_seq<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
        let len = self.len()?;
        self.items(len, visitor)
    }

    fn deserialize_tuple<V: Visitor<'de>>(
        self,
        len: usize,
        visitor: V,
    ) -> Result<V::Value, CodecError> {
        self.items(len, visitor)
    }

    fn deserialize_tuple_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        len: usize,
        visitor: V,
    ) -> Result<V::Value, CodecError> {
        self.items(len, visitor)
    }

    fn deserialize_map<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, CodecError> {
        let left = self.len()?;
        self.nested(|reader| visitor.visit_map(Left { reader, left }))
    }

    fn deserialize_struct<V: Visitor<'de>>(
        self,
        name: &'static str,
        fields: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, CodecError> {
        note_names(name, fields);
        let absent = self.number()?;
        self.fields(absent, fields.len(), visitor)
    }

    fn deserialize_enum<V: Visitor<'de>>(
        self,
        name: &'static str,
        variants: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, CodecError> {
        note_names(name, variants);
        self.nested(|reader| {
            visitor.visit_enum(Variant {
                reader,
                left_out: 0,
            })
        })
    }

    fn deserialize_identifier<V: Visitor<'de>>(self, _visitor: V) -> Result<V::Value, CodecError> {
        fail("a name, which the bytes do not have")
    }

    fn deserialize_ignored_any<V: Visitor<'de>>(self, _visitor: V) -> Result<V::Value, CodecError> {
        fail("a value of an unknown type")
    }

    fn is_human_readable(&self) -> bool {
        false
    }
}

/// The items of a list or a map that are left.
struct Left<'a, 'de> {
    reader: &'a mut Reader<'de>,
    left: usize,
}

impl<'de> de::SeqAccess<'de> for Left<'_, 'de> {
    type Error = CodecError;

    fn next_element_seed<S: DeserializeSeed<'de>>(
        &mut self,
        seed: S,
    ) -> Result<Option<S::Value>, CodecError> {
        let Some(left) = self.left.checked_sub(1) else {
            return Ok(None);
        };
        self.left = left;
        seed.deserialize(&mut *self.reader).map(Some)
    }

    fn size_hint(&self) -> Option<usize> {
        // an item takes a byte at least, so a false count reserves little
        Some(self.left.min(self.reader.rest.len()))
    }
}

impl<'de> de::MapAccess<'de> for Left<'_, 'de> {
    type Error = CodecError;

    fn next_key_seed<S: DeserializeSeed<'de>>(
        &mut self,
        seed: S,
    ) -> Result<Option<S::Value>, CodecError> {
        de::SeqAccess::next_element_seed(self, seed)
    }

    fn next_value_seed<S: DeserializeSeed<'de>>(
        &mut self,
        seed: S,
    ) -> Result<S::Value, CodecError> {
        seed.deserialize(&mut *self.reader)
    }
}

/// The fields of a record that are there, by their numbers.
struct Present<'a, 'de> {
    reader: &'a mut Reader<'de>,
    next: usize,
    count: usize,
    absent: u64,
}

impl<'de> de::MapAccess<'de> for Present<'_, 'de> {
    type Error = CodecError;

    fn next_key_seed<S: DeserializeSeed<'de>>(
        &mut self,
        seed: S,
    ) -> Result<Option<S::Value>, CodecError> {
        while self.next < 64 && self.absent >> self.next & 1 == 1 {
            self.next += 1;
        }
        if self.next >= self.count {
            return Ok(None);
        }
        let field = self.next as u64;
        self.next += 1;
        seed.deserialize(field.into_deserializer()).map(Some)
    }

    fn next_value_seed<S: DeserializeSeed<'de>>(
        &mut self,
        seed: S,
    ) -> Result<S::Value, CodecError> {
        seed.deserialize(&mut *self.reader)
    }
}

/// What a variant has, after its number.
struct Variant<'a, 'de> {
    reader: &'a mut Reader<'de>,
    left_out: u64,
}

impl<'de> de::EnumAccess<'de> for Variant<'_, 'de> {
    type Error = CodecError;
    type Variant = Self;

    fn variant_seed<S: DeserializeSeed<'de>>(
        mut self,
        seed: S,
    ) -> Result<(S::Value, Self), CodecError> {
        let tag = self.reader.number()?;
        let variant = seed.deserialize((tag >> 1).into_deserializer())?;
        if tag & 1 == 1 {
            self.left_out = self.reader.number()?;
            if self.left_out == 0 {
                return fail("a variant without a field that it has");
            }
        }
        Ok((variant, self))
    }
}

impl Variant<'_, '_> {
    fn whole(&self) -> Result<(), CodecError> {
        if self.left_out == 0 {
            Ok(())
        } else {
            fail("a variant without a field that it does not have")
        }
    }
}

impl<'de> de::VariantAccess<'de> for Variant<'_, 'de> {
    type Error = CodecError;

    fn unit_variant(self) -> Result<(), CodecError> {
        self.whole()
    }

    fn newtype_variant_seed<S: DeserializeSeed<'de>>(
        self,
        seed: S,
    ) -> Result<S::Value, CodecError> {
        self.whole()?;
        seed.deserialize(self.reader)
    }

    fn tuple_variant<V: Visitor<'de>>(
        self,
        len: usize,
        visitor: V,
    ) -> Result<V::Value, CodecError> {
        self.whole()?;
        self.reader.items(len, visitor)
    }

    fn struct_variant<V: Visitor<'de>>(
        self,
        fields: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, CodecError> {
        note_names("a variant", fields);
        self.reader.fields(self.left_out, fields.len(), visitor)
    }
}
