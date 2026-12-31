use serde::ser::{self, Serialize};

use super::{CodecError, fail};

fn number(mut x: u64, out: &mut Vec<u8>) {
    while x > 0x7f {
        out.push(x.to_le_bytes()[0] | 0x80);
        x >>= 7;
    }
    out.push(x.to_le_bytes()[0]);
}

pub(super) struct Writer<'a> {
    pub(super) out: &'a mut Vec<u8>,
}

impl<'a> Writer<'a> {
    fn count(self, len: Option<usize>) -> Result<Items<'a>, CodecError> {
        let Some(len) = len else {
            return fail("a list of unknown length");
        };
        number(len as u64, self.out);
        Ok(Items { out: self.out })
    }

    /// A record whose set of the fields left out goes to the end of what is
    /// written, always or only `when_needed`, which the byte at a place says.
    fn fields(self, when_needed: Option<usize>) -> Fields<'a> {
        Fields {
            start: self.out.len(),
            out: self.out,
            when_needed,
            next: 0,
            absent: 0,
        }
    }

    fn variant(self, index: u32) -> (usize, Self) {
        let at = self.out.len();
        number(u64::from(index) << 1, self.out);
        (at, self)
    }
}

/// What writes the items of a list, a map or a tuple.
pub(super) struct Items<'a> {
    out: &'a mut Vec<u8>,
}

/// What writes the fields of a record.
pub(super) struct Fields<'a> {
    out: &'a mut Vec<u8>,
    start: usize,
    when_needed: Option<usize>,
    next: u32,
    absent: u64,
}

macro_rules! unsigned {
    ($($name:ident: $ty:ty),*) => {$(
        fn $name(self, x: $ty) -> Result<(), CodecError> {
            number(x.into(), self.out);
            Ok(())
        }
    )*};
}

macro_rules! signed {
    ($($name:ident: $ty:ty),*) => {$(
        fn $name(self, x: $ty) -> Result<(), CodecError> {
            let x = i64::from(x);
            number((x << 1 ^ x >> 63).cast_unsigned(), self.out);
            Ok(())
        }
    )*};
}

impl<'a> ser::Serializer for Writer<'a> {
    type Ok = ();
    type Error = CodecError;
    type SerializeSeq = Items<'a>;
    type SerializeTuple = Items<'a>;
    type SerializeTupleStruct = Items<'a>;
    type SerializeTupleVariant = Items<'a>;
    type SerializeMap = Items<'a>;
    type SerializeStruct = Fields<'a>;
    type SerializeStructVariant = Fields<'a>;

    unsigned!(serialize_u8: u8, serialize_u16: u16, serialize_u32: u32, serialize_u64: u64);
    signed!(serialize_i8: i8, serialize_i16: i16, serialize_i32: i32, serialize_i64: i64);

    fn serialize_bool(self, x: bool) -> Result<(), CodecError> {
        self.serialize_u8(x.into())
    }

    fn serialize_char(self, x: char) -> Result<(), CodecError> {
        self.serialize_u32(x.into())
    }

    fn serialize_f32(self, x: f32) -> Result<(), CodecError> {
        self.serialize_f64(x.into())
    }

    fn serialize_f64(self, x: f64) -> Result<(), CodecError> {
        self.out.extend_from_slice(&x.to_bits().to_le_bytes());
        Ok(())
    }

    fn serialize_str(self, x: &str) -> Result<(), CodecError> {
        self.serialize_bytes(x.as_bytes())
    }

    fn serialize_bytes(self, x: &[u8]) -> Result<(), CodecError> {
        number(x.len() as u64, self.out);
        self.out.extend_from_slice(x);
        Ok(())
    }

    fn serialize_none(self) -> Result<(), CodecError> {
        self.serialize_bool(false)
    }

    fn serialize_some<T: Serialize + ?Sized>(self, x: &T) -> Result<(), CodecError> {
        self.out.push(1);
        x.serialize(self)
    }

    fn serialize_unit(self) -> Result<(), CodecError> {
        Ok(())
    }

    fn serialize_unit_struct(self, _name: &'static str) -> Result<(), CodecError> {
        Ok(())
    }

    fn serialize_newtype_struct<T: Serialize + ?Sized>(
        self,
        _name: &'static str,
        x: &T,
    ) -> Result<(), CodecError> {
        x.serialize(self)
    }

    fn serialize_unit_variant(
        self,
        _name: &'static str,
        index: u32,
        _variant: &'static str,
    ) -> Result<(), CodecError> {
        self.variant(index);
        Ok(())
    }

    fn serialize_newtype_variant<T: Serialize + ?Sized>(
        self,
        _name: &'static str,
        index: u32,
        _variant: &'static str,
        x: &T,
    ) -> Result<(), CodecError> {
        x.serialize(self.variant(index).1)
    }

    fn serialize_seq(self, len: Option<usize>) -> Result<Items<'a>, CodecError> {
        self.count(len)
    }

    fn serialize_map(self, len: Option<usize>) -> Result<Items<'a>, CodecError> {
        self.count(len)
    }

    fn serialize_tuple(self, _len: usize) -> Result<Items<'a>, CodecError> {
        Ok(Items { out: self.out })
    }

    fn serialize_tuple_struct(
        self,
        _name: &'static str,
        _len: usize,
    ) -> Result<Items<'a>, CodecError> {
        Ok(Items { out: self.out })
    }

    fn serialize_tuple_variant(
        self,
        _name: &'static str,
        index: u32,
        _variant: &'static str,
        _len: usize,
    ) -> Result<Items<'a>, CodecError> {
        let (_, this) = self.variant(index);
        Ok(Items { out: this.out })
    }

    fn serialize_struct(self, _name: &'static str, _len: usize) -> Result<Fields<'a>, CodecError> {
        Ok(self.fields(None))
    }

    fn serialize_struct_variant(
        self,
        _name: &'static str,
        index: u32,
        _variant: &'static str,
        _len: usize,
    ) -> Result<Fields<'a>, CodecError> {
        let (at, this) = self.variant(index);
        Ok(this.fields(Some(at)))
    }

    fn is_human_readable(&self) -> bool {
        false
    }
}

macro_rules! items {
    ($($trait:ident::$method:ident)*) => {$(
        impl ser::$trait for Items<'_> {
            type Ok = ();
            type Error = CodecError;

            fn $method<T: Serialize + ?Sized>(&mut self, x: &T) -> Result<(), CodecError> {
                x.serialize(Writer { out: self.out })
            }

            fn end(self) -> Result<(), CodecError> {
                Ok(())
            }
        }
    )*};
}

items!(
    SerializeSeq::serialize_element
    SerializeTuple::serialize_element
    SerializeTupleStruct::serialize_field
    SerializeTupleVariant::serialize_field
);

impl ser::SerializeMap for Items<'_> {
    type Ok = ();
    type Error = CodecError;

    fn serialize_key<T: Serialize + ?Sized>(&mut self, x: &T) -> Result<(), CodecError> {
        x.serialize(Writer { out: self.out })
    }

    fn serialize_value<T: Serialize + ?Sized>(&mut self, x: &T) -> Result<(), CodecError> {
        x.serialize(Writer { out: self.out })
    }

    fn end(self) -> Result<(), CodecError> {
        Ok(())
    }
}

impl Fields<'_> {
    fn finish(self) -> Result<(), CodecError> {
        if self.when_needed.is_some() && self.absent == 0 {
            return Ok(());
        }
        let mut absent = Vec::new();
        number(self.absent, &mut absent);
        self.out.splice(self.start..self.start, absent);
        if let Some(at) = self.when_needed {
            self.out[at] |= 1;
        }
        Ok(())
    }
}

macro_rules! fields {
    ($($trait:ident)*) => {$(
        impl ser::$trait for Fields<'_> {
            type Ok = ();
            type Error = CodecError;

            fn serialize_field<T: Serialize + ?Sized>(
                &mut self,
                _name: &'static str,
                x: &T,
            ) -> Result<(), CodecError> {
                self.next += 1;
                x.serialize(Writer { out: self.out })
            }

            fn skip_field(&mut self, _name: &'static str) -> Result<(), CodecError> {
                let Some(bit) = 1u64.checked_shl(self.next) else {
                    return fail("a record of more than 64 fields leaves one out");
                };
                self.absent |= bit;
                self.next += 1;
                Ok(())
            }

            fn end(self) -> Result<(), CodecError> {
                self.finish()
            }
        }
    )*};
}

fields!(SerializeStruct SerializeStructVariant);
