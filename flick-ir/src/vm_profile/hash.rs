//! Deterministic span-invariant structural SHA-256 hashing for pre-VM-rewrite
//! typed IR items and memory-IR functions.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::{error, fmt};

use serde::{Serialize, Serializer, ser};
use sha2::{Digest, Sha256};

use crate::memory::{self, CodeId, TypedMemoryProgram};
use crate::{Item, ItemKind, Module, Program};

const IR_BODY_DOMAIN: &str = "flick.vm-profile.ir-body.v1";
const MEM_BODY_DOMAIN: &str = "flick.vm-profile.mem-body.v1";

/// Computes a deterministic 64-hex SHA-256 digest of `item`'s typed IR body and
/// signature, ignoring all source [`crate::Span`] offsets so formatting or file
/// relocation preserves identity while any semantic edit invalidates it.
#[must_use]
pub fn compute_ir_body_hash(item: &Item) -> String {
    hash_serde_value(IR_BODY_DOMAIN, item)
}

/// Computes `(module, name) -> body_hash` for all top-level value definitions
/// (and instance methods as `(module, "instance$method")`) in `program`.
#[must_use]
pub fn compute_program_body_hashes(program: &Program) -> BTreeMap<(String, String), String> {
    compute_modules_body_hashes(program.modules.iter())
}

/// Computes `(module, name) -> body_hash` across borrowed [`Module`]s.
#[must_use]
pub fn compute_modules_body_hashes<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
) -> BTreeMap<(String, String), String> {
    let mut out = BTreeMap::new();
    for module in modules {
        for item in &module.items {
            match &item.kind {
                ItemKind::Value { name, .. } => {
                    out.insert(
                        (module.name.clone(), name.clone()),
                        compute_ir_body_hash(item),
                    );
                }
                ItemKind::Instance { info, methods } => {
                    out.insert(
                        (module.name.clone(), info.name.clone()),
                        compute_ir_body_hash(item),
                    );
                    for (method_name, expr) in methods {
                        let key = format!("{}${method_name}", info.name);
                        let digest = hash_serde_value(IR_BODY_DOMAIN, expr);
                        out.insert((module.name.clone(), key), digest);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

/// Computes a deterministic 64-hex SHA-256 digest of one lowered memory-IR
/// function body (`program.functions[code]`), ignoring source spans.
#[must_use]
pub fn compute_memory_body_hash(program: &memory::Program, code: CodeId) -> String {
    match program.functions.get(&code) {
        Some(func) => hash_serde_value(MEM_BODY_DOMAIN, func),
        None => hash_serde_value(MEM_BODY_DOMAIN, &code),
    }
}

/// Computes `(module, name, ordinal) -> body_hash` for a [`TypedMemoryProgram`]
/// using its stable [`memory::CodeIdentity`] table (falling back to global
/// initializers when `code_identities` is absent).
#[must_use]
pub fn compute_typed_memory_hashes(
    typed: &TypedMemoryProgram,
) -> BTreeMap<(String, String, u32), String> {
    let mut out = BTreeMap::new();
    if !typed.code_identities.is_empty() {
        for (&code_id, ident) in &typed.code_identities {
            let hash = compute_memory_body_hash(&typed.program, code_id);
            out.insert(
                (
                    ident.owner.module.clone(),
                    ident.owner.name.clone(),
                    ident.ordinal,
                ),
                hash,
            );
        }
        return out;
    }
    for global in &typed.program.globals {
        let hash = compute_memory_body_hash(&typed.program, global.initializer);
        out.insert(
            (global.name.module.clone(), global.name.name.clone(), 0),
            hash,
        );
    }
    out
}

pub(super) fn hash_serde_value<T: Serialize>(domain: &str, value: &T) -> String {
    let mut hasher = Sha256::new();
    hasher.update(domain.as_bytes());
    hasher.update([0u8]);
    let mut ser = HashSerializer {
        hasher: &mut hasher,
    };
    let _ = value.serialize(&mut ser);
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        let _ = write!(hex, "{b:02x}");
    }
    hex
}

#[derive(Debug)]
struct HashError;

impl fmt::Display for HashError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("hash serializer error")
    }
}

impl error::Error for HashError {}

impl ser::Error for HashError {
    fn custom<T: fmt::Display>(_msg: T) -> Self {
        Self
    }
}

struct HashSerializer<'a> {
    hasher: &'a mut Sha256,
}

impl HashSerializer<'_> {
    fn tag(&mut self, t: u8) {
        self.hasher.update([t]);
    }

    fn write_len(&mut self, len: usize) {
        let n = u64::try_from(len).unwrap_or(u64::MAX);
        self.hasher.update(n.to_le_bytes());
    }

    fn write_str(&mut self, s: &str) {
        self.write_len(s.len());
        self.hasher.update(s.as_bytes());
    }
}

/// Discards all fields of span structs (`Span`, `MemorySpan`) so body hashes
/// stay invariant across source formatting and line-number shifts.
struct SkipSerializer;

impl Serializer for SkipSerializer {
    type Ok = ();
    type Error = HashError;
    type SerializeSeq = Self;
    type SerializeTuple = Self;
    type SerializeTupleStruct = Self;
    type SerializeTupleVariant = Self;
    type SerializeMap = Self;
    type SerializeStruct = Self;
    type SerializeStructVariant = Self;

    fn serialize_bool(self, _: bool) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_i8(self, _: i8) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_i16(self, _: i16) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_i32(self, _: i32) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_i64(self, _: i64) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_u8(self, _: u8) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_u16(self, _: u16) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_u32(self, _: u32) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_u64(self, _: u64) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_f32(self, _: f32) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_f64(self, _: f64) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_char(self, _: char) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_str(self, _: &str) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_bytes(self, _: &[u8]) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_none(self) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_some<T: ?Sized + Serialize>(self, _: &T) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_unit(self) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_unit_struct(self, _: &'static str) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_unit_variant(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
    ) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_newtype_struct<T: ?Sized + Serialize>(
        self,
        _: &'static str,
        _: &T,
    ) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_newtype_variant<T: ?Sized + Serialize>(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        _: &T,
    ) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_seq(self, _: Option<usize>) -> Result<Self, HashError> {
        Ok(Self)
    }
    fn serialize_tuple(self, _: usize) -> Result<Self, HashError> {
        Ok(Self)
    }
    fn serialize_tuple_struct(self, _: &'static str, _: usize) -> Result<Self, HashError> {
        Ok(Self)
    }
    fn serialize_tuple_variant(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        _: usize,
    ) -> Result<Self, HashError> {
        Ok(Self)
    }
    fn serialize_map(self, _: Option<usize>) -> Result<Self, HashError> {
        Ok(Self)
    }
    fn serialize_struct(self, _: &'static str, _: usize) -> Result<Self, HashError> {
        Ok(Self)
    }
    fn serialize_struct_variant(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        _: usize,
    ) -> Result<Self, HashError> {
        Ok(Self)
    }
}

impl ser::SerializeSeq for SkipSerializer {
    type Ok = ();
    type Error = HashError;
    fn serialize_element<T: ?Sized + Serialize>(&mut self, _: &T) -> Result<(), HashError> {
        Ok(())
    }
    fn end(self) -> Result<(), HashError> {
        Ok(())
    }
}

impl ser::SerializeTuple for SkipSerializer {
    type Ok = ();
    type Error = HashError;
    fn serialize_element<T: ?Sized + Serialize>(&mut self, _: &T) -> Result<(), HashError> {
        Ok(())
    }
    fn end(self) -> Result<(), HashError> {
        Ok(())
    }
}

impl ser::SerializeTupleStruct for SkipSerializer {
    type Ok = ();
    type Error = HashError;
    fn serialize_field<T: ?Sized + Serialize>(&mut self, _: &T) -> Result<(), HashError> {
        Ok(())
    }
    fn end(self) -> Result<(), HashError> {
        Ok(())
    }
}

impl ser::SerializeTupleVariant for SkipSerializer {
    type Ok = ();
    type Error = HashError;
    fn serialize_field<T: ?Sized + Serialize>(&mut self, _: &T) -> Result<(), HashError> {
        Ok(())
    }
    fn end(self) -> Result<(), HashError> {
        Ok(())
    }
}

impl ser::SerializeMap for SkipSerializer {
    type Ok = ();
    type Error = HashError;
    fn serialize_key<T: ?Sized + Serialize>(&mut self, _: &T) -> Result<(), HashError> {
        Ok(())
    }
    fn serialize_value<T: ?Sized + Serialize>(&mut self, _: &T) -> Result<(), HashError> {
        Ok(())
    }
    fn end(self) -> Result<(), HashError> {
        Ok(())
    }
}

impl ser::SerializeStruct for SkipSerializer {
    type Ok = ();
    type Error = HashError;
    fn serialize_field<T: ?Sized + Serialize>(
        &mut self,
        _: &'static str,
        _: &T,
    ) -> Result<(), HashError> {
        Ok(())
    }
    fn end(self) -> Result<(), HashError> {
        Ok(())
    }
}

impl ser::SerializeStructVariant for SkipSerializer {
    type Ok = ();
    type Error = HashError;
    fn serialize_field<T: ?Sized + Serialize>(
        &mut self,
        _: &'static str,
        _: &T,
    ) -> Result<(), HashError> {
        Ok(())
    }
    fn end(self) -> Result<(), HashError> {
        Ok(())
    }
}

enum StructHasher<'a, 'b> {
    Active(&'b mut HashSerializer<'a>),
    Skip,
}

impl<'a, 'b> Serializer for &'b mut HashSerializer<'a> {
    type Ok = ();
    type Error = HashError;
    type SerializeSeq = Self;
    type SerializeTuple = Self;
    type SerializeTupleStruct = Self;
    type SerializeTupleVariant = Self;
    type SerializeMap = Self;
    type SerializeStruct = StructHasher<'a, 'b>;
    type SerializeStructVariant = Self;

    fn serialize_bool(self, v: bool) -> Result<(), HashError> {
        self.tag(1);
        self.hasher.update([u8::from(v)]);
        Ok(())
    }
    fn serialize_i8(self, v: i8) -> Result<(), HashError> {
        self.tag(2);
        self.hasher.update(v.to_le_bytes());
        Ok(())
    }
    fn serialize_i16(self, v: i16) -> Result<(), HashError> {
        self.tag(3);
        self.hasher.update(v.to_le_bytes());
        Ok(())
    }
    fn serialize_i32(self, v: i32) -> Result<(), HashError> {
        self.tag(4);
        self.hasher.update(v.to_le_bytes());
        Ok(())
    }
    fn serialize_i64(self, v: i64) -> Result<(), HashError> {
        self.tag(5);
        self.hasher.update(v.to_le_bytes());
        Ok(())
    }
    fn serialize_u8(self, v: u8) -> Result<(), HashError> {
        self.tag(6);
        self.hasher.update([v]);
        Ok(())
    }
    fn serialize_u16(self, v: u16) -> Result<(), HashError> {
        self.tag(7);
        self.hasher.update(v.to_le_bytes());
        Ok(())
    }
    fn serialize_u32(self, v: u32) -> Result<(), HashError> {
        self.tag(8);
        self.hasher.update(v.to_le_bytes());
        Ok(())
    }
    fn serialize_u64(self, v: u64) -> Result<(), HashError> {
        self.tag(9);
        self.hasher.update(v.to_le_bytes());
        Ok(())
    }
    fn serialize_f32(self, v: f32) -> Result<(), HashError> {
        self.tag(10);
        let bits = if v.is_nan() {
            0x7fc0_0000u32
        } else {
            v.to_bits()
        };
        self.hasher.update(bits.to_le_bytes());
        Ok(())
    }
    fn serialize_f64(self, v: f64) -> Result<(), HashError> {
        self.tag(11);
        let bits = if v.is_nan() {
            0x7ff8_0000_0000_0000u64
        } else {
            v.to_bits()
        };
        self.hasher.update(bits.to_le_bytes());
        Ok(())
    }
    fn serialize_char(self, v: char) -> Result<(), HashError> {
        self.tag(12);
        self.hasher.update(u32::from(v).to_le_bytes());
        Ok(())
    }
    fn serialize_str(self, v: &str) -> Result<(), HashError> {
        self.tag(13);
        self.write_str(v);
        Ok(())
    }
    fn serialize_bytes(self, v: &[u8]) -> Result<(), HashError> {
        self.tag(14);
        self.write_len(v.len());
        self.hasher.update(v);
        Ok(())
    }
    fn serialize_none(self) -> Result<(), HashError> {
        self.tag(15);
        Ok(())
    }
    fn serialize_some<T: ?Sized + Serialize>(self, value: &T) -> Result<(), HashError> {
        self.tag(16);
        value.serialize(self)
    }
    fn serialize_unit(self) -> Result<(), HashError> {
        self.tag(17);
        Ok(())
    }
    fn serialize_unit_struct(self, name: &'static str) -> Result<(), HashError> {
        self.tag(18);
        self.write_str(name);
        Ok(())
    }
    fn serialize_unit_variant(
        self,
        name: &'static str,
        _variant_index: u32,
        variant: &'static str,
    ) -> Result<(), HashError> {
        self.tag(19);
        self.write_str(name);
        self.write_str(variant);
        Ok(())
    }
    fn serialize_newtype_struct<T: ?Sized + Serialize>(
        self,
        name: &'static str,
        value: &T,
    ) -> Result<(), HashError> {
        if name == "FileId" {
            return Ok(());
        }
        self.tag(20);
        self.write_str(name);
        value.serialize(self)
    }
    fn serialize_newtype_variant<T: ?Sized + Serialize>(
        self,
        name: &'static str,
        _variant_index: u32,
        variant: &'static str,
        value: &T,
    ) -> Result<(), HashError> {
        self.tag(21);
        self.write_str(name);
        self.write_str(variant);
        value.serialize(self)
    }
    fn serialize_seq(self, _len: Option<usize>) -> Result<Self, HashError> {
        self.tag(22);
        Ok(self)
    }
    fn serialize_tuple(self, len: usize) -> Result<Self, HashError> {
        self.tag(23);
        self.write_len(len);
        Ok(self)
    }
    fn serialize_tuple_struct(self, name: &'static str, len: usize) -> Result<Self, HashError> {
        self.tag(24);
        self.write_str(name);
        self.write_len(len);
        Ok(self)
    }
    fn serialize_tuple_variant(
        self,
        name: &'static str,
        _variant_index: u32,
        variant: &'static str,
        len: usize,
    ) -> Result<Self, HashError> {
        self.tag(25);
        self.write_str(name);
        self.write_str(variant);
        self.write_len(len);
        Ok(self)
    }
    fn serialize_map(self, _len: Option<usize>) -> Result<Self, HashError> {
        self.tag(26);
        Ok(self)
    }
    fn serialize_struct(
        self,
        name: &'static str,
        _len: usize,
    ) -> Result<StructHasher<'a, 'b>, HashError> {
        if name == "Span" || name == "MemorySpan" {
            return Ok(StructHasher::Skip);
        }
        self.tag(27);
        self.write_str(name);
        Ok(StructHasher::Active(self))
    }
    fn serialize_struct_variant(
        self,
        name: &'static str,
        _variant_index: u32,
        variant: &'static str,
        _len: usize,
    ) -> Result<Self, HashError> {
        self.tag(28);
        self.write_str(name);
        self.write_str(variant);
        Ok(self)
    }
}

impl ser::SerializeSeq for &mut HashSerializer<'_> {
    type Ok = ();
    type Error = HashError;
    fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), HashError> {
        self.tag(0x80);
        value.serialize(&mut **self)
    }
    fn end(self) -> Result<(), HashError> {
        self.tag(0x81);
        Ok(())
    }
}

impl ser::SerializeTuple for &mut HashSerializer<'_> {
    type Ok = ();
    type Error = HashError;
    fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), HashError> {
        value.serialize(&mut **self)
    }
    fn end(self) -> Result<(), HashError> {
        self.tag(0x82);
        Ok(())
    }
}

impl ser::SerializeTupleStruct for &mut HashSerializer<'_> {
    type Ok = ();
    type Error = HashError;
    fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), HashError> {
        value.serialize(&mut **self)
    }
    fn end(self) -> Result<(), HashError> {
        self.tag(0x83);
        Ok(())
    }
}

impl ser::SerializeTupleVariant for &mut HashSerializer<'_> {
    type Ok = ();
    type Error = HashError;
    fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), HashError> {
        value.serialize(&mut **self)
    }
    fn end(self) -> Result<(), HashError> {
        self.tag(0x84);
        Ok(())
    }
}

impl ser::SerializeMap for &mut HashSerializer<'_> {
    type Ok = ();
    type Error = HashError;
    fn serialize_key<T: ?Sized + Serialize>(&mut self, key: &T) -> Result<(), HashError> {
        self.tag(0x85);
        key.serialize(&mut **self)
    }
    fn serialize_value<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), HashError> {
        self.tag(0x86);
        value.serialize(&mut **self)
    }
    fn end(self) -> Result<(), HashError> {
        self.tag(0x87);
        Ok(())
    }
}

impl ser::SerializeStruct for StructHasher<'_, '_> {
    type Ok = ();
    type Error = HashError;
    fn serialize_field<T: ?Sized + Serialize>(
        &mut self,
        key: &'static str,
        value: &T,
    ) -> Result<(), HashError> {
        match self {
            Self::Skip => Ok(()),
            Self::Active(ser) => {
                if key == "span" {
                    let _ = value.serialize(SkipSerializer);
                    return Ok(());
                }
                ser.tag(0x88);
                ser.write_str(key);
                value.serialize(&mut **ser)
            }
        }
    }
    fn end(self) -> Result<(), HashError> {
        if let Self::Active(ser) = self {
            ser.tag(0x89);
        }
        Ok(())
    }
}

impl ser::SerializeStructVariant for &mut HashSerializer<'_> {
    type Ok = ();
    type Error = HashError;
    fn serialize_field<T: ?Sized + Serialize>(
        &mut self,
        key: &'static str,
        value: &T,
    ) -> Result<(), HashError> {
        if key == "span" {
            let _ = value.serialize(SkipSerializer);
            return Ok(());
        }
        self.tag(0x8a);
        self.write_str(key);
        value.serialize(&mut **self)
    }
    fn end(self) -> Result<(), HashError> {
        self.tag(0x8b);
        Ok(())
    }
}
