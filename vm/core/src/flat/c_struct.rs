//! Plain-data `@c "struct"` objects: a tagged object or record whose fields
//! are the struct's C bytes, laid out by the program's C layout table
//! (`Program::c_structs`). The bytes live in a cold payload, whose address
//! stays put when the heap grows, so the C FFI can pass it to C.
//!
//! Fields a register cannot hold without a heap object (`Int64`, `UInt64`, a
//! `Float` whose NaN bits collide with the value tags, a nested struct) also
//! keep that object, owned by the struct, so every field read stays borrowed
//! and allocation-free like a read of an ordinary object. Bytes are little
//! endian, which is the memory order on every supported host.

use std::sync::Arc;

use flick_core::ir::memory::{CField, CStructForm, CStructLayout};

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::interners::{
    FieldId, ShapeId, TagId, intern_field, intern_shape, intern_tag, shape_fields,
};
use super::layout::{
    HEADER_WORDS, OBJ_FLAG_COLD_PAYLOAD, OBJ_RECORD, OBJ_TAGGED, word0_flags, word0_kind,
    word0_slot_count, word1_aux_id,
};
use super::val::FlatVal;
use crate::heap::Error;

/// How a C struct appears as a Flick value, with its tag and labels interned.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CKind {
    /// A positional constructor: the object is tagged.
    Tagged(TagId),
    /// The record inside a tagged record: the object is that record, and a
    /// field of this type holds the tagged wrapper.
    TaggedRecord(ShapeId),
    /// An unboxed record struct: the object is the record.
    Record(ShapeId),
}

/// One field of a [`CLayout`]: its byte offset and C type.
#[derive(Debug)]
pub struct CSlot {
    pub offset: usize,
    pub ty: CField,
    /// The layout of a [`CField::Struct`] field.
    pub nested: Option<Arc<CLayout>>,
}

/// A [`CStructLayout`] resolved for the Engine heap.
#[derive(Debug)]
pub struct CLayout {
    pub kind: CKind,
    pub size: usize,
    /// Fields in value order: positional, or canonical label order.
    pub fields: Box<[CSlot]>,
}

/// Resolves a validated layout table; a nested layout comes before its users.
#[must_use]
pub fn resolve(layouts: &[CStructLayout]) -> Vec<Arc<CLayout>> {
    let mut out: Vec<Arc<CLayout>> = Vec::with_capacity(layouts.len());
    for layout in layouts {
        let shape = |labels: &[String]| {
            intern_shape(
                &labels
                    .iter()
                    .map(|l| intern_field(l))
                    .collect::<Vec<FieldId>>(),
            )
        };
        let kind = match &layout.form {
            CStructForm::Tagged { tag } => CKind::Tagged(intern_tag(tag)),
            CStructForm::TaggedRecord { labels, .. } => CKind::TaggedRecord(shape(labels)),
            CStructForm::Record { labels, .. } => CKind::Record(shape(labels)),
        };
        let fields = layout
            .fields
            .iter()
            .map(|field| CSlot {
                offset: field.offset as usize,
                ty: field.ty,
                nested: match field.ty {
                    CField::Struct(index) => out.get(index as usize).cloned(),
                    _ => None,
                },
            })
            .collect();
        out.push(Arc::new(CLayout {
            kind,
            size: layout.size as usize,
            fields,
        }));
    }
    out
}

/// The payload of a C struct object.
#[derive(Debug, Clone)]
pub struct CStructData {
    pub layout: Arc<CLayout>,
    /// The C bytes, 8-byte aligned, little endian.
    pub bytes: Box<[u64]>,
    /// Per field, the owned heap object of a field that needs one, else
    /// [`FlatVal::UNIT`].
    pub boxed: Box<[FlatVal]>,
}

impl CStructData {
    #[must_use]
    pub fn len(&self) -> usize {
        self.boxed.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.boxed.is_empty()
    }

    /// The tag of a positional struct.
    #[must_use]
    pub fn tag(&self) -> Option<TagId> {
        match self.layout.kind {
            CKind::Tagged(tag) => Some(tag),
            CKind::TaggedRecord(_) | CKind::Record(_) => None,
        }
    }

    /// The canonical shape of a record struct.
    #[must_use]
    pub fn shape(&self) -> Option<ShapeId> {
        match self.layout.kind {
            CKind::TaggedRecord(shape) | CKind::Record(shape) => Some(shape),
            CKind::Tagged(_) => None,
        }
    }

    /// The field at `index` in value order, borrowed from the struct.
    #[must_use]
    pub fn field(&self, index: usize) -> Option<FlatVal> {
        let boxed = *self.boxed.get(index)?;
        if boxed.is_ptr() {
            return Some(boxed);
        }
        decode(&self.bytes, self.layout.fields.get(index)?)
    }

    /// Every field in value order, borrowed from the struct.
    #[must_use]
    pub fn fields(&self) -> Option<Vec<FlatVal>> {
        (0..self.len()).map(|index| self.field(index)).collect()
    }

    /// The struct's C bytes.
    #[must_use]
    pub fn c_bytes(&self) -> Vec<u8> {
        (0..self.layout.size)
            .map(|at| byte(&self.bytes, at))
            .collect()
    }
}

/// Decodes a field a register holds unboxed; `None` for a boxed one.
fn decode(words: &[u64], slot: &CSlot) -> Option<FlatVal> {
    let word = words.get(slot.offset / 8)?.to_le_bytes();
    let at = slot.offset % 8;
    let bytes = |n: usize| word.get(at..at + n);
    Some(match slot.ty {
        CField::Bool => FlatVal::from_bool(word[at] != 0),
        CField::Int8 => FlatVal::from_int8(i8::from_le_bytes([word[at]])),
        CField::UInt8 => FlatVal::from_uint8(word[at]),
        CField::Int16 => FlatVal::from_int16(i16::from_le_bytes(bytes(2)?.try_into().ok()?)),
        CField::UInt16 => FlatVal::from_uint16(u16::from_le_bytes(bytes(2)?.try_into().ok()?)),
        CField::Int32 => FlatVal::from_int(i32::from_le_bytes(bytes(4)?.try_into().ok()?)),
        CField::UInt32 => FlatVal::from_uint32(u32::from_le_bytes(bytes(4)?.try_into().ok()?)),
        CField::Float32 => FlatVal::from_float32(f32::from_le_bytes(bytes(4)?.try_into().ok()?)),
        CField::Float64 => FlatVal::try_from_float(f64::from_le_bytes(word))?,
        CField::Int64 | CField::UInt64 | CField::Struct(_) => return None,
    })
}

fn byte(words: &[u64], at: usize) -> u8 {
    words
        .get(at / 8)
        .map_or(0, |word| word.to_le_bytes()[at % 8])
}

fn put(words: &mut [u64], offset: usize, value: &[u8]) {
    for (k, &b) in value.iter().enumerate() {
        let at = offset + k;
        if let Some(word) = words.get_mut(at / 8) {
            let mut bytes = word.to_le_bytes();
            bytes[at % 8] = b;
            *word = u64::from_le_bytes(bytes);
        }
    }
}

impl FlatHeap {
    /// The payload of `val` when it is a C struct object.
    #[must_use]
    pub fn c_struct(&self, val: FlatVal) -> Option<&CStructData> {
        let ptr = self.check_ptr(val).ok()?;
        let w0 = self.word0(ptr);
        if !matches!(word0_kind(w0), OBJ_TAGGED | OBJ_RECORD)
            || word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD == 0
        {
            return None;
        }
        match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::CStruct(data)) => Some(data),
            _ => None,
        }
    }

    /// The C struct `val` holds, borrowed: `val` itself, or the C record in
    /// the tagged wrapper of a tagged record struct.
    #[must_use]
    pub fn c_struct_within(&self, val: FlatVal) -> Option<&CStructData> {
        if let Some(data) = self.c_struct(val) {
            return Some(data);
        }
        let ptr = self.check_ptr(val).ok()?;
        let w0 = self.word0(ptr);
        if word0_kind(w0) != OBJ_TAGGED
            || word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD != 0
            || word0_slot_count(w0) != 1
        {
            return None;
        }
        let inner = self.c_struct(FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS]))?;
        matches!(inner.layout.kind, CKind::TaggedRecord(_)).then_some(inner)
    }

    /// Allocates a C struct of `layout` from its owned fields in value order,
    /// taking ownership of each field.
    pub fn construct_c_struct(
        &mut self,
        layout: &Arc<CLayout>,
        fields: Vec<FlatVal>,
    ) -> Result<FlatVal, Error> {
        let mut bytes = vec![0u64; layout.size.div_ceil(8)].into_boxed_slice();
        let encoded = if fields.len() == layout.fields.len() {
            layout
                .fields
                .iter()
                .zip(&fields)
                .try_for_each(|(slot, &value)| self.encode(&mut bytes, slot, value))
        } else {
            Err(Error::ExpectedObject)
        };
        if let Err(error) = encoded {
            self.drop_values(fields)?;
            return Err(error);
        }
        let boxed = fields
            .iter()
            .map(|value| {
                if value.is_ptr() {
                    *value
                } else {
                    FlatVal::UNIT
                }
            })
            .collect();
        let kind = match layout.kind {
            CKind::Tagged(_) => OBJ_TAGGED,
            CKind::TaggedRecord(_) | CKind::Record(_) => OBJ_RECORD,
        };
        let data = CStructData {
            layout: Arc::clone(layout),
            bytes,
            boxed,
        };
        self.flat_stats.c_structs_allocated += 1;
        Ok(self.alloc_cold(
            kind,
            OBJ_FLAG_COLD_PAYLOAD,
            ColdObject::CStruct(Box::new(data)),
        ))
    }

    fn encode(&mut self, words: &mut [u64], slot: &CSlot, value: FlatVal) -> Result<(), Error> {
        let at = slot.offset;
        match slot.ty {
            CField::Bool => put(
                words,
                at,
                &[u8::from(value.as_bool().ok_or(Error::ExpectedBoolean)?)],
            ),
            CField::Int8 => put(
                words,
                at,
                &value.as_int8().ok_or(Error::ExpectedInt)?.to_le_bytes(),
            ),
            CField::UInt8 => put(words, at, &[value.as_uint8().ok_or(Error::ExpectedInt)?]),
            CField::Int16 => put(
                words,
                at,
                &value.as_int16().ok_or(Error::ExpectedInt)?.to_le_bytes(),
            ),
            CField::UInt16 => {
                put(
                    words,
                    at,
                    &value.as_uint16().ok_or(Error::ExpectedInt)?.to_le_bytes(),
                );
            }
            CField::Int32 => put(
                words,
                at,
                &value.as_int().ok_or(Error::ExpectedInt)?.to_le_bytes(),
            ),
            CField::UInt32 => {
                put(
                    words,
                    at,
                    &value.as_uint32().ok_or(Error::ExpectedInt)?.to_le_bytes(),
                );
            }
            CField::Float32 => {
                put(
                    words,
                    at,
                    &value
                        .as_float32()
                        .ok_or(Error::ExpectedFloat)?
                        .to_le_bytes(),
                );
            }
            CField::Float64 => put(words, at, &self.as_float(value)?.to_le_bytes()),
            CField::Int64 => put(words, at, &self.as_int64(value)?.to_le_bytes()),
            CField::UInt64 => put(words, at, &self.as_uint64(value)?.to_le_bytes()),
            CField::Struct(_) => {
                let nested = slot.nested.clone().ok_or(Error::ExpectedObject)?;
                if let CKind::TaggedRecord(_) = nested.kind {
                    // a field of a tagged record struct holds the tagged wrapper
                    let inner = self.project(value, 0)?;
                    let encoded = self.encode_nested(words, at, &nested, inner);
                    self.drop_val(inner)?;
                    encoded?;
                } else {
                    self.encode_nested(words, at, &nested, value)?;
                }
            }
        }
        Ok(())
    }

    fn encode_nested(
        &mut self,
        words: &mut [u64],
        at: usize,
        nested: &CLayout,
        value: FlatVal,
    ) -> Result<(), Error> {
        if let Some(data) = self.c_struct(value) {
            put(words, at, &data.c_bytes());
            return Ok(());
        }
        // an ordinary object, such as a value imported from the Reference
        for (index, field) in nested.fields.iter().enumerate() {
            let child = match nested.kind {
                CKind::Tagged(_) => self.project(value, index)?,
                CKind::TaggedRecord(shape) | CKind::Record(shape) => {
                    let label = *shape_fields(shape)
                        .get(index)
                        .ok_or(Error::ExpectedRecord)?;
                    self.record_field_by_id(value, label, None)?
                }
            };
            let shifted = CSlot {
                offset: at + field.offset,
                ty: field.ty,
                nested: field.nested.clone(),
            };
            let encoded = self.encode(words, &shifted, child);
            self.drop_val(child)?;
            encoded?;
        }
        Ok(())
    }
}
