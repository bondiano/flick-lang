//! The Engine's values as plugin values and back, without a detour through
//! a cold heap: scalars cross as they are, a record as its fields and
//! `Bytes` as buffers of the plugin.
//! Bytes the program made enter the plugin's memory the first time they
//! cross, copied once, and the value keeps a view of them from then on.

use std::mem;
use std::sync::Arc;

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::interners::ShapeId;
use super::layout::{
    HEADER_WORDS, OBJ_BOXED_F64, OBJ_BYTES, OBJ_FLAG_COLD_PAYLOAD, OBJ_I64, OBJ_RECORD, OBJ_U64,
    word0_flags, word0_kind, word0_slot_count, word1_aux_id,
};
use super::val::FlatVal;
use crate::heap::{Error, StringRef};
use crate::plugins_abi::PluginValue;
use crate::plugins_buffers::{BufferHost, BufferView, ByteBuf};

impl FlatHeap {
    /// `val`, an argument a call into the plugin of `host` consumes, into
    /// `out`: a record as its fields, in the order of their labels, and
    /// anything else as [`Self::to_plugin_value`] makes it.
    ///
    /// # Errors
    /// As [`Self::to_plugin_value`].
    pub fn push_plugin_values(
        &mut self,
        val: FlatVal,
        host: &Arc<dyn BufferHost>,
        out: &mut Vec<PluginValue>,
    ) -> Result<(), Error> {
        let Some(fields) = self.fields_by_label(val) else {
            out.push(self.to_plugin_value(val, host)?);
            return Ok(());
        };
        for field in fields {
            out.push(self.to_plugin_value(field, host)?);
        }
        Ok(())
    }

    /// The fields of a record, in the order of their labels.
    fn fields_by_label(&self, val: FlatVal) -> Option<Vec<FlatVal>> {
        let ptr = self.check_ptr(val).ok()?;
        let (w0, w1) = (self.word0(ptr), self.word1(ptr));
        if word0_kind(w0) != OBJ_RECORD {
            return None;
        }
        let mut fields: Vec<(&str, FlatVal)> = if word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD == 0 {
            let slots = ptr as usize + HEADER_WORDS;
            let labels = ShapeId::from_raw(word1_aux_id(w1)).fields();
            (labels.iter().take(usize::from(word0_slot_count(w0))))
                .enumerate()
                .map(|(slot, label)| (label.as_str(), FlatVal::from_raw(self.words[slots + slot])))
                .collect()
        } else {
            let Some(ColdObject::LargeRecord { shape, fields }) = self.cold_get(word1_aux_id(w1))
            else {
                return None;
            };
            (shape.fields().iter().map(|label| label.as_str()))
                .zip(fields.iter().copied())
                .collect()
        };
        fields.sort_unstable_by_key(|&(label, _)| label);
        Some(fields.into_iter().map(|(_, field)| field).collect())
    }

    /// `val`, an argument a call into the plugin of `host` consumes, as a
    /// plugin value. `Bytes` nothing else holds move to the plugin, which
    /// may then change them; others are lent.
    ///
    /// # Errors
    /// When `val` is outside the value ABI, or the plugin fails to adopt
    /// its bytes.
    pub fn to_plugin_value(
        &mut self,
        val: FlatVal,
        host: &Arc<dyn BufferHost>,
    ) -> Result<PluginValue, Error> {
        if val.is_unit() {
            return Ok(PluginValue::Unit);
        }
        if let Some(v) = val.as_bool() {
            return Ok(PluginValue::Bool(v));
        }
        if let Some(v) = val.as_int() {
            return Ok(PluginValue::Int(v));
        }
        if let Some(v) = val.as_unboxed_float() {
            return Ok(PluginValue::Float(v));
        }
        if let Some(v) = val.as_int8() {
            return Ok(PluginValue::Int8(v));
        }
        if let Some(v) = val.as_int16() {
            return Ok(PluginValue::Int16(v));
        }
        if let Some(v) = val.as_uint8() {
            return Ok(PluginValue::Uint8(v));
        }
        if let Some(v) = val.as_uint16() {
            return Ok(PluginValue::Uint16(v));
        }
        if let Some(v) = val.as_uint32() {
            return Ok(PluginValue::Uint32(v));
        }
        if let Some(v) = val.as_float32() {
            return Ok(PluginValue::Float32(v));
        }
        let ptr = self.check_ptr(val)?;
        let w1 = self.word1(ptr);
        match word0_kind(self.word0(ptr)) {
            OBJ_I64 => Ok(PluginValue::Int64(i64::from_ne_bytes(w1.to_ne_bytes()))),
            OBJ_U64 => Ok(PluginValue::Uint64(w1)),
            OBJ_BOXED_F64 => Ok(PluginValue::Float(f64::from_bits(w1))),
            OBJ_BYTES => {
                let moves = self.is_unique_node(val)?;
                self.bytes_to_plugin(word1_aux_id(w1), moves, host)
            }
            _ => match self.string_ref(val) {
                Ok(StringRef::Utf8(text, _)) => Ok(PluginValue::String(text.to_owned())),
                Ok(StringRef::Utf16(units)) => {
                    Ok(PluginValue::String(String::from_utf16_lossy(units)))
                }
                Err(_) => Err(refused()),
            },
        }
    }

    fn bytes_to_plugin(
        &mut self,
        idx: u32,
        moves: bool,
        host: &Arc<dyn BufferHost>,
    ) -> Result<PluginValue, Error> {
        let Some(ColdObject::Bytes(bytes)) = self.cold_get_mut(idx) else {
            return Err(Error::ExpectedObject);
        };
        if let ByteBuf::View(view) = bytes
            && view.is_of(host)
            && let Some(buffer) = view.buffer()
        {
            if moves {
                view.move_to_plugin();
                return Ok(PluginValue::OwnedBytes(buffer));
            }
            return Ok(PluginValue::Bytes(buffer));
        }
        // the program's bytes, or a buffer of another plugin or taken out
        let own = match mem::replace(bytes, ByteBuf::Owned(Vec::new())) {
            ByteBuf::Owned(own) => own,
            ByteBuf::View(view) => match view.bytes() {
                Ok(read) => read.to_vec(),
                Err(err) => {
                    *bytes = ByteBuf::View(view);
                    return Err(err);
                }
            },
        };
        let buffer = match host.adopt(&own) {
            Ok(buffer) => buffer,
            Err(err) => {
                *bytes = ByteBuf::Owned(own);
                return Err(err);
            }
        };
        if moves {
            *bytes = ByteBuf::Owned(own);
            Ok(PluginValue::OwnedBytes(buffer))
        } else {
            let view = BufferView::adopted(Arc::clone(host), buffer, own);
            *bytes = ByteBuf::View(Box::new(view));
            Ok(PluginValue::Bytes(buffer))
        }
    }

    /// A result of a call into the plugin of `host` as a value of this heap;
    /// its bytes stay in the plugin, as a view.
    ///
    /// # Errors
    /// When it exceeds the heap's limit.
    pub fn from_plugin_value(
        &mut self,
        value: PluginValue,
        host: &Arc<dyn BufferHost>,
    ) -> Result<FlatVal, Error> {
        let val = match value {
            PluginValue::Unit => FlatVal::unit(),
            PluginValue::Bool(v) => FlatVal::from_bool(v),
            PluginValue::Int(v) => FlatVal::from_int(v),
            PluginValue::Int8(v) => FlatVal::from_int8(v),
            PluginValue::Int16(v) => FlatVal::from_int16(v),
            PluginValue::Int64(v) => self.from_int64(v),
            PluginValue::Uint8(v) => FlatVal::from_uint8(v),
            PluginValue::Uint16(v) => FlatVal::from_uint16(v),
            PluginValue::Uint32(v) => FlatVal::from_uint32(v),
            PluginValue::Uint64(v) => self.from_uint64(v),
            PluginValue::Float(v) => self.from_float(v),
            PluginValue::Float32(v) => FlatVal::from_float32(v),
            PluginValue::String(text) => self.alloc_string(text),
            // a result's buffer is the caller's, whichever case carries it
            PluginValue::Bytes(buffer) | PluginValue::OwnedBytes(buffer) => {
                let view = BufferView::new(Arc::clone(host), buffer);
                self.alloc_byte_buf(ByteBuf::View(Box::new(view)))
            }
        };
        if let Err(err) = self.check_byte_limit() {
            let _ = self.drop_val(val);
            return Err(err);
        }
        Ok(val)
    }
}

fn refused() -> Error {
    Error::Plugin("a value outside the value ABI `flick.vm-plugin@0.1.0` cannot cross".to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::flat::interners::{FieldId, intern_shape};
    use crate::plugins_buffers::Buffer;

    struct NoBuffers;

    impl BufferHost for NoBuffers {
        fn adopt(&self, _: &[u8]) -> Result<Buffer, Error> {
            Err(Error::Plugin("no buffers".to_owned()))
        }

        fn take(&self, _: Buffer) -> Result<Vec<u8>, Error> {
            Err(Error::Plugin("no buffers".to_owned()))
        }

        fn discard(&self, _: u32) {}
    }

    #[test]
    fn a_record_crosses_as_its_fields_in_the_order_of_their_labels() {
        let mut heap = FlatHeap::new();
        let host: Arc<dyn BufferHost> = Arc::new(NoBuffers);
        let labels = ["stride", "offset", "scale"].map(FieldId::intern);
        let wide = heap.from_int64(1 << 40);
        let fields = [FlatVal::from_int(2), wide, FlatVal::from_int(3)];
        let record = heap.alloc_record_shaped(intern_shape(&labels), &fields);
        let mut out = Vec::new();
        heap.push_plugin_values(record, &host, &mut out)
            .expect("a record of scalars crosses");
        heap.push_plugin_values(FlatVal::from_bool(true), &host, &mut out)
            .expect("a scalar crosses");
        let expected = [
            PluginValue::Int64(1 << 40),
            PluginValue::Int(3),
            PluginValue::Int(2),
            PluginValue::Bool(true),
        ];
        assert_eq!(out, expected);
        heap.drop_val(record).expect("drops");
    }
}
