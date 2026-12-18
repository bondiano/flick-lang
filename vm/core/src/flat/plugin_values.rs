//! The Engine's values as plugin values and back, without a detour through
//! a cold heap: scalars cross as they are, `Bytes` as buffers of the plugin.
//! Bytes the program made enter the plugin's memory the first time they
//! cross, copied once, and the value keeps a view of them from then on.

use std::mem;
use std::sync::Arc;

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::layout::{OBJ_BOXED_F64, OBJ_BYTES, OBJ_I64, OBJ_U64, word0_kind, word1_aux_id};
use super::val::FlatVal;
use crate::heap::{Error, StringRef};
use crate::plugins_abi::PluginValue;
use crate::plugins_buffers::{BufferHost, BufferView, ByteBuf};

impl FlatHeap {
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
            ByteBuf::View(mut view) => match view.take_bytes() {
                Ok(read) => read,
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
    use std::sync::Mutex;

    use super::*;
    use crate::plugins_buffers::Buffer;

    /// A plugin that keeps the buffers it adopts.
    #[derive(Default)]
    struct Plugin(Mutex<Vec<Option<Vec<u8>>>>);

    impl BufferHost for Plugin {
        fn adopt(&self, bytes: &[u8]) -> Result<Buffer, Error> {
            let mut buffers = self.0.lock().expect("buffers");
            buffers.push(Some(bytes.to_vec()));
            Ok(Buffer {
                handle: u32::try_from(buffers.len() - 1).expect("few"),
                len: u32::try_from(bytes.len()).expect("small"),
            })
        }

        fn take(&self, buffer: Buffer) -> Result<Vec<u8>, Error> {
            self.0.lock().expect("buffers")[buffer.handle as usize]
                .take()
                .ok_or_else(|| Error::Plugin("taken twice".to_owned()))
        }

        fn discard(&self, _handle: u32) {}
    }

    /// Native C FFI lends `Bytes` to C in place, and a callback may pass the
    /// same value to plugins while C still reads it.
    #[test]
    fn lent_bytes_keep_their_address_while_they_cross_to_plugins() {
        let one: Arc<dyn BufferHost> = Arc::new(Plugin::default());
        let other: Arc<dyn BufferHost> = Arc::new(Plugin::default());
        let mut flat = FlatHeap::new();
        let own = flat.alloc_bytes(b"abc".to_vec());
        let made = one.adopt(b"de").expect("adopts");
        let viewed = flat
            .from_plugin_value(PluginValue::Bytes(made), &one)
            .expect("a view");
        for (val, crossings, expected) in [
            (own, [&one, &other], &b"abc"[..]),
            (viewed, [&one, &one], &b"de"[..]),
        ] {
            // the lent argument holds a reference, so nothing moves to a plugin
            let held = flat.dup(val).expect("dup");
            let lent = flat.bytes_slice(held).expect("bytes").as_ptr();
            for host in crossings {
                let arg = flat.dup(held).expect("dup");
                flat.to_plugin_value(arg, host).expect("crosses");
                let now = flat.bytes_slice(held).expect("bytes");
                assert_eq!(now, expected);
                assert_eq!(now.as_ptr(), lent, "the lent buffer moved");
            }
        }
    }
}
