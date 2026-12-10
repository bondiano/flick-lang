//! Safe unpacking of C values into Flick `Heap` values and callback return packing.

use std::collections::BTreeMap;
use std::ffi::CString;
use std::mem::size_of;
use std::sync::{Arc, Mutex};

use flick_core::ir::memory::{CPointerRepr, CStructRepr, CType};

use super::layout::{struct_layout, type_layout};
use super::marshal::{
    CallArena, OPTION_NONE_TAG, OPTION_SOME_TAG, make_cstring, write_flick_to_c, write_isize,
    write_usize,
};
use super::raw::{RawFinalizer, read_c_string_at};
use super::{CallbackTrap, NativeHandle};
use crate::reference::{Data, Error, Heap, Value};

fn read_usize(src: &[u8]) -> usize {
    let mut bytes = [0u8; size_of::<usize>()];
    bytes.copy_from_slice(&src[..size_of::<usize>()]);
    usize::from_ne_bytes(bytes)
}

fn read_isize(src: &[u8]) -> isize {
    let mut bytes = [0u8; size_of::<isize>()];
    bytes.copy_from_slice(&src[..size_of::<isize>()]);
    isize::from_ne_bytes(bytes)
}

/// Writes a Flick callback's return value into `libffi`'s `result` buffer, applying
/// `libffi`'s `ffi_arg` / `ffi_sarg` integer widening rule for narrow integer returns.
pub(super) fn write_callback_return(
    heap: &mut Heap,
    ty: &CType,
    val: &Value,
    dst: &mut [u8],
    returned_cstrings: &mut Vec<CString>,
) -> Result<(), CallbackTrap> {
    match ty {
        CType::Void => Ok(()),
        CType::Bool => {
            let Value::Bool(b) = val else {
                return Err(CallbackTrap::Fault(Error::ExpectedBoolean));
            };
            write_usize(dst, usize::from(*b));
            Ok(())
        }
        CType::UInt8 => {
            let Value::UInt8(n) = val else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "expected UInt8".into(),
                )));
            };
            write_usize(dst, usize::from(*n));
            Ok(())
        }
        CType::UInt16 => {
            let Value::UInt16(n) = val else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "expected UInt16".into(),
                )));
            };
            write_usize(dst, usize::from(*n));
            Ok(())
        }
        CType::UInt32 => {
            let Value::UInt32(n) = val else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "expected UInt32".into(),
                )));
            };
            write_usize(dst, *n as usize);
            Ok(())
        }
        CType::Int8 => {
            let Value::Int8(n) = val else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "expected Int8".into(),
                )));
            };
            write_isize(dst, isize::from(*n));
            Ok(())
        }
        CType::Int16 => {
            let Value::Int16(n) = val else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "expected Int16".into(),
                )));
            };
            write_isize(dst, isize::from(*n));
            Ok(())
        }
        CType::Int32 => {
            let Value::Int(n) = val else {
                return Err(CallbackTrap::Fault(Error::ExpectedInt));
            };
            let widened = isize::try_from(*n).unwrap_or(0);
            write_isize(dst, widened);
            Ok(())
        }
        CType::CString => {
            let cstr = make_cstring(heap, val)?;
            write_usize(dst, cstr.as_ptr() as usize);
            returned_cstrings.push(cstr);
            Ok(())
        }
        _ => {
            let dummy_trap = Arc::new(Mutex::new(None));
            let mut arena = CallArena::new();
            let res = write_flick_to_c(
                heap,
                ty,
                val,
                false,
                true,
                &BTreeMap::new(),
                &dummy_trap,
                &mut arena,
                dst,
            );
            returned_cstrings.extend(arena.cstrings);
            res
        }
    }
}

/// Unpacks a C value from `src` into an owned `Value` on `heap`.
///
/// `widened_int_ret` is `true` for the top-level `rvalue` slot written by `ffi_call`
/// (where `libffi` widens narrow integers to `ffi_arg` / `ffi_sarg`), and `false`
/// for callback parameters and `struct` fields.
#[expect(
    clippy::too_many_lines,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    reason = "exhaustive C ABI scalar and aggregate unpacking"
)]
pub(super) fn read_c_value(
    heap: &mut Heap,
    ty: &CType,
    src: &[u8],
    widened_int_ret: bool,
    finalizers: &BTreeMap<(String, String), RawFinalizer>,
) -> Result<Value, CallbackTrap> {
    Ok(match ty {
        CType::Void => Value::Unit,
        CType::Bool => {
            let raw = if widened_int_ret {
                (read_usize(src) & 0xff) as u8
            } else {
                src[0]
            };
            Value::Bool(raw != 0)
        }
        CType::Int8 => {
            let v = if widened_int_ret {
                read_isize(src) as i8
            } else {
                i8::from_ne_bytes([src[0]])
            };
            Value::Int8(v)
        }
        CType::UInt8 => {
            let v = if widened_int_ret {
                read_usize(src) as u8
            } else {
                src[0]
            };
            Value::UInt8(v)
        }
        CType::Int16 => {
            let v = if widened_int_ret {
                read_isize(src) as i16
            } else {
                i16::from_ne_bytes([src[0], src[1]])
            };
            Value::Int16(v)
        }
        CType::UInt16 => {
            let v = if widened_int_ret {
                read_usize(src) as u16
            } else {
                u16::from_ne_bytes([src[0], src[1]])
            };
            Value::UInt16(v)
        }
        CType::Int32 => {
            let v = if widened_int_ret {
                read_isize(src) as i32
            } else {
                let mut b = [0u8; 4];
                b.copy_from_slice(&src[..4]);
                i32::from_ne_bytes(b)
            };
            Value::Int(v)
        }
        CType::UInt32 => {
            let v = if widened_int_ret {
                read_usize(src) as u32
            } else {
                let mut b = [0u8; 4];
                b.copy_from_slice(&src[..4]);
                u32::from_ne_bytes(b)
            };
            Value::UInt32(v)
        }
        CType::Int64 => {
            let mut b = [0u8; 8];
            b.copy_from_slice(&src[..8]);
            Value::Int64(i64::from_ne_bytes(b))
        }
        CType::UInt64 => {
            let mut b = [0u8; 8];
            b.copy_from_slice(&src[..8]);
            Value::UInt64(u64::from_ne_bytes(b))
        }
        CType::Float32 => {
            let mut b = [0u8; 4];
            b.copy_from_slice(&src[..4]);
            Value::Float32(f32::from_ne_bytes(b))
        }
        CType::Float64 => {
            let mut b = [0u8; 8];
            b.copy_from_slice(&src[..8]);
            Value::Float(f64::from_ne_bytes(b))
        }
        CType::CString => {
            let addr = read_usize(src);
            let s = read_c_string_at(addr).map_err(CallbackTrap::Defect)?;
            heap.try_allocate(Data::String(s))
                .map_err(CallbackTrap::Fault)?
        }
        CType::Bytes => {
            return Err(CallbackTrap::Fault(Error::NativeFfi(
                "`Bytes` cannot be read from C without a byte length".into(),
            )));
        }
        CType::Pointer {
            type_module,
            type_name,
            repr,
        } => {
            let addr = read_usize(src);
            match repr {
                CPointerRepr::Opaque => {
                    let handle = NativeHandle::new_raw_pointer(addr, type_module, type_name);
                    heap.try_allocate(Data::NativeHandle(handle))
                        .map_err(CallbackTrap::Fault)?
                }
                CPointerRepr::UInt64 => Value::UInt64(addr as u64),
                CPointerRepr::Int64 => Value::Int64((addr as u64) as i64),
            }
        }
        CType::OpaqueHandle {
            type_module,
            type_name,
            finalizer,
        } => {
            let addr = read_usize(src);
            let resolved_fin = match finalizer {
                Some(fin) => finalizers
                    .get(&(fin.library.clone(), fin.symbol.clone()))
                    .cloned(),
                None => None,
            };
            let handle = NativeHandle::new_handle(addr, type_module, type_name, resolved_fin);
            heap.try_allocate(Data::NativeHandle(handle))
                .map_err(CallbackTrap::Fault)?
        }
        CType::Nullable(inner) => {
            let addr = read_usize(src);
            if addr == 0 {
                heap.construct(OPTION_NONE_TAG, Vec::new())
                    .map_err(CallbackTrap::Fault)?
            } else {
                let payload = read_c_value(heap, inner, src, false, finalizers)?;
                match heap.construct(OPTION_SOME_TAG, vec![payload]) {
                    Ok(v) => v,
                    Err(err) => return Err(CallbackTrap::Fault(err)),
                }
            }
        }
        CType::Struct { repr, fields, .. } => {
            let layout = struct_layout(fields);
            let mut built = Vec::with_capacity(fields.len());
            for (field_ty, &offset) in fields.iter().zip(&layout.field_offsets) {
                let f_size = type_layout(field_ty).size;
                match read_c_value(
                    heap,
                    field_ty,
                    &src[offset..offset + f_size],
                    false,
                    finalizers,
                ) {
                    Ok(v) => built.push(v),
                    Err(trap) => {
                        let _ = heap.drop_values(built);
                        return Err(trap);
                    }
                }
            }
            build_flick_struct(heap, repr, built).map_err(CallbackTrap::Fault)?
        }
        CType::FuncRef { .. } => {
            return Err(CallbackTrap::Fault(Error::NativeFfi(
                "`FuncRef` cannot be returned from C into Flick".into(),
            )));
        }
    })
}

fn build_flick_struct(
    heap: &mut Heap,
    repr: &CStructRepr,
    mut fields: Vec<Value>,
) -> Result<Value, Error> {
    match repr {
        CStructRepr::Unboxed => Ok(fields.pop().unwrap_or(Value::Unit)),
        CStructRepr::Tagged { tag } => heap.construct(tag, fields),
        CStructRepr::TaggedRecord { tag, record_labels } => {
            let entries: Vec<(String, Value)> = record_labels.iter().cloned().zip(fields).collect();
            let rec_val = heap.record(entries)?;
            heap.construct(tag, vec![rec_val])
        }
        CStructRepr::UnboxedRecord { record_labels } => {
            let entries: Vec<(String, Value)> = record_labels.iter().cloned().zip(fields).collect();
            heap.record(entries)
        }
    }
}
