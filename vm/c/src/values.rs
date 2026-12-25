//! `flick_val_*` constructors, container mutators, inspectors, and destructor.

use std::collections::BTreeMap;
use std::ffi::c_char;
use std::{ptr, slice, str};

use flick_vm::embed::EmbedValue;

use crate::handles::{FlickVal, read_c_str};
use crate::{FlickStatus, FlickValKind, ffi_or, ffi_ptr, ffi_status};

/// Releases an owned value handle. `NULL` is a no-op.
///
/// # Safety
/// If non-null, `val` must be an owned [`FlickVal`] pointer not yet freed or transferred.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_free(val: *mut FlickVal) {
    ffi_or((), || {
        if !val.is_null() {
            // SAFETY: Caller transfers ownership of an owned `FlickVal` pointer.
            let _ = unsafe { Box::from_raw(val) };
        }
    });
}

/// Returns the discriminant kind of `val` (or `FLICK_VAL_UNIT` if `val` is `NULL`).
///
/// # Safety
/// If non-null, `val` must point to a valid [`FlickVal`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_kind(val: *const FlickVal) -> FlickValKind {
    ffi_or(FlickValKind::Unit, || {
        // SAFETY: Null-checked; caller provides a valid readable `FlickVal` pointer.
        let Some(val) = (unsafe { val.as_ref() }) else {
            return FlickValKind::Unit;
        };
        match val.value {
            // `flick_vm_register_host_fn` refuses a call with a lease
            EmbedValue::Unit | EmbedValue::Lease(_) => FlickValKind::Unit,
            EmbedValue::Bool(_) => FlickValKind::Bool,
            EmbedValue::Int(_) => FlickValKind::Int,
            EmbedValue::Int64(_) => FlickValKind::Int64,
            EmbedValue::Float(_) => FlickValKind::Float,
            EmbedValue::String(_) => FlickValKind::String,
            EmbedValue::Bytes(_) => FlickValKind::Bytes,
            EmbedValue::List(_) => FlickValKind::List,
            EmbedValue::Tuple(_) => FlickValKind::Tuple,
            EmbedValue::Record(_) => FlickValKind::Record,
            EmbedValue::Variant { .. } => FlickValKind::Variant,
        }
    })
}

/// Constructs a `Unit` value handle.
#[unsafe(no_mangle)]
pub extern "C" fn flick_val_unit() -> *mut FlickVal {
    ffi_ptr(|| FlickVal::into_owned_box(EmbedValue::Unit, None))
}

/// Constructs a `Bool` value handle.
#[unsafe(no_mangle)]
pub extern "C" fn flick_val_bool(value: bool) -> *mut FlickVal {
    ffi_ptr(|| FlickVal::into_owned_box(EmbedValue::Bool(value), None))
}

/// Constructs an `Int` (`i32`) value handle.
#[unsafe(no_mangle)]
pub extern "C" fn flick_val_int(value: i32) -> *mut FlickVal {
    ffi_ptr(|| FlickVal::into_owned_box(EmbedValue::Int(value), None))
}

/// Constructs an `Int64` (`i64`) value handle.
#[unsafe(no_mangle)]
pub extern "C" fn flick_val_int64(value: i64) -> *mut FlickVal {
    ffi_ptr(|| FlickVal::into_owned_box(EmbedValue::Int64(value), None))
}

/// Constructs a `Float` (`f64`) value handle.
#[unsafe(no_mangle)]
pub extern "C" fn flick_val_float(value: f64) -> *mut FlickVal {
    ffi_ptr(|| FlickVal::into_owned_box(EmbedValue::Float(value), None))
}

/// Constructs a `String` value handle from a NUL-terminated UTF-8 string.
///
/// # Safety
/// If non-null, `utf8_nul` must point to a valid NUL-terminated byte sequence.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_string(utf8_nul: *const c_char) -> *mut FlickVal {
    ffi_ptr(|| {
        // SAFETY: `read_c_str` rejects null pointers and validates UTF-8.
        let Ok(text) = (unsafe { read_c_str(utf8_nul) }) else {
            return ptr::null_mut();
        };
        FlickVal::into_owned_box(EmbedValue::String(text.to_owned()), None)
    })
}

/// Constructs a `String` value handle from an explicit UTF-8 byte slice.
///
/// # Safety
/// When `len > 0`, `utf8` must be non-null and valid for `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_string_len(utf8: *const c_char, len: usize) -> *mut FlickVal {
    ffi_ptr(|| {
        let bytes = if len == 0 {
            &[][..]
        } else if utf8.is_null() {
            return ptr::null_mut();
        } else {
            // SAFETY: Non-null and caller guarantees `len` readable bytes at `utf8`.
            unsafe { slice::from_raw_parts(utf8.cast::<u8>(), len) }
        };
        let Ok(text) = str::from_utf8(bytes) else {
            return ptr::null_mut();
        };
        FlickVal::into_owned_box(EmbedValue::String(text.to_owned()), None)
    })
}

/// Constructs a `Bytes` value handle from a byte buffer.
///
/// # Safety
/// When `len > 0`, `data` must be non-null and valid for `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_bytes(data: *const u8, len: usize) -> *mut FlickVal {
    ffi_ptr(|| {
        let bytes = if len == 0 {
            Vec::new()
        } else if data.is_null() {
            return ptr::null_mut();
        } else {
            // SAFETY: Non-null and caller guarantees `len` readable bytes at `data`.
            unsafe { slice::from_raw_parts(data, len) }.to_vec()
        };
        FlickVal::into_owned_box(EmbedValue::Bytes(bytes), None)
    })
}

/// Constructs an empty `List` value handle.
#[unsafe(no_mangle)]
pub extern "C" fn flick_val_list_new() -> *mut FlickVal {
    ffi_ptr(|| FlickVal::into_owned_box(EmbedValue::List(Vec::new()), None))
}

/// Appends a copy of `item` to `list`. Caller retains ownership of `item`.
///
/// # Safety
/// Any non-null pointers must refer to live, non-aliasing [`FlickVal`] handles.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_list_push(
    list: *mut FlickVal,
    item: *const FlickVal,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; `list` and `item` must be distinct valid handles.
        let (Some(list), Some(item)) = (unsafe { list.as_mut() }, unsafe { item.as_ref() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        let EmbedValue::List(items) = &mut list.value else {
            return FlickStatus::ErrTypeMismatch;
        };
        items.push(item.value.clone());
        FlickStatus::Ok
    })
}

/// Constructs an empty `Tuple` value handle.
#[unsafe(no_mangle)]
pub extern "C" fn flick_val_tuple_new() -> *mut FlickVal {
    ffi_ptr(|| FlickVal::into_owned_box(EmbedValue::Tuple(Vec::new()), None))
}

/// Appends a copy of `item` to `tuple`. Caller retains ownership of `item`.
///
/// # Safety
/// Any non-null pointers must refer to live, non-aliasing [`FlickVal`] handles.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_tuple_push(
    tuple: *mut FlickVal,
    item: *const FlickVal,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; `tuple` and `item` must be distinct valid handles.
        let (Some(tuple), Some(item)) = (unsafe { tuple.as_mut() }, unsafe { item.as_ref() })
        else {
            return FlickStatus::ErrInvalidArg;
        };
        let EmbedValue::Tuple(items) = &mut tuple.value else {
            return FlickStatus::ErrTypeMismatch;
        };
        items.push(item.value.clone());
        FlickStatus::Ok
    })
}

/// Constructs an empty `Record` value handle.
#[unsafe(no_mangle)]
pub extern "C" fn flick_val_record_new() -> *mut FlickVal {
    ffi_ptr(|| FlickVal::into_owned_box(EmbedValue::Record(BTreeMap::new()), None))
}

/// Sets `field` in `record` to a copy of `value`. Caller retains ownership of `value`.
///
/// # Safety
/// Non-null `record`/`value` must be valid non-aliasing handles, and `field` a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_record_set(
    record: *mut FlickVal,
    field: *const c_char,
    value: *const FlickVal,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive mutable access to `record` and readable `value`.
        let (Some(record), Some(value)) = (unsafe { record.as_mut() }, unsafe { value.as_ref() })
        else {
            return FlickStatus::ErrInvalidArg;
        };
        // SAFETY: `read_c_str` validates non-null and UTF-8.
        let Ok(field_name) = (unsafe { read_c_str(field) }) else {
            return FlickStatus::ErrInvalidArg;
        };
        let EmbedValue::Record(fields) = &mut record.value else {
            return FlickStatus::ErrTypeMismatch;
        };
        fields.insert(field_name.to_owned(), value.value.clone());
        FlickStatus::Ok
    })
}

/// Constructs a `Variant` value handle with `tag` and zero fields.
///
/// # Safety
/// If non-null, `tag` must point to a valid NUL-terminated UTF-8 string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_variant_new(tag: *const c_char) -> *mut FlickVal {
    ffi_ptr(|| {
        // SAFETY: `read_c_str` validates non-null and UTF-8.
        let Ok(tag_str) = (unsafe { read_c_str(tag) }) else {
            return ptr::null_mut();
        };
        if tag_str.is_empty() {
            return ptr::null_mut();
        }
        FlickVal::into_owned_box(
            EmbedValue::Variant {
                tag: tag_str.to_owned(),
                fields: Vec::new(),
            },
            None,
        )
    })
}

/// Appends a copy of `field` to `variant`. Caller retains ownership of `field`.
///
/// # Safety
/// Any non-null pointers must refer to live, non-aliasing [`FlickVal`] handles.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_variant_push_field(
    variant: *mut FlickVal,
    field: *const FlickVal,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; `variant` and `field` must be distinct valid handles.
        let (Some(variant), Some(field)) = (unsafe { variant.as_mut() }, unsafe { field.as_ref() })
        else {
            return FlickStatus::ErrInvalidArg;
        };
        let EmbedValue::Variant { fields, .. } = &mut variant.value else {
            return FlickStatus::ErrTypeMismatch;
        };
        fields.push(field.value.clone());
        FlickStatus::Ok
    })
}

/// Extracts a `Bool` payload from `val`.
///
/// # Safety
/// Non-null `val` and `out` must be valid for read and write respectively.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_as_bool(val: *const FlickVal, out: *mut bool) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller provides valid pointers for read/write.
        let (Some(val), Some(out)) = (unsafe { val.as_ref() }, unsafe { out.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        match val.value.as_bool() {
            Some(v) => {
                *out = v;
                FlickStatus::Ok
            }
            None => FlickStatus::ErrTypeMismatch,
        }
    })
}

/// Extracts an `Int` (`i32`) payload from `val`.
///
/// # Safety
/// Non-null `val` and `out` must be valid for read and write respectively.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_as_int(val: *const FlickVal, out: *mut i32) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller provides valid pointers for read/write.
        let (Some(val), Some(out)) = (unsafe { val.as_ref() }, unsafe { out.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        match val.value.as_int() {
            Some(v) => {
                *out = v;
                FlickStatus::Ok
            }
            None => FlickStatus::ErrTypeMismatch,
        }
    })
}

/// Extracts an `Int64` (`i64`) payload from `val`.
///
/// # Safety
/// Non-null `val` and `out` must be valid for read and write respectively.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_as_int64(val: *const FlickVal, out: *mut i64) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller provides valid pointers for read/write.
        let (Some(val), Some(out)) = (unsafe { val.as_ref() }, unsafe { out.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        match val.value.as_int64() {
            Some(v) => {
                *out = v;
                FlickStatus::Ok
            }
            None => FlickStatus::ErrTypeMismatch,
        }
    })
}

/// Extracts a `Float` (`f64`) payload from `val`.
///
/// # Safety
/// Non-null `val` and `out` must be valid for read and write respectively.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_as_float(val: *const FlickVal, out: *mut f64) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller provides valid pointers for read/write.
        let (Some(val), Some(out)) = (unsafe { val.as_ref() }, unsafe { out.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        match val.value.as_float() {
            Some(v) => {
                *out = v;
                FlickStatus::Ok
            }
            None => FlickStatus::ErrTypeMismatch,
        }
    })
}

/// Extracts a borrowed NUL-terminated UTF-8 string pointer (and optional byte length) from `val`.
///
/// # Safety
/// Non-null `val`, `out_utf8`, and optional `out_len` must be valid pointers; the
/// returned string pointer borrows from `val`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_as_string(
    val: *const FlickVal,
    out_utf8: *mut *const c_char,
    out_len: *mut usize,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; `out_len` is optional and may be null.
        let (Some(val), Some(out_utf8)) = (unsafe { val.as_ref() }, unsafe { out_utf8.as_mut() })
        else {
            return FlickStatus::ErrInvalidArg;
        };
        let Some(s) = val.value.as_str() else {
            return FlickStatus::ErrTypeMismatch;
        };
        *out_utf8 = val.text_nul.as_ptr().cast::<c_char>();
        // SAFETY: Null-checked before dereferencing optional `out_len`.
        if let Some(len_slot) = unsafe { out_len.as_mut() } {
            *len_slot = s.len();
        }
        FlickStatus::Ok
    })
}

/// Extracts a borrowed byte slice pointer and length from a `Bytes` value handle.
///
/// # Safety
/// Non-null pointers must be valid; the returned byte pointer borrows from `val`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_as_bytes(
    val: *const FlickVal,
    out_ptr: *mut *const u8,
    out_len: *mut usize,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller provides valid readable `val` and writable out-pointers.
        let (Some(val), Some(out_ptr), Some(out_len)) = (
            unsafe { val.as_ref() },
            unsafe { out_ptr.as_mut() },
            unsafe { out_len.as_mut() },
        ) else {
            return FlickStatus::ErrInvalidArg;
        };
        let Some(bytes) = val.value.as_bytes() else {
            return FlickStatus::ErrTypeMismatch;
        };
        *out_ptr = bytes.as_ptr();
        *out_len = bytes.len();
        FlickStatus::Ok
    })
}

/// Returns the number of elements in a `List` or `Tuple` handle (or `0` for other kinds / `NULL`).
///
/// # Safety
/// If non-null, `val` must point to a valid [`FlickVal`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_list_len(val: *const FlickVal) -> usize {
    ffi_or(0, || {
        // SAFETY: Null-checked; caller provides a valid readable `FlickVal` pointer.
        let Some(val) = (unsafe { val.as_ref() }) else {
            return 0;
        };
        match &val.value {
            EmbedValue::List(items) | EmbedValue::Tuple(items) => items.len(),
            EmbedValue::Variant { fields, .. } => fields.len(),
            _ => 0,
        }
    })
}

/// Clones the element at `index` of a `List`, `Tuple`, or `Variant` into a new owned handle.
///
/// # Safety
/// Non-null `val` and `out_item` must be valid pointers.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_list_get(
    val: *const FlickVal,
    index: usize,
    out_item: *mut *mut FlickVal,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller provides valid pointers for read/write.
        let (Some(val), Some(out_item)) = (unsafe { val.as_ref() }, unsafe { out_item.as_mut() })
        else {
            return FlickStatus::ErrInvalidArg;
        };
        *out_item = ptr::null_mut();
        let slice = match &val.value {
            EmbedValue::List(items) | EmbedValue::Tuple(items) => items.as_slice(),
            EmbedValue::Variant { fields, .. } => fields.as_slice(),
            _ => return FlickStatus::ErrTypeMismatch,
        };
        let Some(elem) = slice.get(index) else {
            return FlickStatus::ErrInvalidArg;
        };
        *out_item = FlickVal::into_owned_box(elem.clone(), None);
        FlickStatus::Ok
    })
}

/// Clones field `field` of a `Record` into a new owned value handle.
///
/// # Safety
/// Non-null `val`, `out_value`, and NUL-terminated `field` must be valid pointers.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_record_get(
    val: *const FlickVal,
    field: *const c_char,
    out_value: *mut *mut FlickVal,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller provides valid readable `val` and writable `out_value`.
        let (Some(val), Some(out_value)) = (unsafe { val.as_ref() }, unsafe { out_value.as_mut() })
        else {
            return FlickStatus::ErrInvalidArg;
        };
        *out_value = ptr::null_mut();
        // SAFETY: `read_c_str` validates non-null and UTF-8.
        let Ok(field_name) = (unsafe { read_c_str(field) }) else {
            return FlickStatus::ErrInvalidArg;
        };
        let Some(fields) = val.value.as_record() else {
            return FlickStatus::ErrTypeMismatch;
        };
        let Some(entry) = fields.get(field_name) else {
            return FlickStatus::ErrInvalidArg;
        };
        *out_value = FlickVal::into_owned_box(entry.clone(), None);
        FlickStatus::Ok
    })
}

/// Extracts the borrowed NUL-terminated constructor tag of a `Variant` handle.
///
/// # Safety
/// Non-null `val` and `out_tag` must be valid pointers; `*out_tag` borrows from `val`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_val_variant_tag(
    val: *const FlickVal,
    out_tag: *mut *const c_char,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller provides valid pointers for read/write.
        let (Some(val), Some(out_tag)) = (unsafe { val.as_ref() }, unsafe { out_tag.as_mut() })
        else {
            return FlickStatus::ErrInvalidArg;
        };
        if !matches!(val.value, EmbedValue::Variant { .. }) {
            return FlickStatus::ErrTypeMismatch;
        }
        *out_tag = val.text_nul.as_ptr().cast::<c_char>();
        FlickStatus::Ok
    })
}
