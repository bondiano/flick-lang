//! Safe value marshaling from Flick `Heap`/`Value` into aligned C byte buffers.

use std::collections::BTreeMap;
use std::ffi::CString;
use std::ptr::NonNull;

use flick_core::ir::memory::{CPointerRepr, CStructRepr, CType};

use super::callbacks::{Callbacks, Loan, PassedAt, Signature};
use super::layout::{struct_layout, type_layout};
pub(super) use super::marshal_read::{read_c_value, write_callback_return};
use super::raw::{AlignedBuf, RawFinalizer};
use super::{CallbackTrap, NativeHandle};
use flick_vm_core::{Data, DefectSpec, Error, Heap, Value};

pub(super) const OPTION_NONE_TAG: &str = "Prelude.Option.None";
pub(super) const OPTION_SOME_TAG: &str = "Prelude.Option.Some";

pub(super) fn write_usize(dst: &mut [u8], val: usize) {
    let bytes = val.to_ne_bytes();
    dst[..bytes.len()].copy_from_slice(&bytes);
}

pub(super) fn write_isize(dst: &mut [u8], val: isize) {
    let bytes = val.to_ne_bytes();
    dst[..bytes.len()].copy_from_slice(&bytes);
}

fn strict_utf8<'a>(heap: &'a Heap, val: &Value) -> Result<&'a str, CallbackTrap> {
    heap.admit_ordinary(val).map_err(CallbackTrap::Fault)?;
    let Value::Object(tok) = val else {
        return Err(CallbackTrap::Fault(Error::ExpectedString));
    };
    match &heap.object(tok.id()).map_err(CallbackTrap::Fault)?.data {
        Data::String(s) => Ok(s.as_str()),
        Data::Utf16(_) => Err(CallbackTrap::Defect(DefectSpec::custom(
            "string with lone UTF-16 surrogates cannot cross as UTF-8 C `const char *`",
        ))),
        _ => Err(CallbackTrap::Fault(Error::ExpectedString)),
    }
}

pub(super) fn make_cstring(heap: &Heap, val: &Value) -> Result<CString, CallbackTrap> {
    let text = strict_utf8(heap, val)?;
    CString::new(text).map_err(|_| {
        CallbackTrap::Defect(DefectSpec::custom(
            "Flick `String` passed to C `const char *` contains an interior NUL byte",
        ))
    })
}

fn native_handle_ref<'a>(heap: &'a Heap, val: &Value) -> Result<&'a NativeHandle, CallbackTrap> {
    heap.admit_ordinary(val).map_err(CallbackTrap::Fault)?;
    let Value::Object(tok) = val else {
        return Err(CallbackTrap::Fault(Error::NativeFfi(
            "expected native C handle object".into(),
        )));
    };
    match &heap.object(tok.id()).map_err(CallbackTrap::Fault)?.data {
        Data::NativeHandle(h) => Ok(h),
        _ => Err(CallbackTrap::Fault(Error::NativeFfi(
            "expected native C handle object".into(),
        ))),
    }
}

/// Call-scoped temporary buffers keeping C strings, byte slices, and the
/// loans of `FuncRef` trampolines alive across one `ffi_call`.
pub(super) struct CallArena<'a> {
    pub(super) cstrings: Vec<CString>,
    pub(super) byte_views: Vec<Box<[u8]>>,
    pub(super) loans: Vec<Loan>,
    /// The C copies of the structs passed by pointer, by parameter index.
    pub(super) structs: Vec<(usize, AlignedBuf)>,
    /// The program's trampolines and the binding called; none for a
    /// callback's result, which cannot be a `FuncRef`.
    callbacks: Option<(&'a Callbacks, &'a str)>,
    /// The parameter being marshaled.
    param: usize,
}

impl<'a> CallArena<'a> {
    pub(super) fn new(callbacks: Option<(&'a Callbacks, &'a str)>) -> Self {
        Self {
            cstrings: Vec::new(),
            byte_views: Vec::new(),
            loans: Vec::new(),
            structs: Vec::new(),
            callbacks,
            param: 0,
        }
    }
}

/// Packs one Flick argument `val` of C type `ty` into `dst` (for `ffi_call` or struct field).
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "complete Flick-to-C value marshaling across all CType variants"
)]
pub(super) fn write_flick_to_c(
    heap: &mut Heap,
    ty: &CType,
    val: &Value,
    is_owned: bool,
    copy_bytes_view: bool,
    finalizers: &BTreeMap<(String, String), RawFinalizer>,
    arena: &mut CallArena<'_>,
    dst: &mut [u8],
) -> Result<(), CallbackTrap> {
    match ty {
        CType::Void => Ok(()),
        CType::Bool => {
            let Value::Bool(b) = val else {
                return Err(CallbackTrap::Fault(Error::ExpectedBoolean));
            };
            dst[0] = u8::from(*b);
            Ok(())
        }
        CType::Int8 => {
            let Value::Int8(n) = val else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "expected Int8".into(),
                )));
            };
            dst[0] = n.to_ne_bytes()[0];
            Ok(())
        }
        CType::UInt8 => {
            let Value::UInt8(n) = val else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "expected UInt8".into(),
                )));
            };
            dst[0] = *n;
            Ok(())
        }
        CType::Int16 => {
            let Value::Int16(n) = val else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "expected Int16".into(),
                )));
            };
            dst[..2].copy_from_slice(&n.to_ne_bytes());
            Ok(())
        }
        CType::UInt16 => {
            let Value::UInt16(n) = val else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "expected UInt16".into(),
                )));
            };
            dst[..2].copy_from_slice(&n.to_ne_bytes());
            Ok(())
        }
        CType::Int32 => {
            let Value::Int(n) = val else {
                return Err(CallbackTrap::Fault(Error::ExpectedInt));
            };
            dst[..4].copy_from_slice(&n.to_ne_bytes());
            Ok(())
        }
        CType::UInt32 => {
            let Value::UInt32(n) = val else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "expected UInt32".into(),
                )));
            };
            dst[..4].copy_from_slice(&n.to_ne_bytes());
            Ok(())
        }
        CType::Int64 => {
            let Value::Int64(n) = val else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "expected Int64".into(),
                )));
            };
            dst[..8].copy_from_slice(&n.to_ne_bytes());
            Ok(())
        }
        CType::UInt64 => {
            let Value::UInt64(n) = val else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "expected UInt64".into(),
                )));
            };
            dst[..8].copy_from_slice(&n.to_ne_bytes());
            Ok(())
        }
        CType::Float32 => {
            let Value::Float32(n) = val else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "expected Float32".into(),
                )));
            };
            dst[..4].copy_from_slice(&n.to_ne_bytes());
            Ok(())
        }
        CType::Float64 => {
            let Value::Float(n) = val else {
                return Err(CallbackTrap::Fault(Error::ExpectedFloat));
            };
            dst[..8].copy_from_slice(&n.to_ne_bytes());
            Ok(())
        }
        CType::CString => {
            let cstr = make_cstring(heap, val)?;
            let ptr_addr = cstr.as_ptr() as usize;
            arena.cstrings.push(cstr);
            write_usize(dst, ptr_addr);
            Ok(())
        }
        CType::Bytes => {
            let raw_slice = heap.bytes(val).map_err(CallbackTrap::Fault)?;
            let ptr_addr = if raw_slice.is_empty() {
                NonNull::<u8>::dangling().as_ptr() as usize
            } else if copy_bytes_view {
                let pinned: Box<[u8]> = raw_slice.into();
                let addr = pinned.as_ptr() as usize;
                arena.byte_views.push(pinned);
                addr
            } else {
                raw_slice.as_ptr() as usize
            };
            write_usize(dst, ptr_addr);
            Ok(())
        }
        CType::Pointer { repr, .. } => {
            let addr = match repr {
                CPointerRepr::Opaque => {
                    let h = native_handle_ref(heap, val)?;
                    if is_owned {
                        h.transfer_to_c().map_err(CallbackTrap::Defect)?
                    } else {
                        h.borrow_addr().map_err(CallbackTrap::Defect)?
                    }
                }
                #[expect(clippy::cast_possible_truncation, reason = "C pointer width cast")]
                CPointerRepr::UInt64 => {
                    let Value::UInt64(u) = val else {
                        return Err(CallbackTrap::Fault(Error::NativeFfi(
                            "expected UInt64 pointer".into(),
                        )));
                    };
                    *u as usize
                }
                #[expect(
                    clippy::cast_possible_truncation,
                    clippy::cast_sign_loss,
                    reason = "C pointer width cast"
                )]
                CPointerRepr::Int64 => {
                    let Value::Int64(i) = val else {
                        return Err(CallbackTrap::Fault(Error::NativeFfi(
                            "expected Int64 pointer".into(),
                        )));
                    };
                    *i as usize
                }
            };
            write_usize(dst, addr);
            Ok(())
        }
        CType::OpaqueHandle { .. } => {
            let h = native_handle_ref(heap, val)?;
            let addr = if is_owned {
                h.transfer_to_c().map_err(CallbackTrap::Defect)?
            } else {
                h.borrow_addr().map_err(CallbackTrap::Defect)?
            };
            write_usize(dst, addr);
            Ok(())
        }
        CType::Nullable(inner) => {
            let tag = heap.tag(val).map_err(CallbackTrap::Fault)?;
            if tag == OPTION_NONE_TAG {
                write_usize(dst, 0);
                Ok(())
            } else if tag == OPTION_SOME_TAG {
                let payload = heap
                    .field(val, 0)
                    .map_err(CallbackTrap::Fault)?
                    .representation();
                write_flick_to_c(
                    heap,
                    inner,
                    &payload,
                    is_owned,
                    copy_bytes_view,
                    finalizers,
                    arena,
                    dst,
                )
            } else {
                Err(CallbackTrap::Fault(Error::ExpectedOption))
            }
        }
        CType::Struct { repr, fields, .. } => {
            let layout = struct_layout(fields);
            let field_vals = extract_struct_fields(heap, repr, val, fields.len())?;
            for ((field_ty, field_val), &offset) in
                fields.iter().zip(&field_vals).zip(&layout.field_offsets)
            {
                let f_size = type_layout(field_ty).size;
                write_flick_to_c(
                    heap,
                    field_ty,
                    field_val,
                    false,
                    copy_bytes_view,
                    finalizers,
                    arena,
                    &mut dst[offset..offset + f_size],
                )?;
            }
            Ok(())
        }
        CType::FuncRef {
            params,
            takes_unit,
            ret,
        } => {
            let Some((callbacks, binding)) = arena.callbacks else {
                return Err(CallbackTrap::Fault(Error::NativeFfi(
                    "a `FuncRef` cannot cross to C as a callback's result".into(),
                )));
            };
            let sig = Signature {
                params,
                takes_unit: *takes_unit,
                ret,
            };
            let at = PassedAt {
                binding,
                param: arena.param,
            };
            let trampoline = callbacks.trampoline(heap, val, &sig, at, finalizers)?;
            write_usize(dst, trampoline.code_addr());
            arena.loans.push(Loan::new(arena.param, trampoline));
            Ok(())
        }
    }
}

fn extract_struct_fields(
    heap: &Heap,
    repr: &CStructRepr,
    val: &Value,
    expected_len: usize,
) -> Result<Vec<Value>, CallbackTrap> {
    match repr {
        CStructRepr::Unboxed => Ok(vec![val.representation()]),
        CStructRepr::Tagged { .. } => {
            let mut out = Vec::with_capacity(expected_len);
            for idx in 0..expected_len {
                let f = heap.field(val, idx).map_err(CallbackTrap::Fault)?;
                out.push(f.representation());
            }
            Ok(out)
        }
        CStructRepr::TaggedRecord { record_labels, .. } => {
            let rec_val = heap
                .field(val, 0)
                .map_err(CallbackTrap::Fault)?
                .representation();
            let mut out = Vec::with_capacity(record_labels.len());
            for label in record_labels {
                let f = heap
                    .named_field(&rec_val, label)
                    .map_err(CallbackTrap::Fault)?;
                out.push(f.representation());
            }
            Ok(out)
        }
        CStructRepr::UnboxedRecord { record_labels } => {
            let mut out = Vec::with_capacity(record_labels.len());
            for label in record_labels {
                let f = heap.named_field(val, label).map_err(CallbackTrap::Fault)?;
                out.push(f.representation());
            }
            Ok(out)
        }
    }
}

/// Marshals all non-void parameters of `abi` into `AlignedBuf`s ready for `invoke_raw_call`.
/// A `Bytes` parameter with a `lent` address passes that address as is, and a
/// struct in `pointers` passes the address of its copy in `arena`.
#[expect(
    clippy::too_many_arguments,
    reason = "one C call's arguments and their state"
)]
pub(super) fn marshal_call_args(
    heap: &mut Heap,
    abi_params: &[CType],
    owned_indices: &[usize],
    args: &[Value],
    lent: &[Option<usize>],
    pointers: &[(usize, bool)],
    finalizers: &BTreeMap<(String, String), RawFinalizer>,
    arena: &mut CallArena<'_>,
) -> Result<Vec<AlignedBuf>, CallbackTrap> {
    let has_callbacks = abi_params.iter().any(contains_func_ref);
    let mut bufs = Vec::with_capacity(abi_params.len());
    for (idx, (param_ty, val)) in abi_params.iter().zip(args).enumerate() {
        if *param_ty == CType::Void {
            continue;
        }
        arena.param = idx;
        // the caller lends `Bytes`, or a struct C only reads, in place
        if let Some(addr) = lent.get(idx).copied().flatten()
            && (*param_ty == CType::Bytes || pointers.contains(&(idx, false)))
        {
            let mut buf = AlignedBuf::zeroed(8);
            write_usize(buf.as_bytes_mut(), addr);
            bufs.push(buf);
            continue;
        }
        let size = type_layout(param_ty).size.max(8);
        let mut buf = AlignedBuf::zeroed(size);
        let is_owned = owned_indices.contains(&idx);
        if pointers.iter().any(|&(pointer, _)| pointer == idx) {
            let mut target = AlignedBuf::zeroed(type_layout(param_ty).size);
            write_flick_to_c(
                heap,
                param_ty,
                val,
                is_owned,
                has_callbacks,
                finalizers,
                arena,
                target.as_bytes_mut(),
            )?;
            let mut buf = AlignedBuf::zeroed(8);
            write_usize(buf.as_bytes_mut(), target.as_bytes().as_ptr() as usize);
            arena.structs.push((idx, target));
            bufs.push(buf);
            continue;
        }
        write_flick_to_c(
            heap,
            param_ty,
            val,
            is_owned,
            has_callbacks,
            finalizers,
            arena,
            buf.as_bytes_mut(),
        )?;
        bufs.push(buf);
    }
    Ok(bufs)
}

/// Whether reading a C value of `ty` copies it into a new VM value: strings
/// and structs do, scalars and addresses do not.
pub(super) fn read_copies(ty: &CType) -> bool {
    match ty {
        CType::CString | CType::Struct { .. } => true,
        CType::Nullable(inner) => read_copies(inner),
        _ => false,
    }
}

fn contains_func_ref(ty: &CType) -> bool {
    match ty {
        CType::FuncRef { .. } => true,
        CType::Struct { fields, .. } => fields.iter().any(contains_func_ref),
        CType::Nullable(inner) => contains_func_ref(inner),
        _ => false,
    }
}
