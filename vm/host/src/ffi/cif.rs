//! The libffi types and call interfaces of C signatures, checked at load time.

use flick_core::ir::memory::{CCallAbi, CType};
use libffi::middle::{Cif, Type};

/// Converts a [`CType`] into its corresponding `libffi::middle::Type`.
pub(super) fn build_libffi_type(ty: &CType) -> Result<Type, String> {
    Ok(match ty {
        CType::Void => Type::void(),
        CType::Bool | CType::UInt8 => Type::u8(),
        CType::Int8 => Type::i8(),
        CType::Int16 => Type::i16(),
        CType::UInt16 => Type::u16(),
        CType::Int32 => Type::i32(),
        CType::UInt32 => Type::u32(),
        CType::Int64 => Type::i64(),
        CType::UInt64 => Type::u64(),
        CType::Float32 => Type::f32(),
        CType::Float64 => Type::f64(),
        CType::CString
        | CType::Bytes
        | CType::Pointer { .. }
        | CType::OpaqueHandle { .. }
        | CType::Nullable(_)
        | CType::FuncRef { .. } => Type::pointer(),
        CType::Struct { fields, .. } => {
            let mut elems = Vec::with_capacity(fields.len());
            for field in fields {
                if *field == CType::Void {
                    return Err("C `struct` cannot contain a `void` field".into());
                }
                elems.push(build_libffi_type(field)?);
            }
            Type::structure(elems)
        }
    })
}

/// Validates and builds a `libffi::middle::Cif` for `abi`.
pub(super) fn build_cif_for_abi(abi: &CCallAbi) -> Result<Cif, String> {
    let mut args = Vec::with_capacity(abi.params.len());
    for param in &abi.params {
        if *param != CType::Void {
            args.push(build_libffi_type(param)?);
        }
    }
    let ret = build_libffi_type(&abi.ret)?;
    Cif::try_new(args, ret).map_err(|err| format!("libffi rejected C signature: {err:?}"))
}

/// Validates and builds a `libffi::middle::Cif` for a `FuncRef` callback.
pub(super) fn build_callback_cif(params: &[CType], ret: &CType) -> Result<Cif, String> {
    let mut args = Vec::with_capacity(params.len());
    for param in params {
        args.push(build_libffi_type(param)?);
    }
    let ret_ty = build_libffi_type(ret)?;
    Cif::try_new(args, ret_ty).map_err(|err| format!("libffi rejected callback signature: {err:?}"))
}
