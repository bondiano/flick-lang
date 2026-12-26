//! Mapping between Flick checked IR types (`TypeRef` / `Num` / `ValueRep`) and
//! unboxed LLVM SSA types.

use flick_backend_support::specialize::ValueRep;
use flick_ir::{IrType, Lang, Num, NumKind, Program, TypeRef};

/// Concrete LLVM SSA value type used inside lowered functions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LlvmType {
    I1,
    I8,
    I16,
    I32,
    I64,
    F32,
    F64,
    Ptr,
}

impl LlvmType {
    /// Textual LLVM IR type name.
    #[must_use]
    pub const fn ir_name(self) -> &'static str {
        match self {
            Self::I1 => "i1",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::F32 => "float",
            Self::F64 => "double",
            Self::Ptr => "ptr",
        }
    }

    /// Zero/default constant literal for this LLVM type.
    #[must_use]
    pub const fn zero_lit(self) -> &'static str {
        match self {
            Self::I1 => "false",
            Self::I8 | Self::I16 | Self::I32 | Self::I64 => "0",
            Self::F32 | Self::F64 => "0.0",
            Self::Ptr => "null",
        }
    }

    /// Byte size of this value when stored in a heap aggregate slot.
    #[must_use]
    pub const fn slot_bytes(self, pointer_bits: u8) -> u32 {
        match self {
            Self::I1 | Self::I8 => 1,
            Self::I16 => 2,
            Self::I32 | Self::F32 => 4,
            Self::I64 | Self::F64 => 8,
            Self::Ptr => {
                if pointer_bits == 32 {
                    4
                } else {
                    8
                }
            }
        }
    }

    /// Whether this value is a heap-managed opaque pointer.
    #[must_use]
    pub const fn is_ptr(self) -> bool {
        matches!(self, Self::Ptr)
    }

    /// Bit width for integer types (`None` for floats and pointers).
    #[must_use]
    pub const fn int_bits(self) -> Option<u32> {
        match self {
            Self::I1 => Some(1),
            Self::I8 => Some(8),
            Self::I16 => Some(16),
            Self::I32 => Some(32),
            Self::I64 => Some(64),
            Self::F32 | Self::F64 | Self::Ptr => None,
        }
    }
}

/// Looks up the `@lang` role for `(module, name)` in `program.lang`.
#[must_use]
pub fn lang_of(program: &Program, module: &str, name: &str) -> Option<Lang> {
    program
        .lang
        .iter()
        .find(|item| item.module == module && item.name == name)
        .and_then(|item| Lang::from_name(&item.lang))
}

/// Maps a Flick [`Num`] kind to its unboxed LLVM SSA scalar type.
#[must_use]
pub fn llvm_type_of_num(num: Num) -> Option<LlvmType> {
    match num.kind() {
        NumKind::Integer { bits: 8, .. } => Some(LlvmType::I8),
        NumKind::Integer { bits: 16, .. } => Some(LlvmType::I16),
        NumKind::Integer { bits: 32, .. } => Some(LlvmType::I32),
        NumKind::Integer { bits: 64, .. } => Some(LlvmType::I64),
        NumKind::Float { bits: 32 } => Some(LlvmType::F32),
        NumKind::Float { bits: 64 } => Some(LlvmType::F64),
        NumKind::Integer { .. } | NumKind::Float { .. } | NumKind::Arbitrary => None,
    }
}

/// Determines the concrete LLVM SSA type for a monomorphic Flick [`TypeRef`].
#[must_use]
pub fn llvm_type_of_ref(program: &Program, ty: &TypeRef) -> LlvmType {
    match &**ty {
        IrType::Named { module, name, args } => {
            if let Some(lang) = lang_of(program, module, name) {
                return match lang {
                    Lang::Bool => LlvmType::I1,
                    Lang::Int8 | Lang::UInt8 => LlvmType::I8,
                    Lang::Int16 | Lang::UInt16 => LlvmType::I16,
                    Lang::Int | Lang::UInt32 | Lang::Unit => LlvmType::I32,
                    Lang::Int64 | Lang::UInt64 => LlvmType::I64,
                    Lang::Float32 => LlvmType::F32,
                    Lang::Float => LlvmType::F64,
                    _ => LlvmType::Ptr,
                };
            }
            if args.is_empty() && is_payload_free_enum(program, module, name) {
                return LlvmType::I32;
            }
            LlvmType::Ptr
        }
        IrType::Fun { .. }
        | IrType::Tuple(_)
        | IrType::Record { .. }
        | IrType::Var(_)
        | IrType::App { .. }
        | IrType::Forall { .. }
        | IrType::Exists { .. } => LlvmType::Ptr,
    }
}

/// Determines the LLVM SSA type for a specialized [`ValueRep`].
#[must_use]
pub fn llvm_type_of_rep(
    program: &Program,
    rep: &ValueRep,
    fallback_ty: Option<&TypeRef>,
) -> LlvmType {
    match rep {
        ValueRep::Unboxed(ty) => llvm_type_of_ref(program, ty),
        ValueRep::Boxed => fallback_ty.map_or(LlvmType::Ptr, |ty| llvm_type_of_ref(program, ty)),
    }
}

/// Whether `module.name` is a closed nominal data type whose constructors all carry zero fields.
#[must_use]
pub fn is_payload_free_enum(program: &Program, module: &str, name: &str) -> bool {
    let Some(m) = program.modules.iter().find(|m| m.name == module) else {
        return false;
    };
    let Some(decl) = m.types.iter().find(|t| t.name == name) else {
        return false;
    };
    !decl.constructors.is_empty() && decl.constructors.iter().all(|c| c.fields.is_empty())
}

/// Unwraps a curried `IrType::Fun` chain into `(parameter_types, return_type)`.
#[must_use]
pub fn split_fun_type(ty: &TypeRef, param_count: usize) -> (Vec<TypeRef>, TypeRef) {
    let mut params = Vec::with_capacity(param_count);
    let mut cursor = ty.clone();
    for _ in 0..param_count {
        if let IrType::Fun { param, result, .. } = &*cursor {
            params.push(param.clone());
            cursor = result.clone();
        } else {
            break;
        }
    }
    (params, cursor)
}

/// Checks whether `ty` represents a signed or unsigned numeric [`Num`].
#[must_use]
pub fn num_of_type(program: &Program, ty: &TypeRef) -> Option<Num> {
    let IrType::Named { module, name, .. } = &**ty else {
        return None;
    };
    match lang_of(program, module, name)? {
        Lang::Int => Some(Num::Int),
        Lang::Int8 => Some(Num::Int8),
        Lang::Int16 => Some(Num::Int16),
        Lang::Int64 => Some(Num::Int64),
        Lang::UInt8 => Some(Num::UInt8),
        Lang::UInt16 => Some(Num::UInt16),
        Lang::UInt32 => Some(Num::UInt32),
        Lang::UInt64 => Some(Num::UInt64),
        Lang::Float => Some(Num::Float),
        Lang::Float32 => Some(Num::Float32),
        Lang::BigInt => Some(Num::BigInt),
        _ => None,
    }
}
