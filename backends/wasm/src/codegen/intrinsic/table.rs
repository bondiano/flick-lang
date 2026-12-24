//! The kernel operations and the runtime bindings they stand for.

use flick_backend_support::layout::Primitive;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::codegen) enum Intrinsic {
    Length,
    FromResult,
    Equal,
    Show,
    Defect,
    StringSlice,
    IndexOf,
    LastIndexOf,
    EncodeUtf8,
    DecodeUtf8,
    Convert(Primitive),
    CharCode,
    ListGet,
    Initialize,
    ByteGet,
    ByteAt,
    ByteSlice,
    BytesToList,
    PackBytes,
    BytesEqual,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    ShiftLeft,
    ShiftRight,
    ShiftRightUnsigned,
}

impl Intrinsic {
    pub fn lookup(module: &str, name: &str) -> Option<Self> {
        Some(match (module, name) {
            ("flick:String", "length") | ("flick:rt", "listLength" | "bytesLength") => Self::Length,
            ("flick:rt", "defect") => Self::Defect,
            ("flick:rt", "show" | "showInt64" | "showUInt64" | "stringFromNumber") => Self::Show,
            ("flick:rt", "equals") => Self::Equal,
            ("flick:String", "indexOf" | "flickIndexOf") => Self::IndexOf,
            ("flick:String", "lastIndexOf" | "flickLastIndexOf") => Self::LastIndexOf,
            ("flick:rt", "bytesEncodeUtf8") => Self::EncodeUtf8,
            ("flick:rt", "bytesDecodeUtf8") => Self::DecodeUtf8,
            ("flick:rt", "toInt8") => Self::Convert(Primitive::Int8),
            ("flick:rt", "toInt16") => Self::Convert(Primitive::Int16),
            ("flick:rt", "toInt32" | "intTruncate") => Self::Convert(Primitive::Int),
            ("flick:rt", "toInt64") => Self::Convert(Primitive::Int64),
            ("flick:rt", "toUInt8") => Self::Convert(Primitive::UInt8),
            ("flick:rt", "toUInt16") => Self::Convert(Primitive::UInt16),
            ("flick:rt", "toUInt32") => Self::Convert(Primitive::UInt32),
            ("flick:rt", "toUInt64") => Self::Convert(Primitive::UInt64),
            ("flick:rt", "toFloat32") => Self::Convert(Primitive::Float32),
            ("flick:rt", "toFloat64") => Self::Convert(Primitive::Float),
            ("flick:String", "slice" | "flickSlice") => Self::StringSlice,
            ("flick:String", "charCodeAt" | "flickCharCodeAt") => Self::CharCode,
            ("flick:rt", "listGet") => Self::ListGet,
            ("flick:rt", "listInitialize") => Self::Initialize,
            ("flick:rt", "bytesGet") => Self::ByteGet,
            ("flick:rt", "bytesAt") => Self::ByteAt,
            ("flick:rt", "bytesSlice") => Self::ByteSlice,
            ("flick:rt", "bytesToList") => Self::BytesToList,
            ("flick:rt", "bytesFromList") => Self::PackBytes,
            ("flick:rt", "bytesEqualConstantTime") => Self::BytesEqual,
            ("flick:rt", "bitAnd") => Self::BitAnd,
            ("flick:rt", "bitOr") => Self::BitOr,
            ("flick:rt", "bitXor") => Self::BitXor,
            ("flick:rt", "bitNot") => Self::BitNot,
            ("flick:rt", "shiftLeft") => Self::ShiftLeft,
            ("flick:rt", "shiftRight") => Self::ShiftRight,
            ("flick:rt", "shiftRightUnsignedInt") => Self::ShiftRightUnsigned,
            _ => return None,
        })
    }

    pub fn arity(self) -> usize {
        match self {
            Self::FromResult
            | Self::Show
            | Self::Defect
            | Self::EncodeUtf8
            | Self::DecodeUtf8
            | Self::Convert(_)
            | Self::Length
            | Self::BytesToList
            | Self::PackBytes
            | Self::BitNot => 1,
            Self::StringSlice | Self::ByteSlice => 3,
            _ => 2,
        }
    }
}
