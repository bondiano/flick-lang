//! Explicit bridged foreign-call metadata for the counted memory IR.
//!
//! Only callers that explicitly opt into foreign bridging emit
//! [`Operation::ForeignCall`](super::Operation::ForeignCall). Closed-world
//! lowering (`perceus::lower` and `perceus::lower_with_declarations`) never
//! constructs this node and continues to reject arbitrary foreign bindings.

use serde::{Deserialize, Serialize};

#[cfg(not(target_arch = "wasm32"))]
use super::MemorySpan;
use crate::{Adapter, ForeignMode};

/// Calling convention for a native C symbol.
#[cfg(not(target_arch = "wasm32"))]
#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub enum CCallingConvention {
    #[default]
    DefaultC,
}

/// Finalizer symbol invoked at `rc == 0` for an opaque nominal C handle unless
/// ownership was transferred to C via `owned`.
#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct CFinalizer {
    pub library: String,
    pub symbol: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_dir: Option<String>,
}

/// Flick heap representation of a `@c "pointer"` raw pointer type.
#[cfg(not(target_arch = "wasm32"))]
#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub enum CPointerRepr {
    /// Opaque nominal type (`@c "pointer" type RawPtr`), stored in `Data::NativeHandle` without a finalizer.
    #[default]
    Opaque,
    /// Unboxed `UInt64` address (`@c "pointer" unboxed type RawPtr = RawPtr UInt64`).
    UInt64,
    /// Unboxed `Int64` address (`@c "pointer" unboxed type RawPtr = RawPtr Int64`).
    Int64,
}

/// Flick heap representation of a `@c "struct"` single-constructor product type.
#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CStructRepr {
    /// Positional tagged constructor (`Data::Tagged`).
    Tagged { tag: String },
    /// Single-constructor closed-record variant (`Point { x : Int; y : Float }`),
    /// represented in Flick as `Data::Tagged` holding one `Data::Record` whose
    /// written declaration field labels are `record_labels`.
    TaggedRecord {
        tag: String,
        record_labels: Vec<String>,
    },
    /// Unboxed single-constructor closed-record variant (`unboxed type Point = Point { x : Int; y : Float }`),
    /// represented in Flick directly as `Data::Record` with written field labels `record_labels`.
    UnboxedRecord { record_labels: Vec<String> },
    /// Unboxed single-field constructor (`unboxed type Wrapper = Wrapper Int`).
    Unboxed,
}

/// Lowered C ABI representation of one value crossing a native VM foreign call.
#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CType {
    Void,
    Bool,
    Int8,
    Int16,
    Int32,
    Int64,
    UInt8,
    UInt16,
    UInt32,
    UInt64,
    Float32,
    Float64,
    /// UTF-8 NUL-terminated string (`const char *` in, `char *` / `const char *` copied out).
    CString,
    /// Borrowed `const uint8_t *` view into a `Bytes` value (`in` direction).
    Bytes,
    /// Raw pointer (`@c "pointer"`).
    Pointer {
        type_module: String,
        type_name: String,
        #[serde(default)]
        repr: CPointerRepr,
    },
    /// Opaque nominal handle (`void *`), optionally paired with a C finalizer.
    OpaqueHandle {
        type_module: String,
        type_name: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        finalizer: Option<CFinalizer>,
    },
    /// Nullable pointer/string/handle (`Option T` with `optional i` or `nullable`
    /// where `None` maps to `NULL`).
    Nullable(Box<CType>),
    /// By-value C `struct` (`@c "struct"` single-constructor product type) with
    /// fields in written declaration order and natural C alignment/padding.
    Struct {
        type_module: String,
        type_name: String,
        repr: CStructRepr,
        fields: Vec<CType>,
    },
    /// Plain C function pointer (`FuncRef (a -> b)`), adapted via a `libffi`
    /// closure trampoline bound to the owning VM thread.
    FuncRef {
        params: Vec<CType>,
        takes_unit: bool,
        ret: Box<CType>,
    },
}

/// Complete lowered C call descriptor carried on a native VM [`ForeignCallSpec`].
#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CCallAbi {
    #[serde(default)]
    pub flick_name: String,
    pub library: String,
    pub symbol: String,
    #[serde(default)]
    pub convention: CCallingConvention,
    pub params: Vec<CType>,
    pub ret: CType,
}

/// Structural wire-marshalling hint derived from checked compiler types so the
/// counted host bridge distinguishes `Int`, `Float`, and opaque `JsValue`/nominal
/// host handles without heuristic guessing or probing JS getters/proxies.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum WireHint {
    #[default]
    Any,
    Unit,
    Opaque,
    Int,
    Float,
    List(Box<WireHint>),
    Option(Box<WireHint>),
    Result(Box<WireHint>, Box<WireHint>),
    Tuple(Vec<WireHint>),
    Record(Vec<(String, WireHint)>),
    Fun {
        args: Vec<WireHint>,
        result: Box<WireHint>,
    },
    Eff(Box<WireHint>),
}

/// Self-contained specification for one explicitly bridged `Operation::ForeignCall`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ForeignCallSpec {
    pub module: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_dir: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub from: Option<String>,
    pub name: String,
    pub mode: ForeignMode,
    pub dicts: usize,
    pub arity: usize,
    pub taken: usize,
    pub runtime: bool,
    pub has_catch: bool,
    pub adapter: Adapter,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub arg_hints: Vec<WireHint>,
    #[serde(default)]
    pub result_hint: WireHint,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub remaining_stages: Vec<bool>,
    #[cfg(not(target_arch = "wasm32"))]
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub native_abi: Option<CCallAbi>,
    #[cfg(not(target_arch = "wasm32"))]
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decl_span: Option<MemorySpan>,
}

impl ForeignCallSpec {
    /// Number of consumed operand locals carried by `Operation::ForeignCall`.
    pub fn expected_args(&self) -> usize {
        self.dicts + self.arity + usize::from(self.has_catch)
    }

    /// Returns `true` when this call carries a lowered native C ABI descriptor.
    #[must_use]
    pub const fn has_native_abi(&self) -> bool {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.native_abi.is_some()
        }
        #[cfg(target_arch = "wasm32")]
        {
            false
        }
    }
}
