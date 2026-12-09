//! The lang items of a program: the built-in entities the compiler knows by
//! their role. A backend finds them here, not by their names, which the
//! library that declares them may change.

use serde::{Deserialize, Serialize};

/// Where the program declares one lang item.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LangItem {
    /// The item's role, as `@lang` spells it: `option`, `some`, `int`.
    pub lang: String,
    pub module: String,
    pub namespace: Namespace,
    /// The entity's name; a module's own, for an item that is a module.
    pub name: String,
}

/// The names a lang item is among.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Namespace {
    Value,
    /// Types, classes, services, errors and modules.
    Type,
    Constructor,
}

/// Classes whose instances for records and tuples the compiler owns: the
/// checker derives them structurally, and a backend's runtime derives them.
pub const STRUCTURAL: [Lang; 4] = [Lang::Eq, Lang::Ord, Lang::Hash, Lang::Show];

macro_rules! lang_items {
    ($($item:ident = $name:literal,)* $(; $($checked:ident = $checked_name:literal,)*)?) => {
        /// A lang item, spelled in snake case after `@lang`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum Lang {
            $($item,)*
            $($($checked,)*)?
        }

        impl Lang {
            /// Roles that cross the portable IR boundary.
            pub const BACKEND: &[Lang] = &[$(Lang::$item,)*];
            pub const ALL: &[Lang] = &[$(Lang::$item,)* $($(Lang::$checked,)*)?];
            const NAMES: &[&str] = &[$($name,)* $($($checked_name,)*)?];

            pub fn name(self) -> &'static str {
                Self::NAMES[self as usize]
            }

            pub fn from_name(name: &str) -> Option<Lang> {
                Self::NAMES
                    .iter()
                    .position(|&candidate| candidate == name)
                    .map(|index| Self::ALL[index])
            }
        }
    };
}

lang_items! {
    // the module whose names every module sees unqualified
    Prelude = "prelude",
    // types
    Unit = "unit",
    Never = "never",
    Bool = "bool",
    Int = "int",
    Float = "float",
    BigInt = "bigint",
    Int8 = "int8",
    Int16 = "int16",
    Int64 = "int64",
    UInt8 = "uint8",
    UInt16 = "uint16",
    UInt32 = "uint32",
    UInt64 = "uint64",
    Float32 = "float32",
    String = "string",
    Bytes = "bytes",
    Unknown = "unknown",
    JsValue = "js_value",
    List = "list",
    Seq = "seq",
    Ref = "ref",
    LocalStorage = "local_storage",
    Redacted = "redacted",
    Schema = "schema",
    Url = "url",
    Form = "form",
    PureCodec = "pure_codec",
    Eff = "eff",
    Lazy = "lazy",
    // a function without captures, which a host may take as a plain pointer
    FuncRef = "func_ref",
    Layer = "layer",
    Codec = "codec",
    Errors = "errors",
    Ui = "ui",
    ServiceTag = "service_tag",
    Scope = "scope",
    // what may suspend, which the runtime's scheduler handles at the root
    Async = "async",
    Setup = "setup",
    AtomRead = "atom_read",
    // what `ui` and atoms are made of, which their checks name
    Atom = "atom",
    AtomWritable = "atom_writable",
    AtomBrowser = "atom_browser",
    AtomFamily = "atom_family",
    ReactivityAtom = "reactivity_atom",
    ReactivityWritable = "reactivity_writable",
    AtomWrite = "atom_write",
    AtomRegistry = "atom_registry",
    UiView = "ui_view",
    UiHandler = "ui_handler",
    UiComponent = "ui_component",
    Action = "action",
    View = "view",
    EventExhaust = "event_exhaust",
    EventLatest = "event_latest",
    EventQueue = "event_queue",
    EventConcurrent = "event_concurrent",
    ActionQueue = "action_queue",
    ActionConcurrent = "action_concurrent",
    Serializable = "serializable",
    SerializableFamily = "serializable_family",
    SerializableTask = "serializable_task",
    SerializableResult = "serializable_result",
    ServiceImpl = "service_impl",
    Option = "option",
    Result = "result",
    Exit = "exit",
    Failure = "failure",
    Json = "json",
    SchemaError = "schema_error",
    AppError = "app_error",
    // constructors
    None = "none",
    Some = "some",
    Err = "err",
    Ok = "ok",
    // classes
    Eq = "eq",
    Ord = "ord",
    Hash = "hash",
    Show = "show",
    Iterable = "iterable",
    Awaitable = "awaitable",
    Stream = "stream",
    Numeric = "numeric",
    Integer = "integer",
    Floating = "floating",
    // the classes the compiler solves for records, and their types
    Label = "label",
    Field = "field",
    HasField = "has_field",
    Lacks = "lacks",
    Remove = "remove",
    Project = "project",
    UnionDisjoint = "union_disjoint",
    Overlay = "overlay",
    MapFields = "map_fields",
    Labels = "labels",
    PathParams = "path_params",
    // what scopes and fibers own
    Owner = "owner",
    Outlives = "outlives",
    Provided = "provided",
    NoControl = "no_control",
    Detached = "detached",
    // the module of the built-in instances
    Instances = "instances",
    // class methods that syntax stands for
    Map2 = "map2",
    FlatMap = "flat_map",
    AwaitMethod = "await_method",
    Nothing = "nothing",
    Iter = "iter",
    ShowMethod = "show_method",
    DisplayMethod = "display_method",
    Add = "add",
    Sub = "sub",
    Mul = "mul",
    Div = "div",
    Rem = "rem",
    Pow = "pow",
    Negate = "negate",
    FromInt = "from_int",
    FromFloat = "from_float",
    Lt = "lt",
    Le = "le",
    Gt = "gt",
    Ge = "ge",
    // functions that syntax stands for or the optimizer knows
    FromResult = "from_result",
    LazyMake = "lazy_make",
    AwaitEff = "await_eff",
    LazyMakeLocal = "lazy_make_local",
    LazyForce = "lazy_force",
    LazyDone = "lazy_done",
    LazyRead = "lazy_read",
    Fail = "fail",
    LayerRun = "layer_run",
    ScopeRun = "scope_run",
    ScopeCurrent = "scope_current",
    Pure = "pure",
    OptionBind = "option_bind",
    ResultBind = "result_bind",
    OrdLt = "ord_lt",
    OrdLe = "ord_le",
    OrdGt = "ord_gt",
    OrdGe = "ord_ge",
    SeqFrom = "seq_from",
    SeqRange = "seq_range",
    SeqRangeTo = "seq_range_to",
    SeqMap = "seq_map",
    SeqFilter = "seq_filter",
    SeqFlatMap = "seq_flat_map",
    SeqTake = "seq_take",
    SeqToList = "seq_to_list",
    // `std`'s own `Seq.to_list`, which fusion takes in as it does the
    // language's `seq_to_list`
    SeqCollect = "seq_collect",
    ListMap = "list_map",
    ListFilter = "list_filter",
    RecordLabel = "record_label",
    WireCodec = "wire_codec",
    CodecJson = "codec_json",
    // what a server fn needs and serves as, which E009 and E011 name
    Server = "server",
    ServerFunction = "server_function",
    ServerGuarded = "server_guarded",
    // the live page, which a view's render does not reach
    UiDocument = "ui_document",
    FloatInfinity = "float_infinity",
    FloatNan = "float_nan",
    LayerMerge = "layer_merge",
    // the class the compiler gives every enum an instance of
    Enum = "enum",
    // the evidence of two types being one, which a GADT branch assumes
    TypeEq = "type_eq",
    CallSite = "call_site",
    // the class `deriving Generic` gives an instance of, and its representation
    Generic = "generic",
    GenericSum = "generic_sum",
    GenericCon = "generic_con",
    GenericField = "generic_field",
    TodoAt = "todo_at",
    EchoAt = "echo_at",
    AssertAt = "assert_at",
    ;
    OwnedStorage = "owned_storage",
    BorrowOwned = "borrow_owned",
    BorrowRead = "borrow_read",
    Queue = "queue",
    Dup = "dup",
    Discard = "discard",
    Once = "once",
    HasMutableField = "has_mutable_field",
    HasAtomicField = "has_atomic_field",
    AllFields = "all_fields",
    // The result-producing type-level operations on structural records.
    RowTruth = "row_truth",
    RowYes = "row_yes",
    RowNo = "row_no",
    RowFieldType = "row_field_type",
    RowNone = "row_none",
    RowSome = "row_some",
    RowKeys = "row_keys",
    RowNil = "row_nil",
    RowCons = "row_cons",
    RowLabels = "row_labels",
    RowLookup = "row_lookup",
    RowHasKey = "row_has_key",
    RowMapTypes = "row_map_types",
    RowFilterKeys = "row_filter_keys",
    RowRenameKeys = "row_rename_keys",
    RowOverlay = "row_overlay",
    SymbolAppend = "symbol_append",
    SymbolUncons = "symbol_uncons",
    SymbolCons = "symbol_cons",
    SymbolUpper = "symbol_upper",
    SymbolLower = "symbol_lower",
    SymbolCodePoint = "symbol_code_point",
    SymbolSlice = "symbol_slice",
    SymbolSplit = "symbol_split",
    ServicesHasName = "services_has_name",
    ErrorsHasName = "errors_has_name",
    // the function a lint offers for `fun x -> x`
    Identity = "identity",
}
