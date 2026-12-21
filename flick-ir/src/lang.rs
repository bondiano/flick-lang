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
    /// The official package that provides the role, as [`Lang::package`]
    /// names it; none for a role of the language.
    pub package: Option<String>,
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
    ($($item:ident = $name:literal $(in $package:literal)?,)*
     $(; $($checked:ident = $checked_name:literal $(in $checked_package:literal)?,)*)?) => {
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
            const PACKAGES: &[Option<&str>] = &[
                $(lang_items!(@package $($package)?),)*
                $($(lang_items!(@package $($checked_package)?),)*)?
            ];

            pub fn name(self) -> &'static str {
                Self::NAMES[self as usize]
            }

            /// The official package that alone declares the role, or none
            /// for a role of the language, which the language's own modules
            /// always declare.
            pub fn package(self) -> Option<&'static str> {
                Self::PACKAGES[self as usize]
            }

            pub fn from_name(name: &str) -> Option<Lang> {
                Self::NAMES
                    .iter()
                    .position(|&candidate| candidate == name)
                    .map(|index| Self::ALL[index])
            }
        }
    };
    (@package) => {
        None
    };
    (@package $package:literal) => {
        Some($package)
    };
}

// A role is the language's, or `in` the official package that provides it:
// a typing, derive, lowering or block rule of that package, which is a
// diagnostic where a program uses it without the package, or an optimization
// that leaves ordinary code without it.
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
    // a representation, but `std` declares the type as long as its module
    // has the functions
    Bytes = "bytes" in "std",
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
    AtomRead = "atom_read" in "ui",
    // what `ui` and atoms are made of, which their checks name
    Atom = "atom" in "ui",
    AtomWritable = "atom_writable" in "ui",
    AtomBrowser = "atom_browser" in "ui",
    AtomFamily = "atom_family" in "ui",
    ReactivityAtom = "reactivity_atom" in "ui",
    ReactivityWritable = "reactivity_writable" in "ui",
    AtomWrite = "atom_write" in "ui",
    AtomRegistry = "atom_registry" in "ui",
    UiView = "ui_view" in "ui",
    UiHandler = "ui_handler" in "ui",
    UiComponent = "ui_component" in "ui",
    Action = "action" in "ui",
    View = "view" in "ui",
    EventExhaust = "event_exhaust" in "ui",
    EventLatest = "event_latest" in "ui",
    EventQueue = "event_queue" in "ui",
    EventConcurrent = "event_concurrent" in "ui",
    ActionQueue = "action_queue" in "ui",
    ActionConcurrent = "action_concurrent" in "ui",
    Serializable = "serializable" in "ui",
    SerializableFamily = "serializable_family" in "ui",
    SerializableTask = "serializable_task" in "ui",
    SerializableResult = "serializable_result" in "ui",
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
    Stream = "stream" in "stream",
    Numeric = "numeric",
    Integer = "integer",
    Floating = "floating",
    // the classes the compiler solves for records, and their types
    Field = "field",
    HasField = "has_field",
    Lacks = "lacks",
    Remove = "remove",
    Project = "project",
    UnionDisjoint = "union_disjoint",
    Overlay = "overlay",
    MapFields = "map_fields",
    Labels = "labels",
    PathParams = "path_params" in "http",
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
    OptionBind = "option_bind" in "std",
    ResultBind = "result_bind" in "std",
    OrdLt = "ord_lt",
    OrdLe = "ord_le",
    OrdGt = "ord_gt",
    OrdGe = "ord_ge",
    SeqFrom = "seq_from",
    SeqRange = "seq_range",
    SeqRangeTo = "seq_range_to",
    SeqMap = "seq_map" in "std",
    SeqFilter = "seq_filter" in "std",
    SeqFlatMap = "seq_flat_map" in "std",
    SeqTake = "seq_take" in "std",
    SeqToList = "seq_to_list",
    // `std`'s own `Seq.to_list`, which fusion takes in as it does the
    // language's `seq_to_list`
    SeqCollect = "seq_collect" in "std",
    ListMap = "list_map" in "std",
    ListFilter = "list_filter" in "std",
    ListRange = "list_range" in "std",
    ListFilterMap = "list_filter_map" in "std",
    ListTake = "list_take" in "std",
    ListFoldLeft = "list_fold_left" in "std",
    ListLength = "list_length" in "std",
    ListSum = "list_sum" in "std",
    ListAll = "list_all" in "std",
    ListAny = "list_any" in "std",
    ListCountBy = "list_count_by" in "std",
    ListGet = "list_get" in "std",
    ListZip = "list_zip" in "std",
    ListZipWith = "list_zip_with" in "std",
    RecordLabel = "record_label",
    WireCodec = "wire_codec" in "http",
    CodecJson = "codec_json" in "std",
    // what a server fn needs and serves as, which E009 and E011 name
    Server = "server" in "rpc",
    ServerFunction = "server_function" in "rpc",
    ServerGuarded = "server_guarded" in "rpc",
    // the live page, which a view's render does not reach
    UiDocument = "ui_document" in "ui",
    FloatInfinity = "float_infinity" in "std",
    FloatNan = "float_nan" in "std",
    LayerMerge = "layer_merge",
    // the class the compiler gives every enum an instance of
    Enum = "enum",
    // the evidence of two types being one, which a GADT branch assumes
    TypeEq = "type_eq",
    CallSite = "call_site",
    // the class `deriving Generic` gives an instance of, and its representation
    Generic = "generic" in "std",
    GenericSum = "generic_sum" in "std",
    GenericCon = "generic_con" in "std",
    GenericField = "generic_field" in "std",
    TodoAt = "todo_at",
    EchoAt = "echo_at",
    AssertAt = "assert_at",
    ;
    AllocEffect = "alloc_effect",
    StateEffect = "state_effect",
    IoEffect = "io_effect",
    ServiceImplIn = "service_impl_in",
    LayerSucceed = "layer_succeed",
    OwnedStorage = "owned_storage",
    BorrowOwned = "borrow_owned",
    BorrowRead = "borrow_read",
    BorrowLease = "borrow_lease" in "std",
    // A reservation of `Static`: allowed only as the whole body of a top-level `let`.
    StaticArea = "static_area" in "std",
    StaticTable = "static_table" in "std",
    Queue = "queue" in "std",
    Dup = "dup",
    Discard = "discard",
    Send = "send",
    Share = "share",
    DeepImmutable = "deep_immutable",
    Once = "once",
    HasMutableField = "has_mutable_field",
    HasAtomicField = "has_atomic_field",
    AllFields = "all_fields",
    DefaultClass = "default_class",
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
    Identity = "identity" in "std",
    // The standard conversion classes and their dictionary operations.
    Into = "convert_into" in "std",
    IntoMethod = "into_method" in "std",
    IntoIdentity = "into_identity" in "std",
    From = "convert_from" in "std",
    FromValue = "from_value" in "std",
    TryInto = "try_into" in "std",
    // Tight indexing (`xs[i]`, `map[k]`) and checked mutable index writes (`arr[i] = v`).
    Index = "index",
    IndexGet = "index_get",
    IndexMut = "index_mut",
    IndexSet = "index_set",
    IndexReadSlot = "index_read_slot",
    ListItemAt = "list_item_at",
    LocalArray = "local_array",
    IndexError = "index_error",
    LocalArrayGet = "local_array_get",
    LocalArrayGetOption = "local_array_get_option",
    LocalArraySet = "local_array_set",
}
