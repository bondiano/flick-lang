#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum BuiltinCheckMode {
    #[default]
    Full,
    InterfaceOnly,
    LoweringDefaultJs,
    /// Full type-checking of a candidate safe-fix rewrite without recursing
    /// into fix probing, lints, or typing output.
    FixProbe,
}

/// An operator whose operand type is checked once inference settles it.
#[derive(Debug, Clone)]
struct Operator {
    ty: Type,
    span: Span,
    op: &'static str,
    domain: Domain,
    /// The class constraints in scope where it is written.
    givens: Vec<Type>,
}

/// An `==` or `!=` operator whose operand type decides identity comparison,
/// `Eq` dictionary dispatch, or structural runtime equality once inference
/// settles it.
#[derive(Debug, Clone)]
struct EqualityOp {
    ty: Type,
    span: Span,
    op: &'static str,
    /// The class constraints and GADT equalities in scope where it is written,
    /// paired with each assumption's dictionary parameter name at that point.
    givens: Vec<(Type, String)>,
    /// Local module dictionaries visible where it is written.
    local: Vec<(Type, classes::Dict)>,
}

/// The operand types an operator accepts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Domain {
    /// The numeric types: arithmetic.
    Numeric,
    /// The numeric types and `String`: comparisons.
    Ordered,
    /// `String` and any list: `++`.
    Concat,
}

impl Domain {
    /// The built-in types it accepts; `List` means any list. An operand
    /// type nothing determined becomes the first.
    fn names(self) -> Vec<Lang> {
        let numeric = Num::ALL.into_iter().map(Num::lang);
        match self {
            Domain::Numeric => numeric.collect(),
            Domain::Ordered => numeric.chain([Lang::String]).collect(),
            Domain::Concat => vec![Lang::String, Lang::List],
        }
    }

    fn allows(self, head: &Type) -> bool {
        self.names().into_iter().any(|item| head.is_lang(item))
    }
}

/// A number literal, whose type is any numeric type, a `Float` one when it
/// has a fraction: the one inference settles, else `Int` or `Float`.
#[derive(Debug, Clone)]
struct NumLiteral {
    ty: Type,
    span: Span,
    /// The integer it spells; `None` when the digits do not fit 128 bits
    /// or it has a fraction.
    value: Option<i128>,
    fractional: bool,
    /// A literal pattern, which a type variable cannot match.
    pattern: bool,
    /// The class constraints in scope where it is written.
    givens: Vec<Type>,
}

#[expect(clippy::struct_excessive_bools, reason = "one per option of a check")]
struct Checker<'a> {
    static_witnesses: &'a [Interface],
    #[cfg(not(target_arch = "wasm32"))]
    module_file: Option<ModuleFileLookup<'a>>,
    file: FileId,
    text: &'a str,
    /// Where generated code starts in `text`.
    generated: u32,
    /// Plugin expansion mapping generated spans back to their user-source origins.
    expansion: Option<&'a Expansion>,
    /// The classes the module marks `@derive`.
    derived: Vec<Derived>,
    env: Env<'a>,
    store: Store,
    kinds: KindStore,
    diagnostics: Vec<Diagnostic>,
    cx: ItemCx,
    /// The sign of each parameter of the declared types met so far.
    signs: variance::Signs,
    /// The sign of each parameter of the classes met so far.
    class_signs: variance::Signs,
    /// The modules the blocks around the expression open, innermost last,
    /// each as the file names it: a name one of them exports is that one,
    /// before the names of the file. With each, the type of a child, if its
    /// block names one.
    opened: Vec<open_blocks::Opened>,
    /// Capitalized type members visible only while checking a `type module` body.
    contract_types: Vec<(String, Type, kinds::Kind)>,
    /// Lexically opened `Module Sig` values, innermost first on lookup.
    opened_modules: Vec<module_contract::Opened>,
    witness_counter: u64,
    indices: type_let::State,
    annotation_contexts: Vec<Vec<ty::LexicalScope>>,
    named_witnesses: module_contract::NamedWitnesses,
    sites: Vec<effects::Site>,
    literals: Vec<NumLiteral>,
    signatures: Vec<bindings::PendingSignature>,
    /// `==` and `!=` with the type of their operands, the operator, and the
    /// assumptions in scope where they were written.
    equalities: Vec<EqualityOp>,
    gadt: gadt::branch::State,
    /// While a pattern of a `match` is checked, the rows it added an error
    /// to, each by the variable that stands for the rest of it.
    error_rows: Option<Vec<Type>>,
    /// The aliases unification and subsumption are unfolding: one met again
    /// inside its own unfolding is compared by its arguments.
    unfolding: Vec<regions::AliasKey>,
    /// The types of `do` blocks and of their expression statements, by
    /// range, for the lints of `sugar_lints`.
    sugar: Vec<(typing::Range, Type)>,
    recs: Vec<Rec>,
    /// The runtime steps of the signed value being checked, against the
    /// service rows its signature quantifies.
    row_steps: passes::RowSteps,
    top: toplevel::TopLevel<'a>,
    options: Options<'a>,
    classes: classes::State,
    typing: Typing,
    /// The predicate of each refined type of the module, by type name.
    predicates: HashMap<String, &'a Node>,
    /// The invariants of the module's types and what must be proved of them.
    proofs: proofs::Proofs<'a>,
    /// The tree of the module being checked: a fix that depends on what is
    /// around a node finds the node from here.
    root: Option<&'a Node>,
    /// The types marked `@cell`, by module: this module's own, and those the
    /// interfaces it knows declare or pass on.
    cells: HashMap<String, Vec<String>>,
    /// The types marked `@label`: the module, the type and its kind, this
    /// module's first. A handful, so a list.
    labels: Vec<(String, String, String)>,
    /// The services marked `@owner`, each as a row spells it, `Module.Name`:
    /// this module's first.
    owners: Vec<String>,
    /// The services marked `@sync` or `@sync reader`: this module's own and
    /// those from known interfaces.
    sync_services: Vec<lang::Sync>,
    /// The applications of a watched name, whose types settle once the
    /// module is solved.
    calls: Vec<facts::PendingCall>,
    /// The fields of the record literals around the value being checked,
    /// outermost first: where a nested record's field is missing.
    field_path: Vec<String>,
    /// The `FuncRef`s whose dictionaries are checked once the module is solved.
    func_refs: Vec<func_ref::FuncRefSite>,
    /// The type of the first parameter of a function inferred where it is
    /// applied (`.email user`, `(fun r -> r.id) p`): its argument, checked
    /// first, gave it. The function opened next takes it.
    given_param: Option<Type>,
    /// While the function of a pipeline (`users |> List.map .town`) is an
    /// application being inferred, the accessors among its arguments whose
    /// type the pipeline's argument gives: each by its index, with the
    /// parameter type to check it against once the pipeline has applied it.
    piped_late: Option<Vec<(usize, Type)>>,
    /// Each `_` written in a type, and the variable that stands for it.
    holes: Vec<(Span, Type, bool)>,
    /// Whether the type being converted may have holes.
    hole_ok: bool,
    /// The kind variables in scope: the parameters of a `kind` declaration,
    /// or what a kind signature quantifies.
    kind_vars: Vec<String>,
    /// How many calls of type-level functions the type being converted is
    /// an argument of: an argument waits until its call selects it.
    let_args: u32,
    /// Whether the module is a built-in one, written with the code the
    /// shape lints suggest against.
    builtin: bool,
    /// The effects of this module with a `control` operation, known before any
    /// type is converted: a row may name one declared further down.
    control_effects: HashSet<String>,
    /// Pending argument kinds for storage capability constraints (`Send`,
    /// `Share`, `DeepImmutable`), validated once the surrounding signature
    /// finishes kind inference (`#2363`, `#1281`).
    capability_arg_kinds: Vec<(lang::Lang, kinds::Kind, Span, String)>,
    /// Capture-row variables constrained by `Send` or `Share` in the enclosing
    /// signature (`#1281`): qualifiers mentioning them do not admit `Elem::Owner`.
    send_capture_vars: Vec<String>,
    /// Skip building interned IR types when lowering will not run.
    #[cfg_attr(target_arch = "wasm32", expect(dead_code))]
    skip_ir_types: bool,
    logic_types: bool,
    mode: BuiltinCheckMode,
}
