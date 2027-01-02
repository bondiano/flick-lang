// The state of checking one top-level item, included in `types/mod.rs`.

/// What checking one declaration keeps of its own: a declaration that
/// another names before its turn is checked from inside that one, and
/// starts with none of this.
#[derive(Default)]
#[allow(clippy::struct_excessive_bools)]
struct ItemCx {
    mutation: mutation::Frames,
    locals: Vec<Local>,
    /// Outer constructor of an immutable local, keyed by its binding site.
    variants: HashMap<u32, patterns::Pat>,
    /// Active expression-hole parameters: `(hole_range, index_in_locals)`.
    hole_locals: Vec<(Range, usize)>,
    /// Enclosing `AppExpr` ranges of active expression-hole lambdas.
    hole_apps: Vec<Range>,
    tyvars: Vec<TyVar>,
    /// Whether the expression being inferred runs a runtime call at this
    /// stage; lambdas and `task` bodies are deferred and do not count.
    runtime: bool,
    /// `(services, errors)` rows performed during the current binding's RHS,
    /// used after settling rows to check T3 value restriction (`FLICK-T013`).
    performed: Vec<(Type, Type)>,
    /// The stage being checked: what its runtime calls may need.
    stage: effects::Stage,
    /// Row constraints of the declaration being checked.
    subrows: Vec<effects::SubRow>,
    /// Re-entrancy guard for `grow_row_meta` called from `unify_row_types`.
    growing_row_meta: bool,
    /// Open row tails added when widening a closed row that fixed a type
    /// variable under subsumption, closed to empty when settled.
    widened_rows: Vec<Type>,
    /// `widened_from_pure` IDs unified with a non-widened runtime arrow or
    /// backed by a lambda whose body executed runtime operations.
    forced_runtime: Vec<u32>,
    /// Pairs of `widened_from_pure` IDs unified with each other; forcing one
    /// to runtime forces the other.
    widened_links: Vec<(u32, u32)>,
    operators: Vec<Operator>,
    regions: regions::State,
    /// The closures whose holds were reported last, with what each captures:
    /// a missing capability of a captured environment names it.
    closures: Vec<(Span, regions::Held)>,
    /// A name was taken on trust: a class constraint left open has no type
    /// to choose an instance by, and no error of its own.
    trusted: bool,
    /// The proof being checked, where its rules are names.
    proof: Option<Range>,
    /// That proof as a lemma of itself: its name, and its type at the types
    /// of its statement.
    own_proof: Option<(String, Type)>,
    /// The parameters of the class whose law is being checked: applied,
    /// each is a type the instance of a bundle fills in.
    law: Vec<u32>,
    /// Locals applied before their type was known.
    assumed_pure: Vec<assumed_pure::Assumption>,
    /// Where the parameters of each local function without a signature are
    /// bound, by where the function is bound; `None` for a pattern.
    local_params: HashMap<u32, Vec<Option<u32>>>,
    /// The argument being checked meets this parameter: where it is bound
    /// and its type.
    parameter: Option<(u32, Type)>,
    /// The variables an operator kept from being generalized, each with
    /// that operation and its operator.
    kept_operands: Vec<(u32, Span, &'static str)>,
    /// The operand of an `await` being typed is a name: a `let lazy` may be
    /// read there.
    awaiting: bool,
    /// What the path to the expression being checked establishes.
    facts: Vec<proofs::Fact>,
    /// The facts around each body that runs apart, set aside.
    held_facts: Vec<Vec<proofs::Fact>>,
    /// Control-flow reachability and loop exit targets for refinement proofs.
    proof_flow: proofs::Flow,
    /// Nesting depth inside postfix `catch` arms, where `resume` is never bound.
    catch_arm: u32,
    /// Type-level equalities that wait for an unknown.
    index: type_let::Obligations,
    /// Path-sensitive ownership checking state for this item.
    ownership: ownership::State,
    /// Active erased-witness admission context (`#1665`).
    erased: erased::ErasedCx,
    /// The typing table entries that name a local-state region once the
    /// declaration's constraints settle.
    region_names: Vec<(Range, local_storage::RegionName)>,
    /// The names the local schemes of the declaration give regions of
    /// local state.
    region_binders: Vec<String>,
}
