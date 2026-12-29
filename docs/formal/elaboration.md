# λFlick: elaboration

This document describes the elaboration of the surface language into the core of `core.md`. Classes and instances become dictionary passing. `do`, `for`, `?`, direct calls and `let mut` variables become core forms. Divergences from the spec, the checker and the code generator, and how each is resolved, are in §5.

References are as in `core.md`. Checker paths are relative to `flick-core/src/types/`, IR lowering paths to `flick-core/src/ir/`, JS generator paths to `backends/js/src/codegen/` and Go paths to `flick-core/src/codegen/go/`. The probes of §5 were built with `flick build` and run on Node (`--emit js`) and as a Go executable (`--emit go`).

## 0. Scope

Elaborated here:

- classes with one or several parameters, superclasses, functional dependencies, default methods and their default signatures;
- instances with a context, and `deriving`;
- constraints in signatures, in annotations and in higher-rank parameters;
- `do` with `<-`, `and`, an `if` guard and `let`;
- `for … yield`, `[for …]`, `for … do`;
- postfix `?`;
- lazy `Option` fallback `orelse`;
- postfix `catch`;
- eager `result { … }` blocks;
- direct calls;
- `let mut` variables and assignment;
- `let ... else` block-remainder pattern bindings;
- scope-owned `defer { … }` and `errdefer { … }` cleanup statements;
- `CallSite`, the place of a use, which the checker gives.

| Not covered | Where | How the model accounts for it |
| - | - | - |
| Solving the `Record` row primitives (`HasField`, `Lacks`, `Remove`, `Project`, `UnionDisjoint`, `Map`, `Labels`) | `classes/prims.rs` | Rule (Prim) of §2.3 is a black box: it yields a `Dict::Primitive` with the labels the operation needs at run time |
| Solving `Record.AllFields p r` | `classes/prims.rs`, `ir/lower/all_fields.rs` | A closed shape elaborates to an ordinary instance with one premise `p t` per field. A given supplies the instance in an open-row definition. The reference checker verifies the generated method for a universally quantified predicate and field types. `Formal/RecordFields.lean` checks the visit given those dictionaries in the selected order. |
| Captures and regions in dictionaries | `regions.md` | A dictionary is built from top-level values and has no captures of its own (`regions.md` §0) |
| Sets of services and errors: `...`, `-` and aliases of a row | `types/convert/sets.rs` | Expanded when a type is converted, before the stage described here: the model sees plain rows |
| Record sugar, field accessors `.a.b`, optional field paths `.a.?b` (`match`es on `Option`, no form of their own: Lean is unaffected), operators, `\|>`, `<\|`, `>>`, `<<`, expression holes `f a _ c`, sections `(+ 10)` and `(_2 - _1)`, `sql` and `ui` blocks | `core.md` §1.4 | Elaborated before the stage described here, or as constants of Γ₀ |
| Optimizations: `opt/specialize.rs`, `opt/fold.rs`, `js/expr.rs` `direct_method`, `opt/fuse.rs` | hypothesis G2 of `core.md` | They rely on coherence (T6(b)): they replace a dictionary with a known instance or with a call of its method. For a call of a function at known instances and a copy of the function for them, contextual equivalence is proved: `Flick.Equiv.specialize`, `Flick.Equiv.specialize_method` (`Formal/Equiv/Specialize.lean`) |
| Checking order, messages, the solver budget as a number | — | The budget enters the model only as a failure: exhausting it is the error `FLICK-C009`, not a solution |

### 0.1 Elaboration target: λFlick⁺

The core of `core.md` has `∀` at the head of a scheme, and a parameter of type `∀ᾱ. τ` (§2.3 there). A dictionary needs more:

- a method with its own variables (`map : ∀a b. (a → b) → f a → f b`) is a record field with a `∀`-type;
- a higher-rank parameter (`(∀a. a → a) → Int`, with a constraint `(∀a. Show a ⇒ a → String) → String`) is an arrow whose parameter has a `∀`-type.

The elaboration target is **λFlick⁺**: the core of `core.md` with the regions and captures of `regions.md`, in which `∀ᾱ. τ` is allowed as the type of a dictionary record field and as the type of an arrow parameter. Type abstraction and application are implicit, as in the core: `Λᾱ` and `[τ̄]` are not written, and rules (Var) and (Let-Sig) apply to fields and parameters. The quantifier still ranges over monotypes only (predicativity). [This is a requirement on the mechanization](#dictionaries-need-polymorphic-fields-and-higher-rank-parameters).

Elaboration preserves qualifiers ([captures in the elaboration](#t6a-without-captures-does-not-carry-over-to-the-core-with-regions)): a source arrow carries a qualifier, schemes also bind capture variables, and typing is by use, as in `regions.md`: (App) of a runtime arrow `a →R⟨r;ε⟩^q b` asks the row `r` to keep `q` live (`Stage.Keeps`: a variable of the index of a named element, as `Scope s`, or a capture row written in the row, as `Live q`), and (Lam) and (Let-Sig-Dict) ask nothing of what a closure holds. `Ty.Shown` is what a translated value of a type reaches, without the rows of the stages of its arrows. A dictionary `D_C ᾱ` is a nominal record type that reaches nothing: `⌈D_C τ̄⌉ = ∅`. This holds because a dictionary is built from top-level values and dictionary variables (§0), and the dictionary record rule requires the record to hold nothing.

## 1. Surface

### 1.1 Classes and instances

```text
cls  ::= class (Q̄ ⇒)? C ᾱ (| fd̄)? = (m : σ)* (let m = e)*
fd   ::= i₁ … iₖ → j₁ … jₗ                positions of class parameters
inst ::= instance (Q̄ ⇒)? C τ̄ = (let m = e)*
       | type T ᾱ = … deriving C̄
Q    ::= C τ̄                              constraint
σ    ::= ∀ᾱ. Q̄ ⇒ τ                         scheme
```

Take a class `C ᾱ` with superclasses `S₁ ῡ₁, …, Sₖ ῡₖ` and a method `m : ∀β̄. Q̄ ⇒ τ`. The method itself gets the scheme `∀ᾱ β̄. (C ᾱ, Q̄) ⇒ τ`:

- the class constraint comes first;
- the class parameters come before the method's own variables.

Checker:

- syntax: `syntax/parser/decl.rs` `class_decl`, `fundep`, `instance_decl`, `context`, `deriving`;
- class: `decls.rs` `members` (method scheme), `declare_methods`, `fundep` (names → positions, `env.rs` `Fundep`), `Form::Class`;
- superclass cycles: `classes/declare.rs` `declare_classes` (`FLICK-C008`);
- instance: `classes/declare.rs` `instance_head` (canonical head, aliases expanded), `admit`; methods: `instances.rs` `instance_methods`, `method_type`, `compare_method`;
- an extra constraint in a method signature is `FLICK-C010`, a missing method is `FLICK-C011`;
- `deriving`: `classes/derive.rs` `derive`. The head `C (T ᾱ)` is not canonicalized, the context is `C α` for every parameter of kind `Type`, the field dictionaries come from `derived_fields`.

### 1.2 Conversions before elaboration

The optional conversion roles in `std` identify the classes by declaration
identity. A class with the same spelling in another package has no special
rules. `TryInto a b e | a b -> e` uses the ordinary functional dependency
rules. A failed conversion is a value of `Result e b`.

Normalize a declaration `P ⇒ From B A` by adding `P ⇒ Into A B` with a
method projecting `from_value` from the original dictionary applied to the
same premises. The generated head is explicit-only and exported. K1′ checks
it alongside direct instances, including across imports. Reversing the
arguments preserves size and variable counts, so the same premises satisfy
K5. No rule takes an equal-sized `From` premise during search, and there is
no converse rule.

For `Into A B` with definitionally equal endpoints, select the standard
identity dictionary value before ordinary instance search. This step tests
equality without unification. A free destination stays free. Reject a direct
or generated identity head (`FLICK-C003`). More general declarations such as
`Into a b ⇒ Into (Box a) (Box b)` continue to serve distinct endpoints.
Identity adds no overlapping universal head to 𝓘ₚ. A polymorphic method
taking a dictionary receives the evidence selected at its call site.

An `@implicit` class has two parameters and exactly one pure method `a -> b`.
A marked instance either has two distinct ground head arguments and no
context, or has shape `C a b ⇒ C (F a) (F b)` for distinct variables and
one unary nominal constructor. For a mismatch of settled ground nominal
types, match both endpoints. The only possible premise is determined by
those endpoints and removes one constructor from each. Solve it by ordinary
entailment, which can use unmarked instances. Insert the method with its
dictionary iff exactly one candidate succeeds. An ordinary successful
check takes precedence. There is no search for intermediate types.

The model receives explicit method applications and dictionary values.
T6 applies to ordinary entailment under its premises after normalization.
It does not prove these choices in the Rust front end. No new target term
or Prelude scheme is needed. The interpreter implements the existing
`intParse` foreign operation to execute the checked decimal example.

### 1.3 Sugar

```text
e ::= … | do { s̄ } | for { c̄ } yield e | [for { c̄ } yield e] | for { c̄ } do e | e?
      | e₁ orelse e₂ | e catch (| p (when g)? -> h)+ | result { s̄ }
s ::= p <- e | p₁ <- e₁ and … and pₙ <- eₙ | let p = e | let p = e₁ else e₂ | if e | e
c ::= p <- e | if e | let p = e
```

The last statement of a `do` or `result` block is an expression; `let p = e₁ else e₂` is permitted only in an ordinary statement block (not directly in `do`, `for` clauses, or module declarations). Checker: `bindings.rs`, `do_notation.rs`, `applicative_do.rs`, `comprehension.rs`, `question.rs`, `binary.rs` (`orelse`), `handlers.rs`. Syntax: `reference/syntax.md` "`do`", "`for`", `?`, `orelse`, `catch`, `result`, `reference/bindings.md` "`let ... else`".

An expression hole `f a₁ … _ … aₙ` in direct argument position of an application desugars to the ordinary lambda `fun h -> f a₁ … h … aₙ` (with `h` at the hole span; nested applications desugar independently). Checker: `calls.rs` `apply_hole`; IR lowering: `ir/lower/expr.rs` `app_hole` emits `ExprKind::Lambda`. Because `flick-model` translates from the checked IR, it sees an ordinary core λ; no new core term, typing rule, evaluation rule, Prelude scheme or Lean proof obligation is introduced.

A section desugars the same way, into the `fun` it spells (§1.4).

For a clause function the arguments are fresh locals. One argument is the subject of an ordered match. For two or more, the subject is their tuple in argument order, constructed inside the last lambda stage. A written tuple pattern in a single column still matches one argument. The checker verifies pure guards and coverage before lowering. The reference model evaluates the resulting ordinary function application and match using the existing core rules. The Lean calculus and its preservation statements use the same terms. The compiler expansion and its evaluation trace are exercised by `tests/run/codegen/clause_functions.fl`.

A statement `use p₁ … pₙ <- e` of an ordinary block and the statements s̄ after it are `e (fun p₁ … pₙ -> s̄)`, and `use <- e; s̄` is `e (fun () -> s̄)`; the parser keeps s̄ in the `use` statement's own block. Checker and IR lowering read the statement as that application (`flick-syntax` `sugar.rs` `use_application`), so the model and Lean, which see the checked IR, meet an ordinary application of a λ and gain no obligation.

### 1.4 Sections

A section is the function its body spells with holes for parameters. An operator section `(op)`,
`(op e)` or `(e op)` is `fun a b -> a op b`, `fun a -> a op e` or `fun a -> e op a`, with `e`
evaluated inside the body. An expression section is parentheses or a tuple owning `_` or
`_1 … _n` (`flick-syntax` `parser/sections.rs`): `fun h₁ … hₙ -> body`, with each `_i` a use of
`hᵢ` and `_` a use of `h₁`. The parser decides ownership (`Owner`, `barrier`, `claim`, `close`):
the innermost parentheses or tuple own a hole; a `fun`, a clause function, a `let`, `task`,
`lazy`, `scope`, `provide` or plugin block is a barrier that owns none of the holes around it; a
direct application argument `_` belongs to its application; `_` mixed with `_n`, two `_`, a gap
in the indices or a bare hole is `FLICK-S024`. The checker types a section with the
`function_typed` of an explicit `fun` (`types/sections.rs`), and lowering emits that λ
(`ir/lower/sections.rs`), so flick-model and Lean meet an ordinary λ.

`Formal/Elab/Sections.lean` states the elaboration on de Bruijn terms, where two functions that
differ only in the names of their parameters are one term. `HExp` is a body with the holes of
one owner: a nested section (`sec`) owns its own, and a barrier or a term without holes is
`plain`. `elabSec n b = lams n (b.fill n 0)`, and `fill n d` reads the body under `d` binders of
its own (the fields of a `match` arm):

| Guarantee | Statement |
| - | - |
| `_i` is the `i`-th parameter from the outside; a repeated index is one binder, different indices different binders | `fill_hole`, `fill_hole_inj` |
| arity is the largest index of a well-formed section | `HExp.WellFormed.arity` |
| a variable of the scope around moves past the parameters, one the body binds stays: nothing is captured | `fill_var` |
| a parameter is referred to only by a hole of its own owner | `fill_free` |
| a nested section and a barrier refer to no parameter of the section around them | `fill_sec_free`, `fill_plain_free`, `free_rename_skip` |
| a section is typed as its `fun`, every arrow pure but the last, which has the stage of the body, with any qualifier | `elab_section`, `elab_lams_at` |
| making a section runs nothing: it elaborates to a λ, whose body holds its operands, effects, errors and captures | `elab_section_lam` |
| `(op)`, `(op e)` and `(e op)` are `λa b. a op b`, `λx. x op e` and `λx. e op x` | `bareSec_eq`, `rightSec_eq`, `leftSec_eq` |

Generalization, service, error and capture rows, stages and ownership follow from these: the
section is the λ of its `fun`, and T6a/T6b and the region rules apply to it as to any `fun`.
The parser's ownership rules and the checker's use of `function_typed` are implementation-only;
they are covered by `tests/check/fail/syntax/sections.fl` (S024), `opt/section_tests.rs` (each
section builds to its explicit function) and `tests/check/fail/types/section_owners.fl` (a
section refused as its `fun`: `?` in a pure body, a region of a `scope` held past it). On the
model, `flick-model/tests/model/section_forms.rs` checks that each form translates to the λ of
its `fun` up to the names of the parameters, and `tests/run/codegen/sections.fl` and
`codegen/section_owners.fl` run a deferred effect, a repeated parameter, nested owners, a barrier
and operator operands on the model and both runtimes.

### 1.5 Canonical rewrites

`FLICK-T097` (`types/lints/canonical.rs`) writes a function in a shorter form only when the form
costs strictly less: fewer tokens, or as many and an earlier family. `flick fmt` and
`flick check --fix` repeat the rewrites until none applies (`fmt/canonical.rs`).
`Formal/Elab/Canonical.lean` states what that relies on:

| Guarantee | Statement |
| - | - |
| the cost order is well-founded, so no chain of rewrites is infinite | `Cost.wf`, `Rewriting.wf` |
| the repeated rewriting ends in a form no rewrite applies to, which a second run keeps | `Rewriting.settle_normal`, `Rewriting.settle_idem`, `Rewriting.settle_none` |
| what each rewrite keeps, the whole rewriting keeps | `Rewriting.settle_equiv` |
| a desugaring witness (a section, an accessor, an application hole) is the term of the function it replaces | `Witness.desugars` |
| a reference or a partial application needs a callee and arguments that are values | `Witness.Safe` |
| a witness whose argument is a call is rejected: the function is made without running it, the form runs it when made | `unsafe_rejected`, `unsafe_runs_early` |
| a safe reference or partial application whose callee is a variable or a value of the core is contextually equivalent to its function: typed programs around them end with the same literals | `Flick.Equiv.eta` (`Formal/Equiv/Eta.lean`) |
| a reference to a top-level function, whose body is a value, is contextually equivalent to its function | `Flick.Equiv.eta_glob` (`Formal/Equiv/EtaGlob.lean`) |
| a partial application `g a` of a top-level function `λ y. λ x. b` to a value is contextually equivalent to its function | `Flick.Equiv.eta_glob_app` (`Formal/Equiv/EtaGlob.lean`) |
| an unapplied method `proj d l` of an instance without premises, whose field is a value, is contextually equivalent to its function | `Flick.Equiv.eta_meth` (`Formal/Equiv/EtaMeth.lean`) |
| an unapplied method `proj (glob i d₁ … dₖ) l` of an instance with premises, nested contexts included, is contextually equivalent to its function when the arguments are instance dictionaries and the field is a value | `Flick.Equiv.eta_meth_inst` (`Formal/Equiv/EtaInst.lean`) |
| a method `proj (proj D s) l` reached through a superclass slot is contextually equivalent to its function when `D` is a closed dictionary term of instance and structural globals, whose slots are such terms over their premises and whose method is a value; a slot is stepped to its record inside the record that holds it before it is projected | `Flick.Equiv.eta_meth_super`, `Flick.Equiv.eta_meth_dict` (`Formal/Equiv/EtaSuper.lean`) |
| a program ends with the same literals as its copy whose references to a global read the value its body gives, when the body runs purely to a value: module initialization, which binds each top-level declaration once (§2.6 of `core.md`), agrees with unfolding `glob g` at every reference | `Flick.Equiv.Ends.init` (`Formal/Equiv/Init.lean`) |
| a reference to a top-level value whose body is no value but runs purely to one, `let render = pipeline` with `pipeline = compose show double`, is contextually equivalent to its function | `Flick.Equiv.eta_glob_init` (`Formal/Equiv/Init.lean`) |
| an unapplied method of an instance without premises whose field is no value but runs purely to one, as for `let show = render_with defaults` in the instance, is contextually equivalent to its function | `Flick.Equiv.eta_meth_init` (`Formal/Equiv/EtaInit.lean`) |

A method of a superclass reached through a dictionary parameter, `let same = eq` under `Ord a`,
is `proj (proj δ (N.slot k)) l` with `δ` bound by the declaration. In the core this open form is
not contextually equivalent to its expansion: a context may bind `δ` to any record of its type,
and a field is typed at the pure stage, which allows a recursive call. In
`(λ δ. □) (drec Ord {slot_Eq = loop ()})` the expansion is made at once while the projections run
forever. The checker binds the parameter only to the dictionaries of closed derivations, and
`eta_meth_super` covers each of them. A primitive dictionary whose global is no record is not
covered either. Nor is a global body or a method field that runs forever: in the core the expansion
is made at once while naming the global or projecting the method runs it, so the two are not
contextually equivalent. A program whose module initialization ends has run each of them to a
value.

Choosing a rewrite and checking its preconditions is implementation-only: the families and costs
of `canonical.rs`, `made_by_nothing` and `retyped` of `canonical/forwarding.rs`, the identity form,
and `Fix::current`, which refuses a fix written against an older text. They are covered by
`plugins_tests/short_functions.rs` (a function whose argument runs at another time keeps its
form; each fix carries its rule, safety and costs), `plugins_tests/short_function_families.rs`
(each family fixed once and kept where a binding, an owner or a stage would change), the tests of
`fmt/canonical.rs` (a fixed point, and a loop that does not settle) and
`flick/tests/cli/fmt_command.rs` (a second run changes nothing).

## 2. Dictionaries

### 2.1 Dictionary types

Every class `C ᾱ` with superclasses `S₁, …, Sₖ` (either plain `Sᵢ ῡᵢ` or quantified `∀β̄ᵢ. P̄ᵢ ⇒ Hᵢ`) and methods `mⱼ : ∀β̄ⱼ. Q̄ⱼ ⇒ τⱼ` (their own schemes, without `C ᾱ`) corresponds to a λFlick⁺ record type:

```text
D_C ᾱ = { $slot₁ : ⟦S₁⟧, …, $slotₖ : ⟦Sₖ⟧,  m₁ : ⟦∀β̄₁. Q̄₁ ⇒ τ₁⟧, …, mₙ : ⟦∀β̄ₙ. Q̄ₙ ⇒ τₙ⟧ }

⟦S ῡ⟧                = D_{S ῡ}
⟦∀β̄. P₁, …, Pₗ ⇒ H⟧  = ∀β̄. D_{P₁} →P … →P D_{Pₗ} →P D_H
⟦∀β̄. Q₁, …, Qₗ ⇒ τ⟧  = ∀β̄. D_{Q₁} →P … →P D_{Qₗ} →P ⟦τ⟧
⟦τ⟧                  — the same elaboration inside τ (higher-rank parameters)
D_{C τ̄}              = D_C ᾱ [ᾱ := τ̄]
```

Quantified constraints are admitted in class superclasses (`ClassDecl` and `type module` classes), `instance` contexts, function or method signatures, and GADT constructor contexts ([held dictionaries](#24-expressions)). A premise may itself be quantified once, `∀ᾱ. (∀β̄. Q̄ ⇒ S), P̄ ⇒ H`, when `Q̄` and `S` are plain constraints (rank 2); a quantified premise inside such a premise is rejected (`FLICK-T116`). A `forall` nested in the head, `∀ᾱ. P̄ ⇒ ∀β̄. Q̄ ⇒ H`, is rejected (`FLICK-T002`); its safe fix writes the flat form `∀ᾱβ̄. P̄, Q̄ ⇒ H` when moving `β̄` outward captures no name. A quantified constraint head `H` must be a concrete class application: an abstract predicate or other type-variable head is rejected (`FLICK-T002`, see below), and a row primitive, `Outlives`, `Provided`, `TypeEq` or other compiler-owned class is `FLICK-C012`. The head must satisfy Paterson termination (`FLICK-C007`; a rank-2 premise counts the size and free variables of its own head `S`), and in a class superclass it participates in acyclicity (`FLICK-C008`, using the head class `H`).

Abstract predicate heads, `∀ᾱ. P̄ ⇒ p τ` with `p : κ -> Constraint` a variable, stay rejected by design. The solver matches a wanted against a quantified given by its head class first: a variable head could serve a wanted of every class, so the overlap of givens with instances and with each other (`FLICK-T115`, `FLICK-C003`) could not be decided where the constraint is written. Paterson termination (`FLICK-C007`), superclass acyclicity (`FLICK-C008`) and the sealed-class check (`FLICK-C012`) all inspect the head class and would have to be repeated at every instantiation of `p`, where a compiler-owned class such as `Sendable` could be substituted for it. The dictionary layout `D_H` and its superclass slots are not known for a variable head, and the formal calculus (`QSpec`, `QPath`) indexes quantified evidence by a concrete class. Admitting them would need a constraint-kinded instantiation check, which no program in the corpus asks for. In dictionary records, `$slotᵢ` is named by the head class of `Sᵢ` (`super_slot`).

The reference checker represents the dictionary type of an abstract predicate
`p : Type -> Constraint` at field type `t` as the application `p t`.
When `p` is instantiated with a partially applied class `C τ̄`, the saturated
application is the ordinary dictionary type `D_C τ̄ t`. This lets the checker
verify that each field visitor receives a dictionary for the type of that field.

When translating a scheme with a given `Record.Lacks key r`, the reference
checker reduces `Row.Lookup key r` to `Row.None` and `Row.HasKey key r` to
`Row.No`. The same fact applies to a different visible prefix of the same
open tail if both prefixes omit the key. The reduction takes place in the
scope of the given and adds no term to λFlick⁺.

For a constrained `let` scheme, the dictionary arrows carry the qualifier `q`, which is what the right-hand side holds: `⟦∀ᾱ. Q̄ ⇒ τ⟧_q = ∀ᾱ. D_{Q₁} →P^q … →P^q ⟦τ⟧` ([dictionary arrows carry the qualifier](#the-dictionary-function-of-let-sig-dict-holds-what-the-right-hand-side-holds)). For methods, constants of Γ₀ and instances, `q = ∅`.

`$slotᵢ` is the name of the superclass `Sᵢ`. If a class has two superclasses with the same name, the position is appended to the name (`classes/mod.rs` `super_slot`, [slots distinguished by position](#superclass-slots-named-by-the-bare-class-name)). The constraint `Fiber.Outlives` passes no dictionary and vanishes under `⟦·⟧` (`typing.rs` `passes_dictionary`): the region checker solves it.

At run time a dictionary is an object:

- methods are its fields;
- superclasses and default methods are lazy fields (a getter `get $S()` in JS, `d.Lazy("$S", …)` in Go).

For a superclass, laziness is invisible to the model: the field is a pure value, and the recursion of instance dictionaries through superclasses is finite because the superclass graph is acyclic. A default takes the dictionary it belongs to, `I δ̄`, so the model keeps its field lazy as well: a getter `λ$get. default_C_m (I δ̄) d̄ₖ` whose body runs where the field is read, so a value default stays a value (`flick-model` `translate/mod.rs` `instance`, `check/dicts.rs` `dictionary`). Code generator: `js/items.rs` `instance`, `go/items.rs` `instance`.

### 2.2 Judgments

```text
Γ; Δ ⊢ e : τ ! φ ⇝ e'      e has type τ and effect φ; e' is its elaboration into λFlick⁺
Δ ⊩ Q ⇝ d                    constraint Q follows from the givens Δ and the instances; d is the dictionary
Δ ::= · | Δ, δ : Q            givens with dictionary variables
```

`d` is a dictionary term:

```text
d ::= δ | d.$slot | λδ̄. d | d d̄ | I d̄ | struct_C^τ d̄ | prim_Q ℓ̄
```

- `λδ̄. d` (`Dict::Lambda`) builds a quantified constraint dictionary (superclass slot or quantified argument) by abstracting over its dictionary-passing premises;
- `d d̄` (`Dict::Apply`) instantiates and applies a quantified constraint dictionary (projected superclass slot or quantified given parameter) to solved premise dictionaries;
- `I` is an instance dictionary (a top-level value of the instance's module, a function of the context dictionaries);
- `struct_C^τ` is the dictionary of a record or tuple `τ` built by the compiler (`$rt.structural`). The runtime erases the type and takes the labels from the value; the term needs it for elaboration into the typed core ([dictionary terms carry their type](#the-structural-dictionary-term-carries-its-type));
- `prim_Q ℓ̄` is a row primitive with labels, or `CallSite ℓ` at the place `ℓ` of a use, rule (Site) below.

These are exactly the cases of `Dict` (`flick-ir/src/dict.rs`): `Given`, `Super`, `Lambda`, `Apply`, `Instance`, `Structural`, `Primitive`, and `Site`, the `prim_{CallSite ℓ} ℓ̄` of (Site). `Dict::Error` stands in for a constraint that has already been reported and does not occur in the elaboration of an accepted program.

Elaboration `⟦Γ⟧`: `x : σ` becomes `x : ⟦σ⟧`, and every given `δ : Q` becomes a variable `δ : D_Q`.

### 2.3 Constraint entailment

Closure of the givens under superclasses (`classes/solve.rs` `closure`):

```text
δ : Q ∈ Δ                     δ : Q ∈ Δ*     Q = C τ̄    Sᵢ ῡᵢ is the i-th superclass of C ᾱ
──────────  (Δ-Given)        ─────────────────────────────────────────────────── (Δ-Super)
δ : Q ∈ Δ*                    δ.$slotᵢ : Sᵢ ῡᵢ[ᾱ := τ̄] ∈ Δ*
```

If one constraint is reachable by two paths, the checker keeps the first: inner givens before outer ones, and within a given its superclasses in order (`closure` skips a repeat by type). Which path is taken does not matter, by Lemma 6.1 (§4).

Quantified constraints — whether given directly in a signature or instance context or projected from a class superclass — expand into a second closure set `Δ_Q*` of quantified givens `∀β̄. P̄ ⇒ H` together with their transitive superclasses (for example, `MonadTrans t` with `∀m. Monad m ⇒ Monad (t m)` also contributes `∀m. Monad m ⇒ Applicative (t m)` via `Apply`/`Super` steps and `∀m. Monad m ⇒ Functor (t m)`). Each entry in `Δ_Q*` separates its **logical obligation** (`QuantObligation`: capture-avoiding head-first α-normalization avoiding all free variables — including row/capture atoms and nested `forall` shadowing — with canonically sorted premise multiset preserving binder kinds, ownership, unused binders, and duplicate premise multiplicity) from its **executable evidence key** (`(base, steps, premise_perm)`) and **coherence trust** (`Coherent` vs. `Explicit` for `Dict::Value`/`Dict::Opened`). Reordered premises (`∀a. (P a, Q a) ⇒ R (t a)` vs. `∀b. (Q b, P b) ⇒ R (t b)`) share one `QuantObligation` while remapping every `QuantStep::Apply` index through the inverse premise permutation so runtime calls preserve the callee's declared slot ABI order. In `Δ_Q*`, identical `(obligation, evidence_key)` entries always deduplicate; distinct paths for the same `QuantObligation` collapse **only** when every participating path is `Coherent` (justified by `qdiamond_equiv` under `QCoherent`); distinct `Explicit` paths (or an `Explicit` path alongside a `Coherent` given) are never merged and continue expanding transitive superclasses so conflicts reject deterministically with `FLICK-C003` in every traversal or `unpack` order. When solving a query `Q`:

- atomic givens `Δ*` still take precedence;
- wanted quantified queries `∀β̄. P̄ ⇒ H` are discharged by entering a nested skolem scope for `β̄`, binding fresh premise dictionaries `δ̄ : P̄` into the extended closure, solving `H`, and wrapping the result in `Dict::Lambda` (permuting arguments when the matched assumption's slot ABI differs from `P̄`, and eta-contracting `λδ̄. d δ̄` to `d` when arguments match `δ̄` in order and `d` does not capture `δ̄`);
- otherwise both `Δ_Q*` and global/structural instances are matched against `Q` (context-keyed in `ScopedCache` by canonical obligation, remapped `steps`, `premise_perm`, `EvidenceTrust`, and evidence-leaf identity);
- **direct-vs-derived subsumption & strict overlap rejection**: when every matching quantified given is `Coherent` and a single direct quantified given (no superclass projection steps) matches alongside derived superclass projections whose instantiated premises entail the direct given's premises (for example, direct `∀a. Eq a ⇒ Eq (f a)` alongside `Eq (f a)` projected from `∀a. Ord a ⇒ Ord (f a)`), the direct given subsumes the derived projections; otherwise, if two or more distinct quantified givens match `Q` (including distinct `Explicit` paths with the same logical obligation), or a quantified given overlaps a matching global or structural instance, elaboration fails with `FLICK-C003` rather than choosing arbitrarily; when unresolved metavariables leave a quantified given (or an atomic given that would take precedence) potentially matching (`Unknown`), structural and instance resolution both defer (`Stuck`) rather than committing a dictionary early, rechecking upon refinement (`FLICK-C003` on confirmed overlap, `FLICK-C002` if left unresolved);
- when verifying an instance `I`'s own superclasses (`classes/record.rs`), `I` is excluded from candidate instances and each quantified superclass `∀β̄. P̄ ⇒ H` is checked by the same skolemize-and-lambda rule; a post-pass rejects mutual instance superclass cycles (`FLICK-C008`).

Entailment rules, in the order `entail_one` tries them:

```text
d : Q ∈ Δ*
────────── (Given)
Δ ⊩ Q ⇝ d

Q = C τ̄    C is a Record row primitive    prims(Q) = ℓ̄
─────────────────────────────────────────────────── (Prim)
Δ ⊩ Q ⇝ prim_Q ℓ̄

C ∈ {Eq, Ord, Hash, Show}    τ is a record or tuple with fields τ₁ … τₙ    Δ ⊩ C τᵢ ⇝ dᵢ
───────────────────────────────────────────────────────────────────────────────── (Struct)
Δ ⊩ C τ ⇝ struct_C^τ d̄

instance Q̄' ⇒ C τ̄' ∈ 𝓘    C τ̄' [β̄ := ῡ] serves C τ̄    Δ ⊩ Q'ᵢ[β̄ := ῡ] ⇝ dᵢ  for each i
──────────────────────────────────────────────────────────────────────────────────────── (Inst)
Δ ⊩ C τ̄ ⇝ I d̄
```

Here `C H̄` serves `C τ̄` (`Cn.Serves` in Lean, `regions.md` §2.2.1) when parameter `j` satisfies `Hⱼ ≤ τⱼ` for `+`, `τⱼ ≤ Hⱼ` with `⌈Hⱼ⌉ ⊆ ⌈τⱼ⌉` for `−`, and `τⱼ ≡ Hⱼ` for `inv` and `bi`. When all parameters of `C` are invariant, this coincides with exact head matching `τ̄ = τ̄'[β̄ := ῡ]`. The checker implements this B1 rule in `classes/variance_match.rs` and `classes/solve.rs`.

Checker:

- `entail`: a budget of steps and depth (`Limits`, by default 100 000 and 256; `FLICK-C009`);
- (Given): `entail_one` over `givens` (`variance_match.rs` `given_serves` in the variance direction). A cache comes first: a solved constraint without variables is taken from it. Only dictionaries built without givens enter the cache (`Dict::assumes`, [the cache excludes them](#the-solver-cache-stored-dictionaries-built-from-givens)). The cache therefore yields the same dictionary as (Inst);
- (Prim): `classes/prims.rs` `primitive`;
- (Struct): `structural_quant_conflict` followed by `structural_instance`, deferring with `Stuck` when a quantified constraint returns `Unknown` (or when an `Unknown` atomic given could still take precedence over a confirmed overlap), and rejecting confirmed overlap with `FLICK-C003`;
- (Inst): `by_instance`, checking every visible head with `variance_match.rs` `match_head_variance` (while functional-dependency coherence and improvement `analyze_fundeps` / `apply_fd_improvements` stay strictly equality-based on `matching.rs` `match_type_for_vars` and `match_rigid_eq`). Matching binds only the instance's or quantified rule's variables. Confirmed FD disagreements across quantified givens and/or global instances fail with `FLICK-C003` before committing any match or refinement; if any candidate returns `Unknown` (including a potentially conflicting candidate on determining FD arguments) the constraint is deferred; otherwise a unique `Yes` commits and `by_context` / `by_quant_premises` solves its context;
- 𝓘 is the set of instances the module sees: the built-in ones, those of every module it depends on, and its own (`env.rs` `instances`).

`CallSite` reads as `CallSite ς`, with an unwritten variable ς for the place. A given of the caller fixes ς, by (Given); without one the checker defaults ς to the literal ℓ of the use, as it defaults a numeric literal, and solves `CallSite ℓ` by (Prim):

```text
no δ : CallSite ς ∈ Δ*    ℓ = (Module:line of the use, Module.name of its definition)
───────────────────────────────────────────────────────────────────── (Site)
Δ ⊩ CallSite ℓ ⇝ prim_{CallSite ℓ} ℓ̄
```

Checker: `classes/call_site.rs` `call_site`, from `solve_classes` before `entail`. Each use has its own ℓ, so the solution never enters the cache; inside the context of an instance or a default signature there is no use, and `CallSite` is only a given there (`FLICK-C001` otherwise).

Functional dependencies refine types, not dictionaries:

```text
fd = ī → j̄ of class C    all candidates matching τ̄ on ī (strictly by equality) agree on σⱼ for j ∈ j̄    no Unknown potentially conflicting candidate on ī
─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────── (Improve)
τⱼ := σⱼ  for j ∈ j̄ (transactionally), then entail C τ̄ again (commit on Solved/Stuck; roll back on Missing/Conflict/Budget)
```

Checker: `improve_by_atomic_givens` before (Prim)/(Struct)/(Inst) checks all matching atomic givens across all functional dependencies of `C` (rejecting conflicting atomic FDs with `FLICK-C003` without mutating metavariables); inside `by_instance`, `analyze_fundeps` collects all equality-matching determining heads across quantified givens (`Δ_Q*`) and global instances (`𝓘`) together across all functional dependencies of `C`, collapses subsumed direct-vs-derived quantified projections, rejects any within-FD or cross-FD disagreement (including unbound FD-only premise variables) with `FLICK-C003` on both open and explicitly refined goals, defers (`Stuck`) when an `Unknown` candidate (atomic, quantified, or global) could conflict on the determining arguments, and `apply_fd_improvements` runs uniquely justified refinements inside a single transactional `inference_trial` (using `fresh_of(&binder.kind)` for FD-only premise variables) that rolls back on unification failure or `Missing`/`Conflict`/`Budget`. Every refinement spends budget.

Reference model: `flick-model/src/elab/fundep.rs` mirrors the same equality-based atomic/quantified/global FD coherence, `Unknown` deferral, and transactional metavariable rollback independently of `flick-core`.

Failures: `Missing` → `FLICK-C001`, `Stuck` at the end of a definition → `FLICK-C002`, `Conflict` → `FLICK-C003`, `Budget` → `FLICK-C009` (`classes/report.rs` `report_classes`).

### 2.4 Expressions

The core rules (`core.md` §2.3) carry over with the same `φ` and a structural elaboration. Three places change: the use of a name, a signature, and checking against a `∀` with constraints.

```text
x : ∀ᾱ. Q₁ … Qₗ ⇒ τ ∈ Γ      τ̄ monotypes      Δ ⊩ Qᵢ[ᾱ := τ̄] ⇝ dᵢ
────────────────────────────────────────────────────────────── (Var-Dict)
Γ; Δ ⊢ x : τ[ᾱ := τ̄] ! P ⇝ x d₁ … dₗ

m is a method of class C with scheme ∀ᾱ β̄. (C ᾱ, Q̄) ⇒ τ      Δ ⊩ C τ̄ ⇝ d₀      Δ ⊩ Qᵢ[…] ⇝ dᵢ
──────────────────────────────────────────────────────────────────────────── (Method)
Γ; Δ ⊢ m : τ[ᾱ β̄ := τ̄ ῡ] ! P ⇝ d₀.m d₁ … dₗ
```

A scheme may also have value bounds `αᵢ^{≤D}` (`regions.md` §2.1). Then (Var-Dict), (Method) and a constant of Γ₀ also ask (Inst) of `regions.md` §2.3 at the instance: what `τᵢ` shows is within what `D[ᾱ := τ̄]` shows. Lean: `Scheme.bd` and `Bounds.Hold` in `Elab.var`, `Elab.meth` and `Elab.const` (`formal/Formal/Elab/Source.lean`). (∀I-Var) and (Var) at a binder take a scheme without bounds, as the core's `Typ.allVar` takes one without facts.

A variable lent as a lease (`regions.md` §2.1: `x : Lease t τ`, the parameter of `ScopedRef.use`'s callback) is used at the type `τ` of its value by reading the lease:

```text
x : Lease t τ ∈ Γ      Γ; Δ ⊢ g x : τ ! φ ⇝ e'      g the reader of leases
──────────────────────────────────────────────────── (Lease)
Γ; Δ ⊢ x : τ ! φ ⇝ e'
```

The reader `g` is a constant of Γ₀ at `∀t a. Lease t a →R⟨Live t⟩ a`, the core's `leaseGet`, so `x` is read only where `t` is live. Lean: `Elab.lease`, `Prog.lease` (`formal/Formal/Elab/Source.lean`); T6(a) covers it as it covers the application it elaborates to, and `CoreT6a.lean` has `use (λx. x)` typed in the core.

Checker:

- `unify.rs` `instantiate` wants (`want`) every constraint of the scheme at the use site;
- `solve_classes` solves them at the end of the definition group;
- `typing.rs` `record_dict` records the dictionaries by site and order.

IR: `ir/lower/expr.rs` `name`. For `Ref::Method` the first dictionary is `ExprKind::Method { dict, name }` (a projection), the rest are `Dicts(e, d̄)` (`with_dicts`).

```text
σ = ∀ᾱ. Q₁ … Qₗ ⇒ τ₁    ᾱ ∩ ftv(Γ) = ∅    δ̄ fresh
Γ, ᾱ; Δ, δ₁ : Q₁, …, δₗ : Qₗ ⊢ e₁ : τ₁ ! φ₁ ⇝ e₁'
ᾱ ≠ ∅  or  l > 0   ⇒   φ₁ = P
Γ, x : σ; Δ ⊢ e₂ : τ ! φ₂ ⇝ e₂'
─────────────────────────────────────────────────────────────── (Let-Sig-Dict)
Γ; Δ ⊢ let x : σ = e₁ in e₂ : τ ! φ₁ ⊔ φ₂ ⇝ let x : ⟦σ⟧ = λδ₁ … δₗ. e₁' in e₂'
```

The premise `l > 0 ⇒ φ₁ = P` is needed because elaboration turns the right-hand side into a function of dictionaries. The runtime steps of the right-hand side would then run at every use of `x` rather than once. The checker enforces it for every constraint that passes a dictionary, not only when `ᾱ ≠ ∅` ([constrained signature over a runtime right-hand side](#a-constrained-signature-over-a-runtime-right-hand-side)).

Checker:

- (Let-Sig-Dict): `bindings.rs` `check_signed` → `skolemize`, `record_givens`; `generalize.rs` `polymorphic_runtime` (`FLICK-T013`);
- a higher-rank parameter and an annotation with `∀` take the same branch, `infer.rs` `check_value`.

IR:

- top level: `ItemKind::Value { dicts }` (`ir/lower/mod.rs` `givens`);
- a local signature: `Stmt::Fun { dicts }`;
- a higher-rank argument: `ExprKind::Abstract(dicts, e)`.

A constructor whose declaration has constraints carries their dictionaries, first, and a branch on it binds them as givens. The branch on a constructor of a GADT is elaborated under the most general unifier `θ` of what it builds with the matched type ([`core.md` (Branch-GADT)](core.md#24-patterns-and-exhaustiveness)):

```text
K : ∀ᾱ. Q₁ … Qₘ ⇒ τ₁ →P … →P τₙ →P T ρ̄      τ̄ monotypes      Δ ⊩ Qᵢ[ᾱ := τ̄] ⇝ dᵢ
──────────────────────────────────────────────────────────────── (Con-Dict)
Γ; Δ ⊢ K : (τ₁ →P … →P τₙ →P T ρ̄)[ᾱ := τ̄] ! P ⇝ K d₁ … dₘ

Γ; Δ ⊢ e : T ῡ ! φ ⇝ e'      θ the most general unifier of T ρ̄ and T ῡ
Γθ, y₁ : τ₁θ, …, yₙ : τₙθ; δ₁ : Q₁θ, …, δₘ : Qₘθ, Δθ ⊢ b : τθ ! φθ ⇝ b'
Γ; Δ ⊢ r : τ ! φ ⇝ r'
──────────────────────────────────────────────────────────────── (Case-Dict)
Γ; Δ ⊢ match e with K y₁ … yₙ → b | _ → r : τ ! φ ⇝ match e' with K δ₁ … δₘ y₁ … yₙ → b' | _ → r'
```

A match with more branches nests (Case-Dict) on the same value. With no unifier the branch is dropped. Under an arrow the unifier compares the rows and the captures as they are, as the checker does.

A constraint `Qᵢ` of a constructor may be quantified, `∀β̄. P̄ ⇒ H`. (Con-Dict) then solves it as a quantified wanted: `β̄` rigid, `P̄` assumed beside `Δ`, so `dᵢ` is a dictionary function `Λβ̄. λδ̄_P. d_H` (`Dict::Lambda`) built from the instances and givens at the construction. (Case-Dict) adds `δᵢ : Qᵢθ` to the branch as a quantified given, applied to the dictionaries of `P̄` where a wanted matches `H`. Evidence the value holds was built where the branch cannot see, so it is never merged with another path to the same wanted, including through the quantified superclasses of a held plain constraint: when a held path and an assumption or instance both serve one wanted, the checker reports `FLICK-T115` rather than choosing (`solve/canon/mod.rs` `evidence_trust`, `is_held`). Held atomic givens keep innermost-wins shadowing. The model elaborates the same way (`flick-model` `elab/quantified.rs`, `elab/quantified_check.rs`), and Lean proves the coherence of held and rank-2 evidence in [§4.3](#43-held-and-rank-2-quantified-constraints).

Checker: `types/gadt/refine.rs`, `types/gadt/branch.rs`; the dictionaries of the value are `Dict::Field`. IR: `ir/lower/pattern.rs` binds them after the fields. Lean: `Elab.con`, `Elab.caseK`, `Elab.caseKDead` (`formal/Formal/Elab/Source.lean`), `Unify`, `Clash` (`Elab/Unify.lean`).

A binding without a signature gets no constraints: the variables of unsolved constraints stay monomorphic (`generalize.rs` `generalize`; [unsigned bindings get no class constraints](core.md#class-constraints-and-generalization)).

**Names of givens.** In the implementation `δ` is the constraint as `show` prints it:

- `record_givens` records strings;
- `Dict::Given` stores a string;
- the code generator looks a dictionary up by string, from the nearest given outwards (`js/mod.rs` `dict`, `go/items.rs` `dict`, `opt/specialize.rs` `resolve`).

The model requires `δ̄` to be fresh. For strings this means that the givens in scope print differently. `skolemize` numbers a rigid variable if its name is already taken by a given that passes a dictionary (`unify.rs` `unshadowed`, [distinct names for givens](#givens-looked-up-by-string-confused-same-named-variables)).

### 2.5 Instances and default methods

```text
instance Q̄ ⇒ C τ̄ = let m₁ = e₁ … let mₙ = eₙ,      β̄ = ftv(τ̄)
Γ, β̄; δ̄ : Q̄ ⊢ eⱼ : ⟦…⟧ ⇝ eⱼ'        against method_type: the scheme of mⱼ with ᾱ := τ̄, without C τ̄
δ̄ : Q̄ ⊩ Sᵢ ῡᵢ[ᾱ := τ̄] ⇝ sᵢ            for each superclass
δ̄ : Q̄ ⊩ Q̄ₖ[ᾱ := τ̄, γ̄ₖ := σ̄ₖ] ⇝ d̄ₖ    for each default taken and some σ̄ₖ, Q̄ₖ the constraints of its default signature
────────────────────────────────────────────────────────────────── (Instance)
I = λδ̄. { $slotᵢ = sᵢ, mⱼ = eⱼ', mₖ = default_C_mₖ (I δ̄) d̄ₖ … }   : ∀β̄. D_{Q̄} →P D_{C τ̄}
```

Checker:

- superclasses: `classes/declare.rs` `check_instances` (`FLICK-C001`);
- methods: `instances.rs` `instance_methods`; the context becomes givens, and the methods are checked against `method_type`;
- the entry in `InstanceInfo`: `record_instance`.

Defaults:

- `class_defaults` checks the body of a default as a function with the given `C ᾱ`, and with those of its default signature when the class body repeats the method's signature with constraints `Q̄ₖ` before it: `default_C_m : ∀ᾱ β̄ γ̄. (C ᾱ, Q̄ₖ) ⇒ τ`, where the method is `∀ᾱ β̄. C ᾱ ⇒ τ` (`class_members.rs`; `Q̄ₖ` mentions no variable of `β̄`, and a method with constraints of its own has no default signature, `FLICK-C010`);
- in the IR it is the value `$default_C_m` (`typing.rs` `default_method`, `ir/lower/mod.rs`), whose first parameter is the class dictionary and the next ones those of `Q̄ₖ`;
- an instance that does not define the method derives `d̄ₖ` under its context (`instances.rs` `default_dictionaries`, `FLICK-C001` on the instance when one does not hold) and refers to the default lazily (`get m(){ return $default_C_m(this, d̄ₖ, …) }`).

`formal/Formal/Elab/Defaults.lean` proves the field typed: `this_ent` derives `I δ̄` from the context, and `T6a_default_instance` gives `default_C_m (I δ̄) d̄ₖ` the method's type at the instance. Since `d̄ₖ` are derivations like any other, T6(b) covers them as it is.

A `deriving` instance is the same (Instance). Lowering writes ordinary IR methods for `Eq`, `Ord`, `Hash` and `Show` from the field dictionaries (`ir/lower/derived.rs`), preserving constructor and field order. Both backends and the reference model compile or translate those methods as ordinary instance methods; an `InstanceInfo.derived` without method bodies retains runtime derivation (`derive::methods` in the model) as a fallback. The Instance rule and its Lean proof obligations are unchanged.

The name `I` is the head as `show` prints it (`Instance.name`; `codegen/names.rs` `instance`). Two heads of one module that print the same would get one name; in that case the head is printed with its modules (`display.rs` `show_qualified`, [module-qualified instance names](#instance-names-were-heads-without-modules)).

## 3. Sugar → core

### 3.1 `do`

Let `⟦·⟧ₘ` be the elaboration of a block in the monad `m`. Dictionaries: `dᴹ : Monad m` under the key of `<-`, `dᴬ : Alternative m` under the key of `if`, `dᴬᵖ : Applicative m` under the key of `and`.

```text
⟦do { e }⟧ₘ                     = e
⟦do { p <- e; s̄ }⟧ₘ             = dᴹ.flat_map (λp. ⟦do { s̄ }⟧ₘ) e
⟦do { e; s̄ }⟧ₘ                  = dᴹ.flat_map (λ_. ⟦do { s̄ }⟧ₘ) e
⟦do { let p = e; s̄ }⟧ₘ          = let p = e in ⟦do { s̄ }⟧ₘ
⟦do { let x : σ = e; s̄ }⟧ₘ      = let x : σ = e in ⟦do { s̄ }⟧ₘ
⟦do { if c; s̄ }⟧ₘ               = if c then ⟦do { s̄ }⟧ₘ else dᴬ.nothing
⟦do { p₁ <- e₁ and … and pₙ <- eₙ; pure e }⟧ₘ
                                = dᴬᵖ.map2 (λ(p₁, …, pₙ₋₁) pₙ. e) (… dᴬᵖ.map2 (λp₁ p₂. (p₁, p₂)) e₁ e₂ …) eₙ
⟦do { p₁ <- e₁ and … and pₙ <- eₙ; s̄ }⟧ₘ
                                = dᴹ.flat_map (λ(p₁, …, pₙ). ⟦do { s̄ }⟧ₘ) (dᴬᵖ.map2 … e₁ … eₙ)
```

- `λp. e` with a pattern is `λx. match x with p → e`.
- A signature before a `let` inside a block is (Let-Sig-Dict) of §2.4 (`do_rest`, branch `Signature` → `local_let`).
- The methods are taken from `Prelude`, whatever the names in scope are bound to (`do_notation.rs` `prelude_method`).
- The `eᵢ` of an `and` group do not see the `pⱼ` of their own group (`applicative_do.rs` `unbound_in_group`).

Checker: `do_notation.rs` `do_expr`, `do_rest`, `do_bind`, keys `bind_key`, `guard_key`; `applicative_do.rs` `do_group`, `and_keys`, `group_key`. IR: `ir/lower/do_notation.rs`, `ir/lower/applicative_do.rs`.

The continuation is an ordinary λ. Hence `?` inside `do` returns from the continuation, not from the function around the block (§3.3). If the continuation returns a type that `?` cannot return, that is `FLICK-T003`.

### 3.2 `for`

```text
⟦[for c̄ yield e]⟧ = toList (G⟦c̄ ; e⟧)          strict: List, computed at once
⟦for c̄ yield e⟧   = G⟦c̄ ; e⟧                    lazy: Seq, computed on traversal
⟦for c̄ do e⟧      = L⟦c̄ ; e⟧                    loop: Unit, run at once

G⟦· ; e⟧              = Seq.singleton e
G⟦p <- s, c̄ ; e⟧      = Seq.flat_map (λx. match x with p → G⟦c̄ ; e⟧ | _ → Seq.empty) (dᴵ.iter s)
G⟦if c, c̄ ; e⟧        = if c then G⟦c̄ ; e⟧ else Seq.empty
G⟦let p = e', c̄ ; e⟧  = let p = e' in G⟦c̄ ; e⟧

L_φ⟦· ; e⟧             = e
L_φ⟦p <- s, c̄ ; e⟧     = Seq.each_φ (λx. match x with p → L_φ⟦c̄ ; e⟧ | _ → ()) (dᴵ.iter s)
L_φ⟦if c, c̄ ; e⟧       = if c then L_φ⟦c̄ ; e⟧ else ()
L_φ⟦let p = e', c̄ ; e⟧ = let p = e' in L_φ⟦c̄ ; e⟧
```

`dᴵ : Iterable f` is the dictionary under the key of `<-`. `L_φ` is the loop at the stage `φ` of the `for … do` expression: `Seq.each_φ : ∀a. (a →φ Unit) →P Seq a →φ Unit` traverses the sequence and runs the body for each element ([the loop rule](#the-loop-rule-l-was-missing)).

The source `s` has type `f a` with `Iterable f`, and the checker rule types it through `iter : f a → Seq a` (`for_clause`). The IR does not call `iter`: the class is closed ([closed `Iterable`](#for-did-not-call-iter-while-iterable-was-open)), its instances are `List` and `Seq`, and for them `iter` is the identity at run time. This is a shortcut by a `≈`-equal dictionary, like the optimizations of §0 ([sources go through `iter`](#g-elaborated-the-for-source-without-iter)). `Seq.*` in the rules are constants of Γ₀ with lazy-sequence semantics: `flat_map`, `singleton`, `empty`, `to_list` and `each_effect` of the language's internal module `Flick.Seq`, which a program without `std` has too ([the constants of `for` were the library's](#the-constants-of-for-were-the-librarys)). The body of a lazy `for` makes only Sync calls (`comprehension.rs`).

Checker: `comprehension.rs` `for_expr`, `for_clause`, `for_loop`. IR: `ir/lower/comprehension.rs`, `Generate { strict, sync }` with nested `Each`/`If`/`Block`/`Yield`; `for … do` has no `Generate`. Code generator: `js/generator.rs`. Fusion of `Seq`/`List` (`opt/fuse.rs`) is an optimization.

### 3.3 `?`

The operand type, stage and nearest function result determine the rule
(`question.rs`, `typing.questions`). A continuation `k` below includes
the remaining computation of that function in evaluation order.

```text
runtime error row:   e?                      ⇝  from_result e
Option:              let y = e? in k         ⇝  match e with None → None | Some y → k
returning Result:    let y = e? in k         ⇝  match e with Err x → Err (f x) | Ok y → k
```

The first rule retains priority for runtime error labels, rows and
unresolved row operands, including inside `result { … }`. It raises the
error as in `core.md` §1.4. The second requires an `Option` return and
lowers to `Unwrap`. In the third rule `e : Result A τ` and the function
returns `Result B υ`. For equal errors, return `Err x` directly, even
without `std`. Otherwise `f : A →P B` is the `from_value` projection of
the dictionary for `From B A`. Resolve it at `?`. Only the failure arm
applies it, once. The success arm binds `y : τ` without a conversion.
Both early returns check the outstanding ownership and capture obligations.

For `(try_into x)?`, the success context may still determine the destination.
Allow the functional dependency of `TryInto` to determine its error first.
Source and target errors need no conversion dictionary when they become
equal. This discharges only the obligation introduced by `?` and gives no
evidence for a standalone `From A A`.

The implementation (`ir/lower/question.rs`) evaluates the operand once,
matches it and uses a lexical `LoopExit` to leave the nearest function's
one-shot `ControlLoop`. A lambda or `do` continuation has its own boundary.
The model executes these existing forms. `Formal/Elab/Conversions.lean`
proves typing and the two arm selections for the core match above. It does
not verify the compiler's construction of the control-flow boundary or the
backend implementations.

### 3.4 Direct calls

Calling an effectful function without `await` (spec/01) rewrites nothing in the model. The core already distinguishes the pure and the runtime arrow, and (App) gives `φ₁ ⊔ φ₂ ⊔ φ`. Elaboration only makes explicit:

- the stage of each application: `App { stage }` from `typing.runtime`, `typing.sync` (`ir/lower/expr.rs`);
- the `≤-Fun` lift: a `Lift` node from `typing.lifts`;
- `task e`, `await e`: `ExprKind::Task`, `Await`;
- a block statement: `let _ : Unit = s in rest` (`core.md` §1.4).

### 3.5 Local mutable variables and control

`let mut x = e` declares a monomorphic variable local to its function. Assignment
checks the RHS against that fixed type and returns `Unit`, without introducing
a runtime effect. Nested functions, tasks, lazy generators and operation arms
cannot capture the variable (`FLICK-G005`). Strict comprehensions cannot assign
external variables (`FLICK-T070`). Region checking uses the current typing-by-use
contract: holding an unused capability is different from using it after its region
ends. A mutable cell does not erase the qualifier of a stored callable.

The reference translation threads values through the core. A block returns its
value and the variables it changes; branches, scopes and handlers return the same
state shape. Reading a variable selects its current version. Assignment evaluates
the RHS first, so a failed RHS leaves that cell unchanged.
Tail-only operation handlers carry the tuple through their protected body and
return callback. Runtime handlers that catch typed errors or can abandon/resume
the body use private core `Ref` cells, then return the cells' values with the
result. This keeps the current state available when a continuation is discarded.
Control and abort handlers carry lexical completion through the protected body,
return callback and resumption, so a resumed exit bypasses the remaining body.
The translation normalizes immutable continuation aliases and known beta
applications, including nonrecursive local functions without dictionary binders,
before assigning that protocol. Dictionary-independent construction
steps and exits remain outside dictionary abstractions; their normal branches
retain the dictionary binders.
The source handler already requires a runtime stage; pure blocks keep the SSA
translation. These are existing typed core operations, with no new typing rules
or proof axioms.

A source loop has a lexical identity in the shared IR (`ControlLoop` and
`LoopExit`). Its model translation uses a recursive function of the state.
An iteration returns either its normal value or an exit (`Result (Option a) t`):
`Err (Some v)` is `break v`, `Err None` is `continue`, and `Ok v` is ordinary
completion. A sequence stops on an exit; scopes return it normally and close
before iteration resumes. Imperative `for` loops and strict comprehensions
adapt any supported `Iterable` source (`List` or `Seq`) into a lazy sequence
via `SeqIter` and pull one element at a time via `SeqNext` under the same
state protocol, preserving order, repeatable traversal, and bounded consumption
of infinite sequences; lazy `for … yield` comprehensions translate to lazy
`Seq` thunks (with sync-stage lifting for reader-bound `@sync` comprehensions).
Each strict iteration keeps its local SSA bindings, while outer assignments
remain a checker error, and any unsupported collection source is rejected as a
translation gap rather than lowered as list recursion.

Within `try`, the model carries typed failure as another `Result` alongside the
state; a source handler receives the store where the failure occurred. The error
and loop completion protocols nest when `try` and loops nest. A pure atomic
expression introduces no artificial error type; runtime calls catch their typed
errors at the call boundary. Evaluation of ordinary operands is ordered and
short-circuited operands remain conditional.

The failure payload is a cold task returning `Never` that only re-raises the
caught error. A shared monomorphic identity gives these tasks a common open
error row, using the core's existing `Eff` subtyping. Dispatch selects a handler
under `try` and runs its task outside that catch; errors from a guard or body
therefore reach the enclosing handler. A false guard passes its updated state
to the next arm. Eliminating `Never` uses its empty constructor set.

Backends lower lexical exits to private completion flags after the shared IR:
normal completion, break and continue guard the remaining operands and statements.
The flags cross compiler-generated scope callbacks as local state, so an exit
closes a scope normally. They are not source variables or part of the reference
model's typed state. JS and Go use the same control lowering.

T7 (`formal/Formal/LetMut.lean`) proves typed elaboration for the original block
fragment: bindings, assignments, scope and two-armed match, and the `let lazy`
forms of §3.6 written with them. `T7_pure` applies T2a,
and `T7_regions` applies T4′ (safety by use). `Formal/LocalControl.lean` states
completion independently: successful assignment commits, failed assignment does
not, error handlers receive the current store, and break/continue skip suffixes.
`iterate_preserves` proves that finite iteration preserves any store invariant
preserved by its body; fuel exhaustion is not a terminating loop. These theorems
do not establish Rust compiler or backend equivalence. The model typechecks and
runs the shared corpus against independently specified output, including local
control and errors (`tests/run/codegen/loops*.fl`).

### 3.6 `let lazy`

`let lazy x = e` is the task `x$run = task (attempt e)`, made once at the
declaration, and a `let mut` of its state, `None` until an `await x` runs the
task and keeps its outcome as `Some (Ok v)` or `Some (Err err)`. `await x`
gives the outcome back with `from_result`; a force after the first only reads
the state. `x = v` of a `let lazy mut` is `Some (Ok v)`.
[`lazy.md`](lazy.md) §4 gives the translation. Its forms are derived rules of
the typing of blocks, so T7 covers them (`formal/Formal/LetMut/Lazy.lean`),
given the Prelude's `Option` and `Result` in the signature (`LzSig`, which
the witness signature has: `Elab.Witness.lzSig`).

### 3.7 Postfix `catch`

Postfix `catch` is typed-error-only source sugar over the existing error-only `try … with` handler (`core.md` §1.4, §2.3, §3.5):

```text
⟦e catch | p₁ [when g₁] -> h₁ … | pₙ [when gₙ] -> hₙ⟧
  = try e with | p₁ [when g₁] -> h₁ … | pₙ [when gₙ] -> hₙ
```

where every arm `pᵢ` is an error pattern (nominal `type error` pattern, wildcard `_`, or catch-all variable). Operation arms (`S.op …`), `return` arms, `Fail.fail …` arms and `resume` are rejected during typechecking (`handlers.rs` `catch_expr`, `FLICK-E007` / `FLICK-T001`).

- **Hygiene and preservation.** No fresh binders are introduced; every pattern binding, guard, recovery body, capture qualifier, `let mut` allowance and Option `?` return boundary (`stage.returns = None`) inherits the exact rules of `try … with`.
- **Evaluation order.** The handler is established before evaluating `e`. On success `e`'s value is returned unchanged without running any guard or recovery. On a typed error, arms are tried in source order; guards and recovery bodies execute outside this handler so their failures (including a failure of the same nominal type) propagate to the enclosing handler rather than re-entering subsequent arms. Defects, interruption and cold `task` values are not caught.
- **Row subtraction.** Service rows are never removed. A nominal error label is removed from `e`'s error row only when a single unguarded arm covers every payload value; partial arms, guarded arms and separate partial arms do not remove the label, open tails are preserved open, and a catch-all variable receives `Errors e_body` for the full error row of `e`.
- **IR, model and Lean impact.** `ir/lower/expr.rs` lowers `CatchExpr` directly to the unchanged `ExprKind::Handle` with `effects = []` and `ret = None`. The reference model (`flick-model`) translates and evaluates that unchanged core `Handle` form, and the Lean 4 core calculus and theorems (`formal/`, T1–T7 and `Formal/LocalControl.lean`) require no new term, typing rule, evaluation rule, Prelude scheme or axiom. As stated in `formal/README.md`, those theorems cover the formal calculus and do not constitute a proof of the Rust compiler or either runtime.

### 3.8 `result { … }`

`result { body }` is an eager runtime typed-error boundary whose canonical
elaboration into the core is an error-catching `Handle` with hygienic binders
and built-in `Result` constructors:

```text
⟦result { body }⟧ = try ⟦body⟧ with | return $result_value -> Ok $result_value | $result_error -> Err $result_error
```

- **Typing and rows.** The body is checked in a runtime stage with the
  enclosing service row `r` and an error row `e`, producing
  `Result (Errors e) a` (with `Errors none = Never` when `body` raises no typed
  errors and `Errors {E} = E` for a single error type). `result { … }` removes
  typed failures `e` from the enclosing stage's error channel while leaving
  service requirements `r` unchanged; in v1 it remains a runtime-stage
  construct even when `r = none` and `e = none` (`FLICK-E001` under pure `->`).
- **Regions, captures, and payloads.** Because `Ok v` returns the body's value
  directly, any region or capture carried by `v` stays on the resulting
  `Result` (`FLICK-G002` if it leaves its owning `scope`). Raised error
  payloads remain subject to the existing raised-error check (`FLICK-E005`).
- **Execution semantics.** Lowering emits `ExprKind::Handle` (`ir/lower/handle.rs`
  `result_expr`) with empty `effects`, `ret = Some(λ$result_value. Ok $result_value)`,
  and `errors = [Arm(Bind($result_error), None, Err $result_error)]`. Because it
  targets the existing core `Handle` construct with Prelude `Ok`/`Err`
  constructors, it inherits `try`'s exact behavior for eager single evaluation,
  defects, interruption, `abort`/`control` unwind, mixed causes, pending
  cancellation (`skipHandler`), `scope` cleanup, and local mutable state / loop
  completion in both backends and `flick-model`.
- **Lean contract.** No new core term, typing rule, evaluation rule, or Prelude
  scheme is added: the elaboration strictly targets the existing core `Handle`
  term, so the core soundness and region proofs in `formal/` remain valid
  unchanged (as noted in `AGENTS.md`, the model proof does not prove the Rust
  compiler or either runtime).

### 3.9 `orelse`

`e₁ orelse e₂` is surface sugar for matching one layer of Prelude `Option` with
a fresh hygienic binder `v` (`v ∉ fv(e₂)`):

```text
⟦e₁ orelse e₂⟧  =  match ⟦e₁⟧ with | Some v -> v | None -> ⟦e₂⟧
```

- `e₁` is inferred to `Option τ` (retaining any capture qualifier on the
  `Option` value via `data_field` when projecting `τ`), and `e₂` is checked
  against the result type `τ'`, with `τ ≤ τ'` (any `≤-Fun` lift or `@implicit`
  conversion applies to `v` in the `Some` arm, never to `e₁` itself).
- `e₁` is evaluated once; `e₂` is evaluated at most once and only when `e₁`
  evaluates to `None`. If `e₁` fails with a typed error or defect, `e₂` is
  never evaluated.
- Exactly one `Option` layer is unwrapped (`Option (Option a)` unwraps to
  `Option a`), and cold values (`Eff`, `Lazy`) remain unstarted values.
- Effects, error rows, regions, captures, `let mut` updates, loop exits and
  the value restriction (`φ = φ₁ ⊔ φ₂`) follow directly from the two-arm core
  `match` rule without introducing any new core term, typing rule, evaluation
  rule or Lean proof obligation.

Checker: `binary.rs` `orelse` (checked bidirectionally from `infer.rs`
`check_value`). IR: `ir/lower/expr_tail.rs` `orelse`, lowering directly to
`ExprKind::Match` on `Lang::Some` / `Lang::None`. The reference model
(`flick-model`) translates that IR `Match` without special cases; model and
Lean theorems do not constitute a proof of the Rust compiler or either runtime.

### 3.10 `let ... else`

Inside an ordinary statement block, `let p = e₁ else e₂` followed by a non-empty
block remainder `s̄` elaborates directly to a two-arm core `match`:

```text
⟦let p = e₁ else e₂ ; s̄⟧  =  match e₁ with p → ⟦s̄⟧ | _ → e₂
```

Statements preceding `let p = e₁ else e₂` remain outside the `match`, so their
evaluation and completed `let mut` assignments persist regardless of which arm
runs. The initializer `e₁` is evaluated once before matching; if `e₁` raises a
typed error or defect, control propagates out without running `e₂`.

- **Scope and hygiene.** Pattern binders of `p` are in scope only in `⟦s̄⟧` and
  never in `e₁` or `e₂`; if `p` shadows an outer binding, `e₂` resolves to the
  outer binding. Local bindings inside `e₂` stay confined to `e₂`.
- **Typing and generalization.** Every variable bound by `p` is monomorphic,
  matching `(Branch)` / `(Case-Dict)` even when `p` is an irrefutable single
  variable. GADT type equalities, row equalities, existentials and held class
  dictionaries introduced by `p` apply strictly within the `p → ⟦s̄⟧` branch
  frame (`gadt/branch.rs`) and cannot leak into `e₂` or escape the block result.
  Both `⟦s̄⟧` and `e₂` are checked against the common expected type of the
  nearest ordinary block; no divergence (`Never`) requirement is imposed on `e₂`.
  Effect/error rows and captures are the standard `match` join of `e₁`, `⟦s̄⟧`
  and `e₂`.
- **Formal impact.** Because `let ... else` lowers exclusively into existing
  `ExprKind::Match` IR (`ir/lower/expr_tail.rs` `let_else`) with unchanged core
  statics and dynamics, the λFlick calculus, `flick-model` rules, Prelude
  schemes and Lean mechanization (`formal/`) require no new terms, typing rules
  or axioms; T1–T7 apply directly to the elaborated core term. As stated in
  `formal/README.md`, model and Lean theorems do not prove the Rust compiler or
  the JS/Go runtimes; differential fixtures verify implementation equivalence
  across the model and both backends.

### 3.11 `defer` and `errdefer`

`defer { cleanup }` and `errdefer { cleanup }` are contextual statements
(parsed only before `{`, outside expression and value-binding positions) that
register scope-owned cleanup on the nearest lexically enclosing explicit
`scope [owner] { … }`:

```text
⟦defer { c }⟧_s    = with_owner_evidence(owner_s, Scope.defer (fun _ -> ⟦c⟧))
⟦errdefer { c }⟧_s = with_owner_evidence(owner_s,
                       Scope.defer (fun $scope_exit ->
                         if Exit.is_failure $scope_exit then ⟦c⟧ else ()))
```

where `owner_s` is the lexical owner evidence of the selected explicit `scope`
of region `s` and `$scope_exit` is a fresh hygienic binder unreachable from
source code.

Lexical owner selection traverses immediate blocks, `if`, `match`, `loop`,
`while`, `for … do`, `try` bodies and error/`return` arms, postfix `catch`,
`result { … }`, `provide`, `let ... else`, and `unpack`, and stops at
function/lambda, `task`, `lazy`/`let lazy`, `for … yield` comprehension,
effect-operation handler arm, and cleanup-block boundaries. Ambient runtime
owners and generic `Scope s` service parameters do not serve as owners for this
syntax; `Scope.defer` remains the explicit API for them.

The checker (`flick-core/src/types/regions/defer.rs`) checks `c` against `Unit`
in a fresh detached cleanup stage with an empty error row (`none`), isolated
from enclosing `let mut`/`let lazy` locals and loop exits (`Apart::Defer`), and
imposes the exact obligations of `Scope.defer` against the selected owner `s`:
`Detached r` (`FLICK-E017`), `Fiber.Outlives c s` (`FLICK-G003`),
`Fiber.Provided r s` (`FLICK-G003`), and `{Scope s | r}` on the enclosing stage.
Lowering (`flick-core/src/ir/lower/defer.rs`) emits ordinary core IR targeting
`Scope.defer`, `Exit.is_failure`, and `WithOwnerEvidence`, so `flick-ir`, the
backends, and the core Lean theorems (`formal/`) require no new core forms or
proof obligations; T6(a) and T4′ carry over by the typing of `Scope.defer` and
`Exit.is_failure`.

## 4. Coherence and T6

### 4.1 Premises

A program is the entry module and every module it depends on. 𝓘ₚ is the set of all its instances.

| | Premise | Checker |
| - | - | - |
| K1′ | **No overlap (variance-directed).** Two instances of one class in 𝓘ₚ cannot serve any common query `Q` (`Cn.Serves`) under any substitutions; when all parameters are `inv`, this coincides with non-unification (K1). The context does not select | `coherence.rs` `conflicts` (own against visible) and `imported_conflicts` (two visible ones from modules that do not see each other, [overlap across modules](#overlapping-instances-in-modules-that-do-not-see-each-other)), via `variance_match.rs` `heads_overlap_k1_prime`; `FLICK-C003` |
| K2 | **Consistent FDs.** If two heads unify on the determining positions of a dependency, the determined positions are already equal under that substitution | same place, `FLICK-C004` |
| K3 | **Covered FDs.** The variables of the determined positions lie in the least fixed point reached from the determining positions of the head by the dependencies of the context and its superclasses | `declare.rs` `admit`, `coverage_rules`; `FLICK-C005` |
| K4 | **No orphans.** An instance is declared by the package of the class or the package of the nominal constructor of the head's first parameter. For the standard `Into`, `From` and `TryInto`, either of the first two outer nominal constructors qualifies after alias expansion. The error alone never qualifies | `declare.rs` `ownership`; `FLICK-C006` |
| K5 | **Termination.** The context's variables occur in the head; every context constraint is structurally smaller than the head and repeats no variable more often. Superclasses are acyclic. Exhausting the budget is a failure | `declare.rs` `terminates`, `declare_classes`; `FLICK-C007`, `FLICK-C008`, `FLICK-C009` |
| K6 | **Closed classes.** Instances of the row primitives, `CallSite`, `Numeric`, `Iterable` and the structural `Eq`/`Ord`/`Hash`/`Show` of records belong to the compiler | `declare.rs` `admit`, `call_site.rs` `written_call_site`; `FLICK-C012` ([closed `Iterable`](#for-did-not-call-iter-while-iterable-was-open)) |
| K7 | **Instance slots.** The slot `$slotᵢ` of an instance `I` holds the dictionary entailed for `Sᵢ ῡᵢ[ᾱ := τ̄]` from the context of `I` | `check_instances`; slots are distinct ([slots by position](#superclass-slots-named-by-the-bare-class-name)) |
| K8 | **Names.** Givens in scope print differently ([given names](#givens-looked-up-by-string-confused-same-named-variables)); the instances of a module are named differently ([instance names](#instance-names-were-heads-without-modules)) | `unify.rs` `unshadowed`, `declare.rs` `instance_head` |

K4 limits who may declare an instance. Distinct endpoint owners can
independently declare overlapping conversions. K1′ therefore also checks
instances from modules that cannot see each other when both first become
visible to an importer (`imported_conflicts`). The entry module sees every instance of the program: instances of dependencies are visible transitively, however they are imported (`env.rs` `learn`). Therefore K1 is checked for the whole of 𝓘ₚ.

`FLICK-C006` does not prevent the instance from being registered (`admit` continues after `ownership`). This is harmless: the error stops the build before IR.

### 4.2 Statements

Dictionary equivalence `≈` is the least congruence on closed dictionary terms such that

```text
(I d̄).$slotᵢ ≈ sᵢ[δ̄ := d̄]                      sᵢ is slot i of instance I by (Instance)
(struct_C^τ d̄).$slotᵢ ≈ struct_S^τ (d̄.$slotᵢ)   S is the i-th superclass of the structural C
                     in both rules d̄ are closed derivations: · ⊩ Q̄'[β̄ := ῡ] ⇝ d̄, · ⊩ C τᵢ ⇝ dᵢ
struct_C^τ ≈ struct_C^{τθ}    prim_Q ℓ̄ ≈ prim_{Qθ} ℓ̄    θ a type substitution
```

The structural slot rule is explained in [structural slots](#equivalence-did-not-relate-structural-slots-to-superclass-dictionaries), the restriction to closed derivations in [closed slot arguments](#slot-rules-of-equivalence-take-closed-derivations), and the type-substitution rules in [typed dictionary terms](#the-structural-dictionary-term-carries-its-type).

**Lemma 6.1 (superclass paths).** Let the program satisfy K1–K8, `Δ ⊩ Q ⇝ d₁` and `Δ ⊩ Q ⇝ d₂`, and let `ρ` substitute for every `δ : Q' ∈ Δ` a closed dictionary `ρ(δ)` with `· ⊩ Q'ρ ⇝ ρ(δ)`. Then `ρ(d₁) ≈ ρ(d₂)`.

Sketch. Induction on the sum of the sizes of the derivations:

- in the closed case `Q` has no variables, and by K1 exactly one instance or rule (Struct)/(Prim) entails it. The arguments follow again by the induction hypothesis;
- a path through (Given) and (Δ-Super) after `ρ` is a `.$slot` projection from a dictionary that is itself entailed closed. The `≈` rule rewrites every projection from `I d̄` into the slot, and by K7 the slot is a derivation of the same constraint;
- (Improve) produces no dictionary: by K2 and K3 the refined types are the same in any order of refinement.

The diamond (`Ord a, Hash a`, with the common superclass `Eq a`) is a special case: after `ρ`, `δ_Ord.$Eq` and `δ_Hash.$Eq` rewrite to dictionaries `Eq τ` entailed closed, and by K1 they coincide.

**Lemma 6.2 (cache).** If a constraint without variables is solved by (Inst)/(Struct)/(Prim) without givens, then in any `Δ` its derivation, after any `ρ` as in Lemma 6.1, is `≈` to that solution ([why `ρ` is needed](#lemma-62-needs-the-substitution)). Hence a cache that holds only such solutions is sound.

**T6 (elaboration).** Let the program satisfy K1–K8.

- **(a) Type preservation.** If `Γ; Δ ⊢ e : τ ! φ ⇝ e'`, then `⟦Γ⟧, ⟦Δ⟧ ⊢⁺ e' : ⟦τ⟧ ! φ` in λFlick⁺. In particular, the elaboration of an accepted program exists. The code generator does not fail on a missing dictionary (cf. [the solver cache](#the-solver-cache-stored-dictionaries-built-from-givens)), and an accepted program after elaboration satisfies T1–T3 carried over to λFlick⁺.
- **(b) Coherence.** Let `Γ; Δ ⊢ e : τ ! φ ⇝ e₁` and `⇝ e₂` be two derivations that differ only in the choice of constraint derivations. Then for any `ρ` as in Lemma 6.1, `ρ(e₁)` and `ρ(e₂)` coincide up to `≈` in dictionary positions. Hence their evaluations give the same result.

Sketch of (a): induction on the derivation.

- (Var-Dict) and (Method): `D_{Q}` is a record type, the projection `.m` gives `⟦schema⟧`, and application to `d̄` strips `D_{Qᵢ} →P`. The effect `P` does not change: applying a dictionary is a pure arrow.
- (Let-Sig-Dict): `λδ̄. e₁'` has type `D_{Q̄} →P ⟦τ₁⟧`, and the effect of the right-hand side is `P` by the premise `l > 0 ⇒ φ₁ = P`. Without it a right-hand side with a runtime step would land in a pure λ, and the core (Lam) would not be derivable ([constrained signature over a runtime right-hand side](#a-constrained-signature-over-a-runtime-right-hand-side)).
- Sugar (§3): every rule is a combination of constants of Γ₀ and core forms whose type matches the checker rule. `flat_map` gets a continuation of type `a → m b`, and `?` with `Option` gets a function returning `Option`.

Sketch of (b): by Lemma 6.1 at every dictionary site.

Lean (`formal/Formal/Elab/`; this part does not import the Lean core in `formal/Formal/`): `≈` is `Eqv` (including `Eqv.strctLe` for variance-comparable structural records), `Δ ⊩ Q̄ ⇝ d̄` is `Ent` (with variance-directed `Ent.inst` / `Ent.inst_le`), `Δ*` is `Clo` (`Syntax.lean`); class-parameter variance inference (`inferClassVar`, `inferClassVar_sound`), subtyping `Ty.Le`, service `Cn.Serves`, and superclass preservation (`Prog.ClsVarOk.super_serves`) live in `Variance.lean`; K1′–K8 are the fields of `Coherent` (`k1'`, `super_serves`, `k5inst`, `k5mono`, `primVar`, `fields_serves`, `fields_sub`; `Coherent.k1` recovers exact K1 as a special case); the simulation "`≈` in dictionary positions ⇒ the same result" is the hypothesis `Sim` (`Hyp.lean`), derived from the target's steps (`Run.lean`, below); Lemma 6.1 is `lemma_6_1`, Lemma 6.2 is `lemma_6_2`, T6(b) is `T6b` (`Coherence.lean`). The sketch is carried out as follows: after `ρ`, every derivation is `≈` to the closed derivation of the substituted constraint (`closed_rep`), closed derivations transport along `Cn.Serves` (`ent_serves`), the slot of a closed dictionary is `≈` to the closed derivation of the superclass by induction on K5 using `super_serves` (`slot_ok`), and two closed derivations serving any common query `Q₀` are `≈` by K1′, K5 (`k5mono`) and K6 (`closed_unique_common`, giving `closed_unique`). Simplifications: `formal/README.md`. Reference model: `flick-model/src/variance.rs` (`class_signs`), `flick-model/src/check/subtyping.rs` (`subsume_dict`), and `flick-model/src/elab/{mod,fundep,quantified,quantified_check}.rs` (`serves`, `entail`, `entail_context`, `entail_context_with_metas`, `entail_all_with_metas`, `entail_quant`, `instances_overlap`, `check_coherence`, `check_quant_coherence`, including quantified superclasses, direct quantified givens, quantified instance contexts, wanted quantified discharge, direct-vs-derived subsumption, cycle-guarded transitive quantified expansion with hygienic binder freshening, strict overlap conflict detection, and equality-based order-independent functional-dependency coherence and transactional improvement) implement the same B1/K1′ and quantified-constraint contract independently of `flick-core`.

Quantified constraint dictionaries and quantified superclass coherence in Lean (`formal/Formal/Elab/QuantSuper.lean`, `formal/Formal/Elab/QuantCoherence.lean`, `formal/Formal/Elab/Quant/*.lean`):

- **Core dictionary typing and beta-reduction (`QuantSuper.lean`)**: λFlick⁺ dictionary records already support polymorphic fields (`Typ.drec`, `Typ.dcons`, `Typ.dproj`) and higher-rank function parameters, so both quantified superclass slots and first-class quantified constraint parameters require no change to the core calculus. `QuantSuper.lean` proves core typing for quantified schemes `∀ᾱ. D_{P̄} →P D_H` (`quantSuperScheme`), superclass slot introduction via `lamsC` (`quantSuper_dcons`), pure dictionary spine application (`appsC_typ`), slot elimination via `Typ.dproj` + `appsC` (`quantSuper_elim`), transitive superclass projection after elimination (`quantSuper_transitive`), operational beta-reduction (`quantSuper_eval`), and the corresponding theorems for first-class quantified constraint parameters in signatures and instance contexts (`quantParam_intro`, `quantParam_elim`, `quantParam_transitive`, `quantParam_eval`).
- **Conservative quantified superclass coherence extension (`Formal/Elab/Quant/` + `QuantCoherence.lean`)**: leaves `Formal/Elab/Coherence.lean` and existing `T6a`/`T6b`/`T6a_core`/`T6b_core` intact while adding quantified binders `QSpec`, dictionary lambdas/applications (`QDict.lam`, `qapps`, `liftD`, `dinst`), quantified projection paths `QPath`, plain/quantified superclass closures `QClo`/`QCloQ` (covering plain-to-quantified, quantified-to-plain, and quantified-to-quantified transitive composition), declarative entailment `QEnt`, strict overlap-rejecting entailment `StrictQEnt` (enforcing `StrictQuantOk`: no arbitrary tie-breaker; distinct overlapping quantified givens, quant-vs-global, and quant-vs-structural overlaps are rejected), directed normalization `QRed`/`QNormal`, and semantic dictionary equivalence `QEqv` (with `beta`, `instSlot`, and `quantInstSlot` on plain bodies, matching the language rule forbidding nested `forall` inside quantified superclass heads). Plain programs embed conservatively via `Prog.toQProg`, `Clo.toQClo`, `Ent.toQEnt`, `Eqv.toQEqv`, and `Coherent.toQCoherent`.
- **Explicit assumptions (`QCoherent`)**: instance uniqueness under variance-directed service (`k1'`), plain and quantified superclass variance preservation (`super_serves` and contravariant-premise / covariant-head `qsuper_serves`), well-founded transitive constraint order (`lt_wf`, `lt_trans`, `k5inst`, `k5mono`, `k5super`, `k5fields`, `k5qprem`), well-founded class superclass order (`clsLt_wf`, `cls_plainSuper`, `cls_quantSuper` — ruling out plain and quantified superclass cycles), well-founded instance-slot dependency order (`instLt_wf`, `inst_slot_acyclic` — ruling out self/mutual instance slot cycles), well-founded `(carrier, target)` slot order (`slotLt_wf`, `slot_fields`, `k7_plain`, `k7_quant`), closed-class disjointness (`k6prim`, `k6struct`, `structNoQuant`), and substitution-commuting `fields`/`prims`.
- **Main theorems**:
  - α-renaming and capture-avoiding substitution (`Quant/Alpha.lean`, `Quant/{Subst,DictSubst}.lean`): `NamedQSpec.alphaRename_toQSpec`, `QSpec.AlphaEquiv.{refl,symm,trans,subst,inst_eq,inst_iff,same_match}`, `Ty.subst_instQ_comm`, `QSpec.compose_instPremises`, `QDict.subst_liftD_dinst`, `QPath.eval_subst`, `QPath.toLam_eqv`, `QRedStar.toQEqv`.
  - Transitive closure, slot transport, and closed uniqueness (`Quant/{EntServes,CoherenceBase,SlotOk}.lean`): `qent_serves`, `qclo_rep`, `qcloQ_rep`, `qclosed_rep`, `qclosed_unique_common`, `qslot_ok` (proving `PlainSlotOKAt` and `QuantSlotOKAt` simultaneously by `slotLt_wf`).
  - Non-circularity (`Quant/Coherence.lean`): `no_cyclic_superclass`, `no_self_quant_premise`, `no_circular_instance_slots`.
  - Strict overlap rejection (`Quant/Coherence.lean`): `strict_rejects_distinct_quant_overlap`, `strict_rejects_quant_global_overlap`, `strict_rejects_quant_struct_overlap`.
  - Diamond equivalence and extended T6(b) (`Quant/Coherence.lean`): `qlemma_6_1`, `qlemma_6_1_strict`, `qlemma_6_2`, `qdiamond_equiv`, `qdiamond_equiv_strict`, `T6b_quant`, and `T6b_quant_strict` (covering dynamic givens under every valid closing `QCloses P Δ θ ρ`).
  - λFlick⁺ operational soundness (`Quant/CoreSem.lean`): under `QRealRun`, `qent_eval` evaluates every closed `QEnt` derivation to values, `qeqv_sem` proves `QEqv` preserves `CoreEval.SemEq` via `quantSuper_eval`, and `qdiamond_eval_eq` gives end-to-end operational equivalence of quantified diamonds in λFlick⁺.
  - Witness and counterexamples (`Quant/Witness*.lean`): `witness_QCoherent` shows `QCoherent` is consistent and non-vacuous; `witness_diamond_named_alpha`, `witness_diamond_equiv`, `witness_diamond_strict`, `witness_transitive_quant_to_plain`, `witness_transitive_quant_to_quant`, `witness_stacked_transformers`, `witness_strict_rejects_distinct_quant`, and `witness_strict_rejects_quant_global` instantiate all scenarios; `open_diamond_normal_forms_distinct` separates `QRed`-normalization from `QEqv` (open diamond paths are distinct `QNormal` terms that become `QEqv`-equivalent after closing); and `alpha_equiv_without_coherence_not_eqv` proves via `qeqv_sem` + `Eval.det` that α-equivalent quantified superclasses without K1′ coherence do not produce `QEqv`-equivalent closed dictionaries.
  - Quantified diamond equivalence (`qdiamond_equiv` and `qdiamond_eval_eq`) holds for any two quantified closure paths `p₁`, `p₂` deriving the same closed query under `QCoherent` and `QCloses` — independent of premise ordering (e.g. `(P a, Q a) ⇒ R (t a)` vs. `(Q b, P b) ⇒ R (t b)`) — while `open_diamond_normal_forms_distinct` and `alpha_equiv_without_coherence_not_eqv` justify keeping open diamond paths distinct in executable evidence identity (`flick:evidence:v1`) and refusing to merge explicit dynamic dictionaries outside `QCoherent`.
- **Scope and non-claims**: all theorems are pinned in `Formal/Axioms/QuantSuper.lean` (imported by `Formal/Axioms.lean`) under Lean's standard axioms only (`propext`, `Quot.sound`, and `Classical.choice` where classical choice appears in λFlick⁺ evaluation/witnesses; zero `sorry`, zero custom axioms). Like `T6b`, these are theorems about the formal elaboration calculus and λFlick⁺ under `QCoherent`/`QRealRun`; they are **not** a mechanized proof of the Rust compiler (`flick-core`) or of the JavaScript/Go runtimes, which are validated independently by `flick-model` and compiler/runtime tests. `QuantCoherence` proves coherence for quantified superclass entailment over already-typed constraints; nested `forall` inside a quantified head, functional-dependency type refinement and FD coherence over quantified heads (which refine types before/during elaboration and are validated independently in `flick-model/src/elab/fundep.rs`, leaving the existing Lean `T6a`/`T6b`/`QuantCoherence` theorems unaffected — mechanizing FD type refinement and quantified FD coherence remains an explicit future Lean obligation), remain outside this calculus. First-class quantified parameters in signatures and instance contexts, quantified constraints held by GADT constructors and rank-2 premises are covered by `QuantHeldCoherence` (§4.3), up to relatedness and under its named evaluation hypothesis; core typing and reduction for first-class quantified parameters are proved in `QuantSuper.lean`.

T6(a) in Lean (`formal/Formal/Elab/`, `T6a.lean`) is stated relative to an abstract target: λFlick⁺ is the structure `Target` (`Target.lean`), whose typing `⊢⁺` and laws (including dictionary transport `Target.dictLe`) are fields; the core instance below constructs it. A method scheme is `Scheme`, `Prog.methods` (`Syntax.lean`); the judgment `Γ; Δ ⊢ e : τ ! φ ⇝ e'` is `Elab`, source and elaborated terms are `Exp` and `Tm` (`Source.lean`); `⟦σ⟧` is `Scheme.tr`, `D_Q` is `TTy.dict`. Lemmas (`T6a.lean`): `Δ ⊩ Q̄ ⇝ d̄ ⇒ ⟦Δ⟧ ⊢⁺ d̄ : D_Q̄` is `ent_typed`, `dict_transport` types an instance dictionary at any query its head serves, and T6(a) is `T6a`, by induction on `Elab`. The types of instances `I : ∀β̄. D_ctx →P D_head` (by (Instance) of §2.5 and K7) and of (Struct)/(Prim) dictionaries are laws of `Target`.

The sugar of §3 in Lean (`Sugar.lean`, `SugarBase.lean`, `DoNotation.lean`, `Comprehension.lean`) desugars into source terms `Exp` over the Prelude methods and constants of Γ₀; their schemes are the hypotheses `Sugar` about the program, and (Method) supplies the dictionaries during elaboration. The checker rules are the judgments `DoOk` (`do`), `GenOk` (`for … yield`, `[for …]`), `LoopOk` (`for … do`); for `?` and a block statement they are premises of the lemmas. The elaborated term is derived with the rule's type (`do_elab`, `forSeq_elab`, `forList_elab`, `loop_elab`, `tryResult_elab`, `tryOption_elab`, `seqUnit_elab`), and T6(a) covers it (`T6a_do`, `T6a_sugar`).

`Sim` is derived from the target's steps (`Run.lean`): `Target` has a step relation and a relation `Rel` on states that relates terms differing by `≈` in dictionary positions (`TmEqv`) and is a result-preserving weak simulation (`load_rel`, `step_rel`, `final_rel`). Only typed dictionaries are evaluated, so `load_rel` requires both terms to be closed and typed at one type, and `Sim` and `T6b` speak only of fillings `Exprs.Ok`: for the target, that is the typing of the filled skeleton. From this follow `Target.sim`, by induction on the run, and T6(b) without the hypothesis `Sim`, `T6b_target`, with the typing of both fillings as premises. The result is the set of observations of terminated runs; divergence is not compared. The fields of `Rel` are proved for the core by `runTarget` (`T6b_core`).

The instance of `Target` on the Lean core with regions (`CoreTy.lean`, `CoreTr.lean`, `CoreLaws.lean`, `CoreDict.lean`, `CoreT6a.lean`). The type translation `⟦·⟧` is `trT`, `trTT`, `trS`; it commutes with substitution (`trT_subst`) and with `⌈·⌉` (`trT_reach`), and translates `Ty.Le` to `LeLive` (`Ty.Le.tr`) and `Cn.Serves` to dictionary subtyping `LeLive.dict` (`Cn.Serves.tr`). The elaborated term in the core is `Tr`; the global of a structural or primitive dictionary is chosen by the type held in the term ([type-indexed families](#structural-and-primitive-dictionaries-are-families-indexed-by-type), [typed dictionary terms](#the-structural-dictionary-term-carries-its-type)), and the correspondence of contexts is `Corr`. `Has` is the core typing `Typ` of the elaboration in any corresponding context. The hypothesis `Real` is the program's declarations in the core signature: the dictionary records with slots and methods, matching `S.var`/`S.dictVar` for non-invariant data/class parameters, the schemes of instance globals, of constants of Γ₀, of structural and primitive dictionaries, and the constructor `Some`. Every law of `Target` is one core rule (`has_var` … `has_prim`, plus `has_dictLe` via `Typ.sub` and `LeLive.dict`), and `typingTarget` collects them. T6(a) for the core is `T6a_core`, for a closed program `T6a_closed`, for the sugar `T6a_do_core` and `T6a_sugar_core`, and `T6a_safeUse` (`ClassVariance.lean`) chains `T6a_closed` into `T4'` (`SafeUse`). Running dictionaries in the core: the hypothesis `RealRun` gives the bodies of dictionary globals; a closed derivation evaluates by pure steps (`ent_eval`), and `≈` preserves the values of a dictionary (`eqv_sem`, given [closed slot arguments](#slot-rules-of-equivalence-take-closed-derivations)). The target with the core's run (`CoreRel.lean` … `CoreRun.lean`) is `runTarget`: a state is a configuration, a step is `CStep`, the result is a literal of the main thread. `Rel` is the congruence `Cg` on terms generated by the base pairs `DP`: on the left a closed dictionary computation, typed in the core at stage `P` and not yet a value; on the right a closed term with the same values; on the store, children and finalizers it is pointwise (`CfgR`). A step inside a base pair is pure (`dp_calm`); otherwise the other side takes the same step (`thread_sim`, `cstep_sim`); `≈`-dictionaries give base pairs (`eqv_dsim`, `dsim_cg`; see [open dictionaries](#equivalence-relates-open-dictionaries) and [dictionaries typed in the empty context](#typing-the-whole-term-does-not-type-its-dictionaries-in-the-empty-context)). T6(b) for the core without the hypothesis `Sim` is `T6b_core`.

Call sites (`CallSite.lean`): (Site) is (Prim) at a literal place, so `Ent`, `Eqv`, `Coherent` and T6 are unchanged. A place that is still the variable ς is no primitive (`prims = none`), and `site_given` derives `CallSite ς` only from a given: (Prim) is excluded by `none`, (Struct) by `primStruct`, (Inst) by `k6prim`. `site_caller` closes a function under its given `CallSite ς` at its caller's place (`closed_rep`, `closed_unique`): what it passes on is `≈` the caller's dictionary.

What T6 gives the optimizations:

- `opt/specialize.rs` replaces a `Numeric` given with a known instance;
- `direct_method` calls the method of a known instance directly.

Both replacements are a step along `≈`, and (b) guarantees that the result does not change.

### 4.3 Held and rank-2 quantified constraints

Lean: `formal/Formal/Elab/QuantHeldCoherence.lean`, `formal/Formal/Elab/QuantHeld/*.lean`. The calculus of §4.2 is extended; its theorems are unchanged.

- **Calculus** (`Syntax.lean`, `Ent.lean`). A quantified constraint `QSpec2` may have a premise that is itself a `QSpec` (rank 2). A form `HF` is plain or quantified, an assumption `HG` is a form with its provenance (`held` for a dictionary a matched constructor holds), and an instance `HInst` may have quantified context entries. `HEnt` has (Given) and (Δ-Super) through `HClo`; quantified evidence through `HCloQ` (a quantified assumption, the quantified superclass of plain evidence, the plain or quantified superclass of a quantified head, each at the instantiation it is used at); (Prim), (Struct) and (Inst) over forms; `lam`, which solves a quantified wanted as `Λβ̄. λδ̄. d` with `β̄` rigid and the premises assumed beside the outer assumptions; and `qdirect`, which passes a quantified assumption of the same form.
- **The strict relation with `FLICK-T115`** (`StrictHEnt`). Precedence and overlap rejection are those of `StrictQEnt`. Evidence that starts from a held assumption is used only when no other plain or quantified evidence, instance or structural instance serves the wanted (`HeldAlone`, `HeldAloneQ`), and a held quantified assumption only when it is the only one of its form. `StrictHEnt.held_alone` states the rule; `StrictHEnt.toHEnt` embeds the relation.
- **Held dictionaries are construction-site values** (`Value.lean`). `SV P F x` says `x` is a dictionary value for `F` as the program builds it: an instance, structural or primitive dictionary over values, a plain or quantified superclass slot of a value, a quantified value applied to values for its premises, or a dictionary lambda whose body is a derivation closed by values. `HEnt.sv`: a derivation closed by values (`SVClose P Δ θ ρ`) is a value. The closing gives every assumption a value; for a held one, the value its construction site built (`held_value`).
- **Evaluation** (`Eval.lean`). `Ev P x h` evaluates `x` to a head form: slots of instance dictionaries unfold to slot bodies, slots of structural dictionaries to the structural dictionary of the superclass, and lambdas reduce on their arguments, the steps of `QRed` on values. `Evaluates P` is a named hypothesis of the theorems, not an axiom: every plain value evaluates to a head form. Superclass and slot acyclicity (`FLICK-C008`) and the Paterson conditions (`FLICK-C007`) are meant to ensure it; that is not mechanized. `Ev.sv` is subject reduction.
- **Relatedness** (`Bisim.lean`). `Rel P c x y` is the greatest relation closed under `Obs`, a coinductive bisimulation: `x` and `y` evaluate to the same instance whose context arguments are related (plain ones at a common query, quantified ones on every pair of premise values), to structural dictionaries of one class with related fields, or to one primitive dictionary up to type substitution. `Rel.unfold` shows `Rel` is closed under `Obs`. Closed derivations are premise values (`HEnt.sv_closed`), so quantified arguments are related at least on them. Relatedness cannot be inductive: with a quantified instance context such as `(∀a. (Eq a, Ord a) ⇒ Eq (f a)) ⇒ Eq (T f x)`, two derivations of `Eq (T F X)` can differ inside a dictionary lambda, and relating them on its input needs the same pair again.
- **Hypotheses** (`HCoherent`, `Hyp.lean`): instance uniqueness `k1'`; `ctx_coserve`, two instantiations of one instance serving a common query give each context entry a common query, or quantified heads one at every instantiation (`k5mono` without its order); `super_serves`, `qsuper_serves`; the compiler-owned classes `k6prim`, `k6struct`, `primStruct`, `primVar`, `structSupers`, `fields_serves`, `fields_subst`, `prims_subst`; and `plain_slot`, `quant_slot`, every superclass slot of an instance derived from its context (`k7_plain`, `k7_quant` without the descent bound). No well-founded order is assumed.
- **Theorems**. `sv_rel`: any two values of one constraint are related. `held_coherent`: two derivations of the same forms under assumptions `Δ`, held, quantified or rank 2, closed by values, give pointwise related dictionaries (`RelsF`). `T6b_held` and `T6b_held_strict`: with an observer `HSim` that gives related fillings the same result, as `Sim` and `QSim` do for `≈` and `QEqv`, the two elaborations give the same result. `held_exact`, `held_exact_strict`: closed derivations whose dictionaries contain no lambda are a `QEnt` derivation of the plain part `HProg.plainPart` (instances with plain contexts) and pointwise `QEqv` there under its `QCoherent`; `held_exact_sem`: they are semantically equal under `QRealRun`. Where dictionaries hold lambdas, relatedness is what coherence gives.
- **Scope**: pinned in `Formal/Axioms/QuantHeld.lean` under Lean's standard axioms (zero `sorry`, no new axioms). `Evaluates` is assumed; proving it from `FLICK-C008` and `FLICK-C007` is future work. The model has no explicit dictionaries, so `FLICK-T115`'s distrust of held evidence guards in the checker against what the model leaves out. These are theorems about the model, not about the Rust checker or the runtimes.

## 5. Known divergences

Each entry states a divergence between the model and the spec, the checker or the code generator, or a correction the model needed, and how it is resolved.

The first group concerns the checker and the code generator. Six of these entries (overlap across modules, given names, the solver cache, superclass slots, instance names, `Iterable`) and the constrained signature over a runtime right-hand side violated T6. Each was confirmed by a probe: the checker accepted the program, and its build behaved as stated. All of them are fixed in the checker, each with a fixture. The opaque alias, equality, polymorphic dictionary fields, `?` and numeric defaulting entries record checker incompleteness, a design decision or a requirement on the model.

### Overlapping instances in modules that do not see each other

```flick
// App/Ty.fl
module App.Ty exposing (..)
type T = T

// App/A.fl                              // App/B.fl — the same with "from B"
module App.A exposing (..)
import App.Ty exposing (T(..))
instance Show T =
  let show _ = "from A"
from_a : T -> String
let from_a t = show t

// App/Main.fl
module App.Main exposing (main)
import App.Ty exposing (T(..))
import App.A
import App.B
main : Unit ->{; AppError} Unit
let main () =
  Platform.stdout_line (show T ++ ", " ++ App.A.from_a T ++ ", " ++ App.B.from_b T)
```

- Divergence: `flick check` of the project passed. Node and Go printed `from A, from A, from B`: one type had two instances, and `Main` took the first in import order. This violated K1 and T6(b).
- Cause: `coherence.rs` `conflicts` compared an instance only with `env.instances()` of the declaring module. A sibling module that does not import it is not in that set. An importer learns instances from interfaces and compared them only by `(module, name)` (`env.rs` `learn`). The prose of `reference/classes.md` and spec/03 "Local implicit instances" ("conflicts are diagnosed when the whole accessible graph is checked") promised the check.
- Resolution (checker): a module that sees both instances checks them against each other: `imported_conflicts` before `declare_instances`, `FLICK-C003`/`FLICK-C004` on the `module` line. Only non-built-in learned instances are compared: built-in ones were checked when their modules were compiled. Fixture: the project `tests/check/projects/sibling_instances`.

### Givens looked up by string confused same-named variables

```flick
type Pair b a = Pair b a
type Color = Red

instance Show Color =
  let show _ = "Color.Red"

class Container (f : Type -> Type) =
  render : forall a. Show a => f a -> String

instance Show a => Container (Pair a) =
  let render p =
    match p with
    | Pair x y -> show x ++ " / " ++ show y

twice : forall c. (forall a. Show a => a -> String)^c -> String
let twice f = f 42

inner : Show a => a -> String
let inner x = twice (fun v -> show v ++ " & " ++ show x)
```

- Divergence: `render (Pair Red 42)` printed `Red / 42` and `inner Red` printed `42 & Red`, on Node and in Go. Expected: `Color.Red / 42` and `42 & Color.Red`. Generated JS: `render: ($d1) => (p) => … $d1.show(x) …` and `twice(($d1) => (v) => $d1.show(v) + " & " + $d1.show(x))`. `show x` took the `Show Int` dictionary instead of the dictionary of the instance context or of the signature of `inner`. This violated T6(a): the elaboration does not type.
- Cause: the instance given `Show a` and the method's own given `Show a` print the same. So do a signature given and a higher-rank parameter given. `record_givens` and `closure` record both as the string `"Show a"`, and the code generator takes the nearest given with the same string (`js/mod.rs` `dict`, `go/items.rs` `dict`). The checker distinguishes them by the identity of the rigid variable; the code generator does not.
- Resolution (checker): `skolemize` numbers a rigid variable (`a1`) if its name is already taken by a given in scope that passes a dictionary, and the variable itself occurs in a constraint of the new `∀` (`unify.rs` `unshadowed`). Names in messages change only in this case. Fixture: the e2e test `tests/run/codegen/given_shadow.fl`, on JS and Go.

### The solver cache stored dictionaries built from givens

```flick
type Foo = Foo

f : Show Foo => Foo -> String
let f x = show [x]

g : Foo -> String
let g x = show [x]
```

- Divergence: the checker accepted the module although there is no `Show Foo` instance. `flick build` failed in the code generator: `dictionary \`Show Foo\` is in scope` (`js/mod.rs`, `go/items.rs`). This violated T6(a): the accepted program had no elaboration.
- Cause: `entail_one` put every solved constraint without variables into the module cache. `Show (List Foo)` in `f` was solved by (Inst) with the given `Show Foo` as argument, and `g` got that dictionary from the cache.
- Resolution (checker): only dictionaries built without givens enter the cache (`Dict::assumes`; Lemma 6.2). Fixture: `tests/check/fail/classes/assumption_cache.fl`.

### Superclass slots named by the bare class name

```flick
class Convert a b =
  convert : a -> b

class (Convert a b, Convert b a) => Iso a b =
  label : a -> b -> String

back : Iso a b => b -> a
let back y = convert y
```

- Divergence: with instances `Convert Celsius Fahrenheit`, `Convert Fahrenheit Celsius` and `Iso Celsius Fahrenheit`, the call `back (Fahrenheit 212)` got a `Fahrenheit` instead of a `Celsius`. Node: `TypeError: Cannot read properties of undefined (reading '_tag')`; Go: `no pattern matched the value`. Two same-named classes from different modules would collide the same way. This violated K7 and T6(a).
- Cause: `Dict::Super { class }`, `InstanceInfo.supers` and the dictionary field (`get $Convert()` in JS, `d.Lazy("$Convert")` in Go) were named by the class name without arguments. The second getter replaced the first.
- Resolution (checker): a slot is the class name, and when the name repeats among the superclasses the position is appended (`classes/mod.rs` `super_slot`; used in `closure` and `check_instances`). The slots of built-in classes (`$Eq` of `Ord` and `Hash`, which the runtime builds itself in `core/data.ts` and `dict.go`) do not change. Fixture: the e2e test `tests/run/codegen/repeated_superclass.fl`.

### Instance names were heads without modules

```flick
import App.A   // type Id = Id Float
import App.B   // type Id = Id String

class Pretty a =
  pretty : a -> String

instance Pretty App.A.Id =
  let pretty _ = "A.Id"

instance Pretty App.B.Id =
  let pretty _ = "B.Id"
```

- Divergence: Node failed at module load with `SyntaxError: Identifier '$i_Pretty_Id' has already been declared`. Go printed `B.Id, B.Id`. An importer that learns both instances, equal by `(module, name)`, would have kept one (`env.rs` `learn`). `FLICK-C003` does not fire: the heads do not unify. This violated K8 and T6(b).
- Cause: `instance_head` named the instance `show(head)`, and `show` prints constructors without their module.
- Resolution (checker): if an instance of the same module already has that name, the name is the head with modules (`display.rs` `show_qualified`): `Pretty App.B.Id`. Other names and dictionaries do not change. Fixture: the e2e test `tests/run/codegen/instance_names.fl` (`HttpApi.ServeError` and `Rpc.ServeError`).

### `for` did not call `iter` while `Iterable` was open

```flick
type Box a = Box a a

instance Iterable Box =
  iter : forall d a. (Box a)^d -> (Seq a)^d
  let iter b =
    match b with
    | Box x y -> my_seq [x, y]

main : Unit ->{; AppError} Unit
let main () =
  Platform.stdout_line (show [for x <- Box 1 2 yield x * 10])
```

- Divergence: the program was accepted (`my_seq` is a binding to `seqOfList` with `retention call`). Node: `TypeError: Box is not a function or its return value is not iterable`; Go: `not a sequence`. This violated T6(a): the checker rule requires `Iterable f`, while the elaboration passed the source as is.
- Cause: `comprehension.rs` records the `iter` dictionary, but `ir/lower/comprehension.rs` does not use it, and JS does `for…of`. The class doc comment in `Prelude.fl` says `iter` costs nothing, which holds only for `List` and `Seq`.
- Resolution (checker): `Iterable` is closed, like `Numeric`. An instance outside the module `Instances` is `FLICK-C012` (K6). Calling `iter` in every `for` would be a cost paid for instances the stdlib does not have. Fixture: `tests/check/fail/classes/iterable.fl`; `reference/classes.md` and the explanation of `C012` were extended.

### An opaque alias inside its module resolves through its representation

```flick
module App.Ids exposing (UserId, make, inside)

opaque type alias UserId = String
  deriving Show

inside : UserId -> String
let inside u = show u
```

- Divergence: `inside` compiles to `Instances.$i_Show_String.show(u)`, while `show u` in another module compiles to `App_Ids.$i_Show_UserId.show(u)`. Both print the same. A hand-written `instance Pretty UserId` in its own module is `FLICK-C003` "`Pretty String` overlaps `Pretty String`": `instance_head` canonicalizes the head, and inside its module the alias expands (`unify.rs` `whnf`). Outside, `UserId` is nominal (`exports.rs`).
- Resolution (recorded): coherence holds because the derived instance of an opaque alias delegates to the instance of the representation (`derive.rs`): the dictionaries differ, the computations coincide. An opaque alias cannot have its own instance. The `FLICK-C003` message for this case should be replaced by an explanation; this is not done yet.
- The model checks the IR, where `inside` passes `Show String` at `UserId`: inside its module an opaque alias is its representation there too (`flick-model/src/check/zonk.rs` `unfold`; `tests/check/pass/classes/deriving.fl` `ids`).

### Equality operators and `Eq`

- Divergence: `==` and `!=` check only that the operand types are equal (`binary.rs`, `settle.rs` `settle_equality`) and do not require an `Eq` constraint on a type variable or an `Eq` instance on a plain type. When an `Eq` instance or assumption is in scope and differs from built-in structural equality (such as `HashMap`, `HashSet`, opaque standard types, custom instances, derived wrappers, or an `Eq a` assumption), `==` elaborates to `eq` through that dictionary (`!=` to `not (eq …)`); otherwise it lowers to canonical structural equality (`$rt.equals` / `===`).
- Resolution (recorded, by design): in the model `==` remains a constant of Γ₀, `∀α. α →P α →P Bool`, and elaborated `eq` calls are ordinary dictionary method applications already covered by T6. The checker does not prove the laws of `Eq` (`eq` consistent with `hash`, spec/07).

### Dictionaries need polymorphic fields and higher-rank parameters

- Divergence: `core.md` §0 defers nested `∀`, while `D_C` and `⟦σ⟧` of §2.1 use it.
- Resolution (model): T6 is stated for λFlick⁺ (§0.1). The Lean core (`formal/Formal/`) has to mechanize the core with polymorphic fields and parameters (predicatively) from the start; otherwise the elaboration development (`formal/Formal/Elab/`) has nothing to build on. The Lean core provides dictionary records with `∀`-fields and parameters of type `∀ᾱ. τ` (`Ty.all`), the latter without a constraint ([a polymorphic parameter has no constraint in the model](#a-polymorphic-parameter-has-no-constraint-in-the-model)).

### A constrained signature over a runtime right-hand side

```flick
import Ref

main : Unit ->{; AppError} Unit
let main () =
  let cell = Ref.make 0
  let x : Show Int => Int = Ref.modify cell (fun n -> (n + 1, n + 1))
  Platform.stdout_line (show x)
```

- Divergence: the program was accepted. `flick build` failed in the code generator: JS with `a runtime call runs inside a runtime or Sync stage` (`js/expr.rs`), Go with `effects run where a fiber is in scope` (`go/call.rs`). Had elaboration gone through, `Ref.modify` would have run at every use of `x`. This violated T6(a).
- Cause: `generalize.rs` `polymorphic_runtime` checked the premise `φ₁ = P` only when `ᾱ ≠ ∅`. A constraint without variables (`Show Int`) also turns the right-hand side into a function of a dictionary (`Stmt::Fun { dicts }`).
- Resolution (checker): `polymorphic_runtime` requires `P` also for a constraint that passes a dictionary. The message is `FLICK-T013` "cannot have the constrained type". The explanation of `T013` was extended. Fixture: `counted` in `tests/check/fail/types/generalization.fl`.

### Postfix question mark picks its form at check time

- Divergence: if the operand type is not yet known at the site of `?`, it is an error (`question.rs`), even when later use would determine it. The checking order becomes visible.
- Resolution (recorded, incompleteness): the model (§3.3) requires a known type; fewer programs are accepted, with the same guarantees.

### Numeric literal defaulting picks a type by instance heads

- Divergence: `default_numeric` takes the first numeric type for which every open constraint has a matching head (`may_have_instance`). The instance context is not checked, and a class without instances counts as matching. If the context does not hold, `FLICK-C001` follows the choice, even though another type would have fit.
- Resolution (recorded, incompleteness): this does not affect T6: the chosen type is then checked by ordinary entailment.

The remaining entries were found by the Lean mechanization (`formal/Formal/Elab/`). They correct this document and the model; the checker is not affected.

### Equivalence did not relate structural slots to superclass dictionaries

- Divergence: the given `δ : Ord τ` and the path `δ.$Eq` give `Eq τ`. For a record `τ` with fields `τ₁ … τₙ`, `ρ` may substitute `δ := struct_Ord d̄`, and the path becomes `(struct_Ord d̄).$Eq`. The same `Eq τ` is also entailed directly by (Struct): `struct_Eq ē`. The `≈` rule of §4.2 rewrote only slots of instances `I d̄`, and these two dictionaries were not `≈`: Lemma 6.1 in that form was false.
- Cause: (Struct) is the fifth kind of dictionary, and `≈` was written for four. The runtime builds the `$Eq` of a structural `Ord` from the `Eq` dictionaries of the fields, that is from `dᵢ.$Eq`: `$Eq: structural("Eq", dicts.map((d) => d.$Eq))` in `runtime/src/core/data.ts` `structural`. Its behaviour matches the new rule.
- Resolution (model): `≈` has the rule `(struct_C d̄).$slotᵢ ≈ struct_S (d̄.$slotᵢ)`. The proof relies on the superclass of a structural class being a structural class of the same parameter (`Ord ⇒ Eq`), and on row primitives having no superclasses. Lean: `Eqv.strctSlot`, the fields `structSupers`, `primSupers` of `Coherent`.

### Lemma 6.2 needs the substitution

- Divergence: the statement read "in any `Δ` its derivation is `≈` to that solution". But in `Δ = δ : Eq Int` the derivation (Given) yields `δ`, which is not `≈` to the instance dictionary: `≈` is defined on closed terms, and `δ` is a variable.
- Resolution (prose): "after any `ρ` as in Lemma 6.1". The checker is not affected: the cache holds only solutions without givens ([the solver cache](#the-solver-cache-stored-dictionaries-built-from-givens)), and elaboration substitutes the given dictionaries at the call. Lean: `lemma_6_2`.

### (Let-Sig-Dict) lost the effect of the right-hand side

- Divergence: the conclusion of (Let-Sig-Dict) was `! φ₂`. With `ᾱ = ∅` and `l = 0`, the premise on [constrained signatures](#a-constrained-signature-over-a-runtime-right-hand-side) does not require `φ₁ = P`, and `let x : Int = Ref.modify … in 1` was derived with `! P` although the right-hand side takes a runtime step. The elaboration `let x : Int = e₁' in e₂'` then does not type in λFlick⁺ at `P`, and T6(a) was false.
- Cause: the rule was copied from (Let-Sig) of `core.md` §2.3 without its conclusion `φ₁ ⊔ φ₂`.
- Resolution (prose): the conclusion is `! φ₁ ⊔ φ₂`, as in the core's (Let-Sig). The checker is not affected: a right-hand side without parameters is checked at the stage of the enclosing function (`bindings.rs` `check_signed` → `check`), and its runtime call marks that stage (`effects.rs` `perform`). Lean: the premises `φ₁ = P ∨ φ₁ = φ` of `Elab.letSig` and `Target.let_` (the stage part of (Sub)).

### G elaborated the `for` source without `iter`

- Divergence: §3.2 gave `Seq.flat_map (λx. …) s`, while `s : f a` with `Iterable f`. For `f = List` the term `Seq.flat_map k s` does not type in λFlick⁺: `Seq.flat_map` expects a `Seq a`. T6(a) for that elaboration was false.
- Cause: the rule was written after the IR, which does not call `iter` ([closed `Iterable`](#for-did-not-call-iter-while-iterable-was-open)). The checker types the source through `iter : f a → Seq a` and records its dictionary under the key of `<-` (`comprehension.rs` `for_clause`).
- Resolution (prose): `G` and `L` apply `dᴵ.iter` to the source. The IR without `iter` is a shortcut: both instances of the closed `Iterable` give the identity at run time. Checker and code generator are not affected. Lean: `Sugar.gen`, `Sugar.loop`.

### The loop rule L was missing

- Divergence: §3.2 defined `L` only in words, "the same with `Unit` instead of a sequence". It did not say which constant traverses the sequence and at which stage the body runs. Without that, T6(a) for `for … do` cannot be stated.
- Cause: the IR lowers the loop into an `Each` node without `Generate` (`ir/lower/comprehension.rs`), and `L` had no core form.
- Resolution (prose): the rules `L_φ` of §3.2 with the Γ₀ constant `Seq.each_φ : ∀a. (a →φ Unit) →P Seq a →φ Unit`. The body and the clauses run at the loop's stage: the checker checks them at the current stage (`for_loop`). There are two constants: `Seq.each_P` at `P`, which has no Prelude name, and at every `R r e` the scheme `Seq.each_loop : ∀a r e c d. (a →R⟨r; e⟩^c Unit) →P (Seq d a →R⟨Live c + r; e⟩ Unit)`, its rows binders of the scheme, used at the rows of the loop. `Seq.each_loop` is `Seq.each_effect` read as `for_loop` reads a loop: elision keeps the body live in the later stage and nothing of the source, where `Seq.each_effect` read through elision needs `Live (c ∪ d)`. The generator writes it beside `Seq.each_effect` (`flick-model/src/translate/lean.rs`, `Tr::callback_only`), and the Lean constant is it by `rfl`. The loop takes it at `c := ∅`: (App) of `Source.lean` applies an arrow whose row is `Live C + r` where the stage is `R⟨r; e⟩` and keeps `C` live (`Stage.Applies`, `Stage.applies_live_cnil`), as the checker's (App) reads such a row; in the core the extra `Live C` asks nothing the stage does not keep (`trStage_use_le`, `trStage_use_live`). Lean: `Sugar.loop`, `Sugar.each`, `eachSch`, `loop_elab`, `typ_seqEach_at`.

### T6(a) without captures does not carry over to the core with regions

- Divergence: the Lean model of the core is extended in place with `regions.md`, and its (Lam) requires the arrow type to show everything the closure holds: `held Ψ Γ (λb) ⊆ ⌈a →ψ^C t⌉`. The elaboration source (`Elab`) and target (`Target`) did not know captures: their (Lam) allowed any `Γ`. Example: `Γ = y : α`, a constant `c : ∀b. b → Bool` from Γ₀; `λx. c y : Bool →P Bool` is derivable, while in the core this closure holds `α`, and `α` must be in `C`. The laws `var`, `let_`, `meth` and `inst` require a type translation `⟦·⟧` that commutes with substitution. Then the closed `Bool →P Bool` translates to a qualifier that no substitution changes, and such a qualifier has no variable atoms. The qualifier "all atoms" breaks under the context shift `up k` in (Let-Gen), "all variables in scope" breaks as well, and narrowing the context does not help because the parameter is contravariant.
- Cause: T6(a) was stated for λFlick⁺ of §0.1, that is for the core of `core.md` without captures; `regions.md` was not applied to elaboration (§0: a dictionary has no captures of its own, but the rest of the term does).
- Resolution (model and document): T6 goes through the core with regions. Captures are part of the elaboration source and of `Target`: an arrow has a qualifier, schemes bind capture variables, the source (Lam) carries the premise of `regions.md`, and (Var) and (Inst) instantiate capture variables like the others. λFlick⁺ is the Lean core with regions and nominal dictionary records `D_C ᾱ` with `∀`-fields; `⌈D_C τ̄⌉ = ∅` (§0.1). The mechanization design is in `formal/README.md`. Typing by use later replaced the held premises by the use premise of (App): Lean: in the source and `Target`, `Stage.Keeps` in `Elab.app` and the law `app`; in the core, dictionary records `Ty.dict`, `Typ.drec`, `Typ.dproj` and globals `Tm.glob`; the instance of `Target` on the core, `typingTarget`, `T6a_core`.

### The source arrow was a reserved constructor

- Divergence: in `Elab` the arrow `a →φ b` was the term `app (app (con c_φ) a) b`. Substituting `f := con c_P` into `f a b` gives an arrow, while in the core `tapp (tapp f a) b` does not become an arrow after substitution. The type translation `⟦·⟧` did not commute with substitution, and the law `var` for the type `∀f. f Bool Bool` was false.
- Cause: a simplification of the source model; in the checker the arrow is a separate form `Fun`, not a `Con` (`types/ty.rs`), and the checker allows no such substitution.
- Resolution (model): a separate arrow `Ty.arr φ a b q` with a qualifier `q` in `Elab`, like the checker's `Fun`.

### The dictionary function of (Let-Sig-Dict) holds what the right-hand side holds

- Divergence: `let x : Show a => String = show y` with `y : a` from the environment elaborates to `λδ. δ.show y`. The closure holds `a`, while `⌈D_{Show a} →P String⌉ = ∅`, so the core (Lam) with regions is not derivable for it: the scheme translation of §2.1 gave dictionary arrows no qualifier.
- Cause: the region checker checks the source, where `x : String`; the dictionary function appears only during elaboration. It is second-class: every use of `x` applies it to dictionaries at once (Var-Dict), so it never escapes its scope and is harmless at run time.
- Resolution (document and model): `⟦·⟧` of a constrained `let` scheme carries the qualifier `q` of the dictionary arrows (§2.1), and elaboration takes `q` to be what the right-hand side holds. Typing by use later dropped the premise: a dictionary arrow is pure, so its call needs nothing live, and `Scheme.q` is no longer read. Lean: `Scheme.q`, `Scheme.tr`, `Elab.letSig` and the law `lamD`.

### Value qualifiers in Prelude schemes

- Divergence: in the checker a qualifier may stand on any type. `flat_map : ∀c d a b. (∀v. a^v → (m b)^(c + v))^c → ((m a)^d → (m b)^(c + d))^c` (`Prelude.fl`); likewise `map2`, `pure`, `iter`, `Seq.flat_map`, `Seq.each_effect`, `Seq.to_list` (`Seq.fl`). In `Elab` only the arrow had a qualifier ([separate source arrow](#the-source-arrow-was-a-reserved-constructor)), and the schemes of the hypothesis `Sugar` dropped the qualifiers of non-arrow types. `pure` had no scheme at all.
- Cause: in the Lean core only the arrow and `Eff` have a qualifier (`Ty.arrow`, `Ty.eff`), and `⌈m b⌉ = ⌈m⌉ ∪ ⌈b⌉`. A value of type `m b` cannot hold the continuation `c`, so a lazy instance whose result holds the continuation (`Monad (Eff r e)`, `Seq.flat_map`) does not type with a scheme without a qualifier.
- Resolution (model): the technique the core already uses for data with a hidden store (`formal/README.md`, simplification 16): a parameter of kind `CRow` on the type. `τ^q` is not added to the core; the core and T1–T3 and T4′ do not change.
  - **Translating a checker scheme into a model scheme.** The `Sugar` schemes are generated by this translation.
    1. `(T ā)^ρ`, where `T` is a type with a hidden store (`Eff`, `Seq`) or a class variable over containers (`m`, `f`), translates to `T ρ ā` (`appQ`): the value qualifier is the first argument, of kind `CRow`. Classes over containers range over `m : CRow → Type → Type`. For data without a store (`Option`, `List`, `Result`, `Errors`) the qualifier is dropped: it adds nothing to `⌈·⌉`. A value bound `a^ρ` on a variable of the scheme is `a`, and `(a, ρ)` is a value bound of the scheme (`Scheme.bd`), which (Var-Dict), (Method) and (Const) check at each instance (§2.4); a bound over a variable of a `∀` of a parameter, or on a type that is not a variable, is skipped, unless the parameter is lent (rule 8 below). `(A → B)^ρ` is `A →^ρ B`, and without `ρ` it is `cnil`; `ρ₁ + ρ₂` is `cun ρ₁ ρ₂`. The service and error rows of an arrow become the model's stage (`Seq.each_φ`, [the loop rule](#the-loop-rule-l-was-missing)).
    2. `∀v. a^v → …` on a parameter is instantiated with `v := a`: a value of type `a` reaches exactly `⌈a⌉`. Any other variable of a `∀` on a parameter stays a binder, `.all k t`.
    3. The `CRow` argument is invariant in the core: (≤-Cap) exists only for the arrow and `Eff`, and the qualifiers of `Elab` match exactly. So wherever the checker relies on qualifier subtyping, the model scheme takes a variable. A qualifier in a negative position (a parameter type, the result of a function parameter; for data and arrows alike) is a variable: a single checker variable stays itself at its first such occurrence, the others are fresh. A missing data qualifier in a positive position is a fresh variable (`nothing`, `empty`, `singleton`).
    4. In a positive position, every variable `q` that qualified negative positions is replaced by what those arguments reach, left to right through `cun`: for data `(T ā)^q` it is `q` and the variables of kind `CRow` and `Region` of `ā`, as elision (rule 6) and the checker's `live_atoms` count them, no type variable; for a function parameter `(…)^q` it is `q` and the fresh variables inside its type. A value that holds a function also holds what it returns.
    5. Binders: the class parameters, then the checker's `∀` in its order (implicit ones by first occurrence) without the instantiated and dropped ones, then the fresh variables in order of occurrence.
  - **Why `a` does not stand in the result of `flat_map`.** By rule 4 the `d` of the result `(m b)^(c + d)` is `d`: what the argument `(m a)^d` holds through a value of `a` is a use, which the stage that uses it keeps live, not something the result reaches. Under the capture discipline rule 4 counted `⌈a⌉` too, because the checker then grew `d` to the full reach of the argument: lazy `flat_map` over `Eff` with a resource from `scope` was rejected with "this value holds `a`", and so was `let bind_gen m k = flat_map k m` at `∀a b. Eff none none a -> (a -> Eff none none b) -> Eff none none b`. Checked again under typing by use: the checker accepts `bind_gen`, and rejects `scope { let r = open "x"; flat_map (fun x -> task { use_res x }) (task { r }) }` with `FLICK-G002`, a use after the scope, not by what the result reaches. So rule 4 counts what the checker counts, and `typ_effBind` asks only `⌈D⌉` and `⌈Q₁⌉` of the result.
  - **Schemes** (`Sugar.lean`): `flat_map : ∀m c d a b e. Monad m ⇒ (a →^c m e b) →P (m d a →^(c ∪ e) m ((c ∪ e) ∪ d) b)` (`bindTy`), `map2 : ∀f c d a b x g d'. (a →^c b →^g x) →P (f d a →^(c ∪ g) f d' b →^R f R x)` with `R = (c ∪ g) ∪ (d ∪ d')` (`map2Ty`), `pure : ∀f c a. a →P f c a` with the bound `(a, c)`, `nothing : ∀f a r. f r a`, `iter : ∀f d a. f d a →P Seq d a`, `Seq.flat_map` is `bindTy Seq`, `singleton : ∀a r. a →P Seq r a`, `empty : ∀a r. Seq r a`, `to_list : ∀d a. Seq d a →P List a`, `Seq.each_P : ∀c d a. (a →P^c Unit) →P (Seq d a →P^c Unit)` and `Seq.each_loop` at `R r e` ([the loop rule](#the-loop-rule-l-was-missing)), `from_result : ∀e a. Result (Errors e) a →R⟨none; e⟩ a` is the generated scheme (`Sugar.hFromResult`, [`from_result` in the core](#from_result-could-not-raise-in-the-core)). `pair`, `unc n` and `Seq.each_P` are model constants without a Prelude counterpart (§3, [the loop rule](#the-loop-rule-l-was-missing)).
  - **Sugar.** The row of a `do` block and of `for … yield` is the one its elaboration gives: `DoOk` is indexed by the container `m` and the element type, and `do_elab`, `gen_elab` and `T6a_do` give `∃q`. The premises take any rows.
  - **The model's `Eff`** is the nominal core type `Eff q b` with the constructor `MkEff : eff ∅ ∅ b {q} → Eff q b`, and `⌈Eff q b⌉ = ⌈q⌉ ∪ ⌈b⌉` through `tapp`; a lazy body is `MkEff (task …)` by the core rule (Task). An instance of a class over containers for data without a store is a type with a phantom `CRow` parameter that the fields do not mention; the source `Option` (`optTy`, `caseOpt`) stays without it.
  - **Generation.** The schemes of the exports of the language package's `Prelude` and `Flick.Seq`, and of `std`'s `Seq`, `Option`, `Result`, `List`, `ScopedRef`, `Resource` and `ScopedCache`, are produced by the translation above, and an inexpressible one goes to a skip list, empty for the language package ([generator coverage](#the-scheme-generator-translated-only-the-sugar-names)): `flick-model/src/translate/lean.rs` takes the checker's scheme (`builtins()`) of each module of its package and prints `formal/Formal/Elab/PreludeSchemes.lean` and `StdSchemes.lean` (`just formal-schemes`; the golden test `cargo test -p flick-model` compares the files with the checker). The "first occurrence" of rules 3 and 5 is in text order: the arguments and body of an arrow come before its qualifier. A value bound `a^ρ` is a bound of the scheme by rule 1 and takes no part in rules 3 and 4: `pure`, `fold`, `Some`, `Ok` and `Err` have one. A `def` takes the numbers of the method's class and of type constructors in order of occurrence. The hand-written forms `bindTy`, `map2Ty` coincide with the generated ones by `rfl` (the witness), and `eachSch` at `R r e` is the generated `Flick.Seq.each_loop`; `pair`, `unc n` and `each_P` stay hand-written.
- The checker is not affected. Lean: the schemes `Sugar`, `appQ`, `bindTy`, `map2Ty`, `DoOk`, `GenOk`; the lazy `pure`, `map2` and `flat_map` of the `Monad Eff` instance are derived by the core rules under the `Sugar` schemes (`typ_effPure_tr`, `typ_effMap2_tr`, `typ_effBind_tr`, `LazyEff.lean`). The hypothesis `RootTy` for them is a consequence rather than an assumption about the program.
- Value bounds in the core ([value bounds in the core](regions.md#value-bounds-in-the-core)): `⟦·⟧` turns a bound `(a, ρ)` into the fact `Outlives ⌈⟦a⟧⌉ ⌈⟦ρ⟧⌉` of the scheme, `Facts.bnd i ⌈⟦ρ⟧⌉` for `a = αᵢ` (`trB`, `trBd`, `trS`, `CoreTy.lean`), and the signature declares the globals of constants and the fields of methods with these facts (`Real.const`, `Real.meth`). The laws `var`, `const` and `meth` derive the core's (Inst), `Scheme.Holds`, from the premise of the source: what `t` shows is what `⌈⟦t⟧⌉` reaches (`trT_reach`; `holds_trS`, `holds_trBd`, `has_meth`). (Let-Sig) types the right-hand side under the facts of its scheme. A scheme without variables keeps its bounds out of the core (`trFacts`): it has no instance to check them at, the source checks them at each use, and (Let-Mono) binds it without facts. The sugar elaborates no `pure` of its own (`pure e` of a group is `map2`), so `do_elab` and `T6a_do` are unchanged; a block that ends in `pure e` meets the bound in the premise `DoOk.ret`, as the witness does at `Unit` and `∅` (`doOk_pure`).

### Structural and primitive dictionaries are families indexed by type

- Divergence: (Struct) gives `struct_C d̄` for `C τ` with fields `τ₁ … τₙ`, and `struct_C : D_{C τ₁} →P … →P D_{C τ}`. The number of arrows and `τ` depend on the record, so in λFlick⁺ this is not one constant with a scheme but a family `struct_C^τ`: the body for `{a, b}` compares the fields `a` and `b`. Likewise `prim_p` is the dictionary of a constraint `Q` that (Prim) solved with the label `p`. The term `struct_C d̄` (as §2.2 then wrote it) and `Dict.strct C` in Lean did not contain `τ`, and a core global cannot be chosen from the term alone.
- Cause: the runtime builds a structural dictionary dynamically, `structural("Eq", dicts)` (`runtime/src/core/data.ts`), and takes the labels from the value; a typed core cannot do that.
- Resolution (model), superseded by the next entry: elaboration into the core was a relation `Tr` that chose the global `N.strct C τ` (`N.prim p q`) together with the type, with the law `strct` taking the global of the record `τ` from its premise. Choosing by type breaks the run, so the type is now part of the term.

### The structural dictionary term carries its type

- Divergence: with the global chosen by type as in the previous entry, the term `struct_C d̄` does not show the type. Typing determines the record type, but not always: `let y = (struct_Def (I_Int)).def in 0` types for any record `τ` with fields `[Int]`, for example `{a : Int}` and `{b : Int}`, and elaborations with different `τ` are different programs whose global bodies the model does not relate. Let an instance `J` have the superclass `Def {a : Int}` with slot `struct_Def I_Int`. Then `J.$slot` and the slot are `≈`, but the body of `J` takes the global for `{a : Int}`, while the elaboration of the slot may take the one for `{b : Int}`. Its `def` body may fail (`todo`), and two `≈` terms have different results: `load_rel` is false for any `load` that chooses the elaboration, and so is T6(b) for the core. The same holds for `prim_p`: the global `N.prim p q` is chosen by the constraint `q`.
- Cause: the dictionary term had no type, and "a typed position fixes `τ`" holds only for the type of the whole term, not for its dictionaries. In addition, an instance body names the global `N.strct C τ` with the instance's variables, while a closed derivation of the same constraint names it with `τθ`; these are different globals even when the choice is unique.
- Resolution (model and document): a structural dictionary carries the record type, `struct_C^τ`, and a primitive one carries its constraint, as `prim_Q ℓ̄` of §2.2. Elaboration is a function of the term. `≈` has the rules `struct_C^τ ≈ struct_C^{τθ}` and `prim_Q ℓ̄ ≈ prim_{Qθ} ℓ̄`: the runtime erases the type (`structural` takes the labels from the value), so the run requires the bodies of the globals `N.strct C (τθ)` and `N.strct C τ` to agree (a hypothesis about bodies, like `RootTy`). Lemma 6.1 and T6(b) are unchanged: `closed_rep` relates a dictionary before and after `θ` by the new rules. The checker is not affected: its `Dict::Structural` stores no type, which is correct because the runtime does not read it. Lean: `Dict.strct C τ`, `Dict.prim p q`, `Eqv.strctSub`, `Eqv.primSub`, `TrD.strct`, `TrD.prim`.

### Slot rules of equivalence take closed derivations

- Divergence: `(I d̄).$slotᵢ ≈ sᵢ[δ̄ := d̄]` held for any `d̄`. If `sᵢ` does not mention `δⱼ`, then `dⱼ` disappears on the right but is evaluated on the left: for a diverging or stuck `dⱼ` the left side has no value and the right side has one. So `≈` did not preserve the result, and through `trans` with such an intermediate term it also related typed ends: an induction on `≈` for "`≈` dictionaries give one value" breaks at `trans`. For typed ends this is not a counterexample, but the proof would then need normalization and confluence of slot rewriting, which the mechanization avoids.
- Cause: the rule was written by substitution, while its meaning comes from evaluation. Lemma 6.1 applies both slot rules only to closed derivations of the arguments (`slot_ok`).
- Resolution (model and document): in the slot rules `d̄` are closed derivations. Lemma 6.1, Lemma 6.2 and T6(b) are unchanged. For closed derivations the arguments evaluate, and then every `≈` rule preserves the set of values of a dictionary; the induction on `≈` goes through without typing intermediate terms. The checker is not affected: `≈` is needed only by the proof. Lean: the `Ent` premises of `Eqv.instSlot` and `Eqv.strctSlot`.

### Equivalence relates open dictionaries

- Divergence: §4.2 defines `≈` on closed dictionary terms, but T6(b) also compares dictionaries under the `λδ̄` of rule (Let-Sig-Dict), and these are open; the Lean `Eqv` is defined on all terms. An open pair may be related through `trans` with an intermediate term that does not evaluate. The run compares dictionaries by value, and only a closed dictionary has a value. Reducing `≈` to closed pairs works if the instance slot rule relates closed terms: `sᵢ[δ̄ := d̄]` is closed only if the slot `sᵢ` names only the givens `δ̄`. K7 says this only about superclass slots, while the slot list of `Inst` may be longer.
- Resolution (model): `≈` is the congruence closure of its closed pairs (`DSim`, `eqv_dsim`). Slots name only givens (`SlotsBelow`): this follows from the closedness of instance bodies (`RootTy`) and their shape (`RealRun`), with no separate hypothesis (`slots_below`). The checker is not affected.

### Typing the whole term does not type its dictionaries in the empty context

- Divergence: `load_rel` gets `Has [] [] e t φ` for both terms, that is the core typing of the whole elaboration. A base pair of the run needs the typing of every closed dictionary in the empty context at stage `P`: only then is a step inside the dictionary pure. A dictionary may stand under a binder, and its typing cannot be obtained from the typing of the whole term without strengthening the context and changing the stage in the core.
- Resolution (model): in the target with a run (`runTarget`), `Has` is the core `Has` together with the typing of a dictionary by the laws of `Target` (`DTyp`, `RHas`); the laws give both. `load_rel` takes the typings of the dictionaries in the holes of a skeleton ([the dictionaries of a closed dead arm](#the-dictionaries-of-a-closed-dead-arm-need-not-be-typed)). `T6b_core` takes `RHas` for both fillings; T6(a) for the core (`T6a_core`) is unchanged. The checker is not affected.
- `RHas` of closed fillings is derived rather than taken as a premise. `T6a_close` is T6(a) with closed givens: a derivation under `Δl, Δ`, where `Δ` is closed by the types `θ` and by closed dictionaries `ρ` down to constraints without variables, has type `τθ` under `Δl θ` in any target, with the givens `Δ` replaced by dictionaries. For a skeleton whose holes stand outside dictionary abstractions (`Tm.Skel`), closing a filling is the same as filling with closed dictionaries (`fill_dsubst`). From this follows `witness_T6b_open`: T6(b) on the witness under givens, without premises about typing. It relies on [structural dictionaries typed at any instance](#structural-dictionaries-were-typed-only-at-their-own-record-type). Lean: `Elab/Close.lean`, `Elab/CloseTy.lean`, `Witness/Consts.lean`.

### Record patterns read dictionary fields without evaluating them

- Divergence: in the core `Tm.field` also reads a field of a dictionary record `drec`, so the pattern `rfield` matches a dictionary too, and the fields of a dictionary are arbitrary pure terms, not values. Matching inspects their shape without evaluating them. A typed program does not do this: a dictionary type is not a record type.
- Resolution (model): the relation `Rel` (`Cg`) places no base pairs inside `drec` (index `true`), so matching related values gives related results even without typing. The core does not change.

### Structural dictionaries were typed only at their own record type

- Divergence: the laws `strct` and `prim` of `Target` and `DTyp` gave `struct_C^τ` a type only at `τ` itself, and `prim_q` only at `q`. Closing the givens ([typing dictionaries in the empty context](#typing-the-whole-term-does-not-type-its-dictionaries-in-the-empty-context)) substitutes types `θ`, while a dictionary term stores its type ([typed dictionary terms](#the-structural-dictionary-term-carries-its-type)) and is unchanged by type substitution. Let `Δ = [Eq a]`, `d = struct_Eq^{x:a} δ₀`, `θ: a := Int`, `ρ₀ = I_EqInt`. Then `d[ρ] = struct_Eq^{x:a} I_EqInt`: the function expects `D_{Eq a}` but gets `D_{Eq Int}`. There is no `DTyp` for this term, and the dictionaries of the closed filling had no typing: for a non-identity `θ` the claim about closed fillings was false in the model.
- Cause: the law fixed the type. In the core the global `N.strct C τ` has a closed scheme `∀k` (`Real.strct`), and the run erases the type (`Eqv.strctSub`, `primSub`): the term is usable at any `τθ`.
- Resolution (model): the laws `strct` and `prim` and `DTyp` take any instance `θ` of their type, `struct_C^τ : D_{C τ₁θ} →P … →P D_{C τθ}` and `prim_q : D_{qθ}`, as the law `inst` takes any `σ`. The core proves them through `has_glob` at `θ`. The run (`DSim`, `eqv_sem`, `DTyp.core`) does not depend on the type and does not change. The checker is not affected: `Dict::Structural` stores no type. Lean: `Target.strct`, `Target.prim`, `DTyp.strct`, `DTyp.prim`, `has_strct`, `has_prim`.

### Closing the premises of a refined arm needs its typing before the closing

- Divergence: T6(a) with closed premises closes the types by `θ` and the premises by closed dictionaries `ρ`. Under `θ` the problem of a GADT arm may have unifiers in the core and no derivation in the source, which compares rows and captures as written (`cun cnil cnil` against `cnil`). The closed dictionaries have the closed types, not those the arm was elaborated at.
- Resolution (model): the law `caseK` of `Target` takes the arm typed under the most general unifier of the open problem, before the closing, and gives the closed arm. In the core each unifier of the closed problem, after `θ`, is one of the open problem, so `⟦θ_arm⟧` followed by it; the body typed under `⟦θ_arm⟧` is typed under it (T1), and then its closed premises are substituted (L2). Lean: `Target.caseK`; `has_caseK` (`Elab/CoreCaseK.lean`), `Tr.dsubst` (`Elab/CoreDSubst.lean`), `Unify.most` (`Elab/CoreUnify.lean`); `T6a_close` (`Elab/Close.lean`).

### The dictionaries of a closed dead arm need not be typed

- Divergence: `RHas` asked every dictionary of a term to be typed (`DOk`). After the closing a dead arm may hold a dictionary built for the types of the open problem from closed dictionaries of other types. With `C a ⇒` around and `a := List Int` in the arm, the arm builds `I δ` for an instance `I : C (List x) ⇒ D (List x)`; under `a := Bool` it holds `I I_{C Bool}`, which has no typing. The arm is never run.
- Resolution (model): `load_rel` relates two fillings of one skeleton by `≈` dictionaries typed in the holes; the rest of the two terms is the same and needs no typing (`fill_cg`). `RHas` types a dictionary term only, and `Exprs.Ok` of a target carries the typings of the dictionaries in the holes, which `T6b_target` gets from the closed derivations (`closed_typed`). Lean: `Target.load_rel`, `Target.exprs` (`Elab/Run.lean`); `fill_cg`, `RHas` (`Elab/CoreRun.lean`); `T6b_target` (`Elab/Close.lean`).

### `from_result` could not raise in the core

- Divergence: the witness of the hypotheses (`formal/Formal/Elab/Witness/`, see `formal/README.md`) has to give `from_result : ∀e a. Result (Errors e) a →R⟨none; e⟩ a` the body `match r with Ok x → x | Err e → raise e` (§3.3, `core.md` §1.4). In the core this did not type. The source stage `R` carried no rows, and `⟦R⟧ = rt ∅ ∅` forbade any `raise`. In addition, the core (Raise) adds to the error row what the error reaches: for `Errors e` that is the atom `e`, which neither a closed row nor the row variable `e` covers.
- Cause: the model collapsed the service and error rows of stage `R` into one stage without rows, while the core types errors by rows of atoms.
- Resolution (model): the source stage is `R r e`, its rows of services and errors written as types (`Stage` and `Ty` are mutual, `Ty.ind` is their induction): a row variable, `cnil`, a named element `rnm c t` (the row `{t}` of one service or error type `t` with constructor `c`) or a union `run r r'` (`ρ₁ + ρ₂`). `⟦R r e⟧ = rt ⟦r⟧ (errT ⟦e⟧)`, a stage term of the core, with `errT t = t + caps ⌈t⌉ + Errors t`. `⟦r⟧` is a row term: a row variable of the source is one of the core, `rnm c t` the element `rnm (N.con c) ⟦t⟧`, the name `c` at the argument `⟦t⟧` with the atoms an error of `t` reaches (`Row.err`), `run r r'` the union of both sides. `errRow t = asRow t ∪ ⌈t⌉` is what the first two parts stand for: the atoms that the errors of `e` reach. The element `Errors ⟦e⟧` (`Names.errors`) is the error `from_result` raises. An earlier version put every name in the row (`allNames`). Rows now keep the arguments of their names, and a substitution maps a name at one argument to the name at the substituted argument; the set of every name at every argument is not kept by a substitution, so the row names exactly the errors of `e` and `Errors ⟦e⟧`. The atom `e` that (Raise) adds for `Errors e` is in `errRow ⟦e⟧`, so `from_result` is one constant at the generated scheme `∀e a. Result (Errors e) a →R⟨none; e⟩ a` ([generator coverage](#the-scheme-generator-translated-only-the-sugar-names), `Sugar.hFromResult`), its body `match r with Ok x → x | Err e → raise e` is typed at every `e` (`typ_frBody`), and `e?` takes it at the error row `ε` of the type `Result (Errors ε) a` of `e`, whatever that row is (`tryResult_elab`, at the stage `R⟨none; ε⟩`). The qualifier of a translated `R r e` arrow counts the variables of its rows, as `⌈·⌉` of the source does (`Stage.qual`); a `P` arrow translates as before (`trT_arr`). An earlier resolution, without `errRow`, made `from_result` a family `from_result_n` over single error types (`frSch`) and narrowed the error row of `?` to one error type; both are gone. T6(a) and T6(b) keep their statements over these stages. The checker is not affected. Lean: `errT`, `errRow`, `trStageT`, `trStage`, `Stage.qual`, `Sugar.hFromResult`, `frBody`, `typ_frBody`, `tryResult_elab`.

### Source `Int` translated to a nominal type without operations

- Divergence: `⟦Int⟧` was `adt "Int"`, a type without constructors, and the `Eq Int` instance had no real body: the core had no comparison of `Int`.
- Resolution (model): the core has a constant `intEq : Int →P Int →P Bool` with a pure step on two literals (the only change to the core; T1–T4 and T4.3 were re-proved). The source `Int` is the reserved constructor `con 4` (`intTy`), as `Bool` is `con 2`, and `⟦Int⟧ = base int`. The body of `eq` of the `Eq Int` instance is `intEq`. The checker is not affected. Lean: `Const.intEq`, `PHead.intEq`, `canonical_int`, `trT_int`.

### A polymorphic parameter has no constraint in the model

- Divergence: §0.1 allows `∀ᾱ. τ` as the type of a dictionary record field and of an arrow parameter, the latter also with a constraint (`(∀a. Show a ⇒ a → String) → String`). The Lean core has dictionary fields with schemes and constraints (`Ty.dict`, `Sig.dict`, `Typ.dcons`), and a parameter of type `∀ᾱ. τ` without one (`Ty.all`).
- Cause: `Ty.all` is a type, and a type holds neither the facts of a scheme nor a dictionary. The source (`Elab.Ty`) has no dictionary type to write such a parameter with.
- Resolution (model): `Elab.allLam`, `Elab.allVar` and `Elab.varAll` are (∀I) at a lambda, (∀I-Var) and (Var) at an instance of `core.md` §2.3, and T6(a) covers them through the laws `allLam`, `allVar`, `varAll` of `Target`. A pure argument that is not a lambda or a variable is written `let g = e in f g`. A constrained parameter stays out of the model and of the schemes: the generator skips it with `rank`.

### The scheme generator translated only the Sugar names

- Divergence: `flick-model/src/translate/lean.rs` translated the 11 names that `Sugar` uses and failed on a scheme with a row outside an arrow, a tuple, a record, or a context beyond the class. The other exports of `Prelude`, `Seq`, `Option`, `Result` and `List` were not checked against the model.
- Cause: the translation of [value qualifiers](#value-qualifiers-in-prelude-schemes) was written for the sugar schemes and did not say what to do with rows outside an arrow, tuples, records and contexts.
- Resolution (model): the generator translates every export of these modules that has a scheme into a `def` of `PreludeSchemes.lean`. Inexpressible schemes do not crash the generator; they become a line `-- skip M.x (category)` at the end of the same file. Additions to the translation of [value qualifiers](#value-qualifiers-in-prelude-schemes):
  1. An arrow with rows `{r; e}` is at the stage `R r e`, so `->{r; e}` is `.R (.var i) (.var j)` and its row variables are binders of the scheme (`traverse`, `Seq.each_effect`). A row is a variable, `.cnil`, a named element `.rnm c t` (the row `{t}` of one service or error type `t` with constructor `c`) or a union `.run` (`ρ₁ + ρ₂`); `{S₁, …, Sₙ | r}` is the union of its elements and its tail, so `timeout` is at `R r ({TimeoutError} + e)`. The rows of `Eff` are dropped: `(Eff r e a)^q` is `Eff q a`, a type with a hidden store, like `Seq`. The model's `Eff` runs with empty rows.
  2. A row may be an argument of another type (`Errors e`, `Exit e a`, `FieldCodec none a`, `FieldCodec (rd + r) a`): it is written as in rule 1 and is data like any argument. `from_result` is no exception: its `e` is the argument of `Errors e` and the error row of its stage, and the model takes the generated scheme as it is ([`from_result` in the core](#from_result-could-not-raise-in-the-core)).
  3. The classes of all constraints are `Scheme.ctx`, that is the dictionary arrows of §2.1; the method's class comes first, and its parameter is the first binder. A variable of kind `Type → Type` is a variable over containers in the sense of rule 1, also outside methods (`bind`).
  4. A tuple `(a, b, c)` is `tup (tup a b) c`, like `nest` in `Sugar`. A closed record `{ℓ̄ : τ̄}` is the nominal type `rec_ℓ̄ τ̄`, with fields in label order. Their qualifier is dropped: they are data without a store (rule 1). A capture row `{a, b | c}` is the qualifier `a ∪ b ∪ c`.
  5. In rule 4, a function parameter with a fresh qualifier variable reaches the fresh variables inside its type, without that variable itself (otherwise `bind` would get `'0 ∪ '0`).
  6. Elision, as the checker reads a signature (flick-core `regions/live.rs` `elide`): the row of each runtime arrow gets `Live` of what its parameter and the parameters of the stages before it reach, the variables of kind `CaptureRow` and `Region` only (a type variable is no use). `Live C` is the capture row `C` in the row, ending in `.cnil` (`.run (.cun C .cnil) r`), so that `Ty.Keeps` reads one capture variable as a capture row and not as a row variable; in the core it is `Row.ofCaps ⌈C⌉`, the `Live C` of `Stage.use`. `Seq.each_effect` is `(a →R⟨r; e⟩^c Unit) →P (Seq d a →R⟨Live (c ∪ d) + r; e⟩ Unit)`. The rows of `Eff` are dropped (item 1), and with them its `Live`.
  7. Skip categories: `rank`, a `∀` on a parameter with a context ([a polymorphic parameter has no constraint in the model](#a-polymorphic-parameter-has-no-constraint-in-the-model)); `other`, everything else (an open record, `Symbol`, a row element that is not a constructor).
  8. A region parameter of a scheme is a type variable, which rule 6 keeps live as it keeps a capture row; a constraint that passes no dictionary (`Outlives`, `Provided`, `Detached`, `NoControl`) vanishes, as under ⟦·⟧. A region `t` of the `∀` of a parameter that alone bounds the parameter of that `∀`'s arrow lends it (`regions.md` §2.1, leases): `(∀t. a^{t} →{r; e} b)` is `(∀t. lease t a →R⟨Live t + r; e⟩ b)`, and `(Option a)^{t}` is `lease t (Option a)`. A variable of a lease used at the type of the value it lends elaborates as the program's reader applied to it, (Lease) of `Elab` (`Prog.lease`): the reader is `leaseGet` of the core, `Lease s t →R⟨Live s⟩ t`, so the callback's `Live t` is what lets its body read the value.
- The golden test (`translate::lean::tests`) compares the file with the checker and checks that every export of the modules is a `def` or a skip line: a new name without `just formal-schemes` breaks the test. The schemes of the 11 `Sugar` names did not change, and the witness's `rfl` still holds. No export of the language package is skipped; of `std`, the constructors of scoped values whose acquisition is a `∀` with `Provided` are (`rank`). In the language package the eight `Prelude` exports first skipped as `row`, `parallel_results` and `parallel_exits` (`Errors e`, `Exit e a`), `timeout` (`->{r; TimeoutError | e}`) and the field codecs (`field`, `optional_field`, `field_effect`, `on_missing`, `on_missing_effect`), are `def`s since a row may have named elements and unions and be the argument of a type.
- In the core these rows meet rules that take rows with variables (`formal/README.md`, simplifications 1, 7, 8 and 22). An `x`/`_` arm of `try` catches all of the raised row `ε_b`, its row variables and atoms too, and (Handle) asks `ε₀ ⊆ names ∪ H ∪ ε'`. An obligation `Provided r ϱ` over a row variable `r` is the row element `obv r ϱ` (`Elem.obv`), which a substitution turns into the obligations of what `r` stands for; `provide` lets it through only when its outputs are named and give no service (`Stage.ObOut`). `Layer.merge` joins outputs that are row variables: the model drops the disjointness of outputs, which soundness does not need and which an instance of a row variable does not keep, so there it accepts more than the checker, which rejects outputs that share a name it sees (`FLICK-E004`).

### The constants of `for` were the library's

- Divergence: the constants of Γ₀ that `G` and `L` elaborate `for` to (§3.2), `Seq.flat_map`, `Seq.singleton`, `Seq.empty`, `Seq.to_list` and the loop `Seq.each_loop` read from `Seq.each_effect`, were functions of the module `Seq`, which moved to `std` with the Prelude boundary (`docs/architecture/prelude-boundary.md`). The reference model translated a lazy comprehension to those globals, so a program of the language alone, with no `std`, did not type in the model (`no type for Seq.flat_map`), although the compiler and every backend run it: the IR's `Generate` and `Each` call no library function.
- Cause: the rules named the library's functions for the semantics of syntax, and the scheme generator read modules by bare name from the process's built-in modules.
- Resolution (model, Lean, language package): the language's internal module `Flick.Seq`, which already holds what a range compiles to (`seq_from`, `seq_range`, `seq_range_to`, `seq_to_list`), also holds `flat_map`, `singleton`, `empty` and `each_effect`, with the schemes and runtime bindings of `std`'s functions of the same names (`each_effect`'s Go binding moved to the language's table). The model reaches them in the module of the role `seq_to_list` (`flick-model/src/translate/collection.rs`); a `limit` of a lazy `for`, which only the fusion of `std`'s `Seq.take` makes, is a call of the role `seq_take`. The generator reads two groups, each module checked to be its package's: the language package's `Prelude` and `Flick.Seq` into `PreludeSchemes.lean`, and `std`'s `Seq`, `Option`, `Result` and `List` into `StdSchemes.lean`; no rule names the latter, whose schemes and elision theorems (`Live/ElideStdSchemes.lean`) keep testing the translation on a library's signatures. `Sugar` takes `PreludeSchemes.Flick.Seq.*`, whose schemes are those of the former `Seq.*`, so the witness's `rfl` still holds. Test: `language_only::ranges_and_comprehensions_run_without_std` (`flick-model/tests/model/language_only.rs`) runs ranges, strict and lazy comprehensions and `for … do` with every implicit package empty, in the model and on the VM.
