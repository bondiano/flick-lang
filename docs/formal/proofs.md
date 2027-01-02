# Proofs: statements over the pure, total domain

Status: **contract** (RFC #647, #641). Phases 1–6 are implemented: §1–§9 hold in the checker, and §11 states what Lean proves of them. §12 is about function contracts: what Lean proves of their arithmetic. Each rule says where it is checked. The checker of optimizer rewrites uses the same kernel: [`rewrites.md`](rewrites.md).

References as in [`core.md`](core.md). Paths are relative to `flick-core/src/`.

## 0. Scope

| Form | Meaning | Section |
| - | - | - |
| `proof name params where goal = proof` | a checked statement, erased from the program | §1 |
| `equal l r`, `holds p`, `same_type A B` | the goals | §2 |
| `PureTotalV1` | the values a statement is about | §3 |
| `refl`, `symm`, `trans`, `cong`, `funext`, `match`, a premise, `let` | the rules | §4 |
| T080–T084 | how a proof fails | §5 |
| `law name params where goal` | what every instance of a class satisfies | §9 |
| `proof name where lawful C T = { … }` | the laws of `C` proved of the instance `C T` resolves to | §9 |
| `proof name where lawful C T from d = { … }` | the laws of `C` proved of the dictionary the value `d` holds | §9 |

## 1. Proofs are opt-in and erased

- `proof` is a contextual word: a declaration starts with it only when a name follows (`syntax/parser/proofs.rs`). Outside that position `proof`, and the names of goals and rules, are ordinary names (`tests/check/pass/proofs/ordinary.fl`).
- A proof is checked with its module and gives no runtime code. The lowering of the module ignores it (`ir/lower/mod.rs`), and its parts are lowered apart, for the checker only (`ir/lower/proofs.rs`).
- Code without proofs is checked as before. A proof adds no obligation to the definitions or calls around it, and analyzes nothing it does not name.
- A proof is checked only in a module that checked without errors (`project/load/checking_core.rs`). A module with errors gives no evidence.

## 2. Statements

- **Rigid quantification.** The type variables written in the parameters, and in a `same_type` goal, are rigid (skolems): the statement holds for every type they stand for, and is never checked at a convenient instance (`types/proof_decls.rs`, `statement_variables`). Value and function parameters are arbitrary values of the domain.
- **Goals.**
  - `equal l r`: `l` is inferred, then `r` is checked against its type, which the statement records.
  - `holds p` is `equal p true` for `p : Bool`.
  - `same_type A B` compares two types. When neither side holds type-level
    data, a call, a record or a row, the compiler's own type equality
    compares them.
    Otherwise the sides are kept as written, and the goal carries conversion
    evidence (`logic/conversion.rs`):
    - the checker's own reduction of each side, step by step: each call of a
      `type let`, `match` arm, `if` branch, operator result and result of a
      symbol primitive;
    - the equation of each `type let` those steps call, with a digest of its
      checked body;
    - the aliases the checker sees through.

    The kernel reduces both sides again with its own reducer
    (`logic/conversion/reduce.rs`), over those equations alone. It accepts
    `refl` only when:
    - every equation is the one its digest names;
    - its steps are the evidence's, one for one;
    - the two normal forms are the same type.

    The outcomes:
    - Two calls that wait are the same only when they are the same call.
    - A forged branch, operation, primitive or equation is `FLICK-T083`.
    - A primitive outside its domain is `FLICK-T082`, before any
      reflexivity.
    - A reduction past its budget is `FLICK-T084`.
    - Different normal forms of data are `FLICK-T080`. Ones that still
      wait, or that only a law of the checker relates (a projection such as
      `Errors {; E}`, a function with effects, a type with captures), are
      `FLICK-T081`.

    The kernel has its own operations on records (`Row.MapTypes`,
    `Row.FilterKeys`, `Row.RenameKeys`, `Row.Labels`, `Row.Lookup`,
    `Row.HasKey`, `Row.Overlay`) and on rows (`Services.HasName`,
    `Errors.HasName`), in `logic/conversion/rows.rs`. Before it compares
    two normal forms, it unfolds their aliases and brings each row to one
    form: its elements sorted and each once, a mask applied to a known row.
    So `WithoutLog {Clock, Log}`, with `WithoutLog r = {-Log | r}`, is
    `{Clock}`, and `Patch Int` stops outside the domain of `Row.MapTypes`
    (`FLICK-T082`) on each side before any reflexivity.

  Any other goal is `FLICK-T083`.
- **Premises.** A parameter `(h : equal l r)` or `(h : holds p)` is a premise: a proof of that equation the body may use. It is part of the statement, so the statement claims the goal only where its premises hold. A `same_type` premise parses but is `FLICK-T082`: a premise is an equation of values.
- **The proof is typed.** It is an ordinary expression whose rule names have types of their own, indexed by the type of the equation they prove:

| Rule | Type |
| - | - |
| `refl` | `Proof a` |
| `symm` | `Proof a -> Proof a` |
| `trans` | `a -> Proof a -> Proof a -> Proof a` |
| `cong` | `(a -> b) -> Proof a -> Proof b` |
| `funext` | `(a -> Proof b) -> Proof (a -> b)` |

  The body is checked against `Proof τ`, where `τ` is the goal's type. `Proof` belongs to no module a program can name (`logic::RULES`). Captures play no part in it (`types/variance.rs`), since the logic does not read them. Type errors in a proof are ordinary type errors.

## 3. The domain `PureTotalV1`

A statement is about the values of this domain: computations that end, without effects, over the following types and terms.

- **Types:**
  - rigid variables;
  - pure arrows;
  - `Bool`;
  - data types whose declarations do not name themselves, through their fields or through other types (`types/proof_data.rs`, `recursive`).

  - lists of types of the domain, which are finite. `List` is the one recursive type.

  - tuples of types of the domain.

  Effects, records, unknown types (metas), applied type variables and types with errors are refused (`FLICK-T082`).
- **Terms**, from the checked IR (`logic/term.rs`):
  - variables, literals, `fun`, application at the pure stage;
  - constructors, tuples, `match` without guards (tuple patterns too), `if`;
  - lists written out, before another list or alone (`[x, y] ++ rest`), and their patterns. `++` after a list that is not written out is refused, because it is an operation of the host;
  - `let` of a name.

  - a definition or a method the statement names, once admitted (§6).

  Every other form is refused with its reason, never read as something else: a primitive operation, a mutable variable, a loop, a runtime computation.
- **Function parameters** stand for total functions of the domain at every stage. This is the interpretation of the statement, not a claim about the program's own functions.
- **Equality** is logical: the same constructor with equal fields, equal literals, and functions equal at every argument (§4, `funext`). It is not `Eq`, `==`, `TypeEq` or identity of representation.

## 4. Rules

The body elaborates to a finite certificate (`logic/cert.rs`). The checker decides it against the goal (`logic/check.rs`), computing by normalization by evaluation (`logic/eval.rs`): β, ζ (`let`) and ι (`match` on a constructor or a literal). A variable stays unknown, and a `match` on it stays as it is.

| Rule | Proves | When |
| - | - | - |
| `refl` | `l = r` | `l` and `r` have the same normal form, up to the names of bound variables |
| `symm p` | `l = r` | `p` proves `r = l` |
| `trans m p q` | `l = r` | `p` proves `l = m` and `q` proves `m = r` |
| `cong (fun x -> e) p` | `l = r` | `p` proves `a = b`, stated by a premise or a `let`, and `e[a/x]`, `e[b/x]` have the normal forms of `l`, `r` |
| `funext (fun x -> p)` | `f = g` at `A -> B` | `p` proves `f x = g x` for a fresh `x : A` |
| `match v with \| C xs -> p …` | the goal | `v` is a variable of the statement of a data type, a tuple or `Bool` and not split yet; each constructor has one arm, or a final `_` arm covers the rest; a base type, such as `String`, has no cases, so its split needs the `_` arm; in each arm `v` is `C xs` for fresh `xs`. A list has the constructors `[]` and `[x, ...rest]` |
| `h` | `l = r` | `h` is a premise, or a proof a `let` named, of the same normal forms |
| `let h = p` then `q` | the goal | `p`'s equation is written by its rules (a premise, a lemma, `symm`, `trans`), and `q` proves the goal with `h` |
| `name args` | the lemma's goal of `args` | `name` is a proof of this module before this one, which checked; `args` give a value of its type for each parameter and a proof of each premise, in its order, and the lemma's type variables stand for one type each in every use (`types/proof_lemmas.rs`); its instance is the goal with definitions folded (exact subject) |
| `self args` | the proof's own goal at `args` | `self` is the proof itself, and one list parameter is the same in every use: the argument there is the rest of it, or the rest of a rest, which a `match` above gave (`logic/check/induction.rs`) |

- There is no η in normal forms: `fun x -> f x` and `f` are equal only by `funext`.
- **Lemmas are typed.** The checker settles the types of `args`, as Lean's `check` demands of a lemma (`FLICK-T003`, `tests/check/fail/proofs/lemma_types.fl`). The comparison of terms alone would not do: a proof that every `o : One` is `One` used at `true` and at `false` would prove `true = false`.
- **Lemmas are exact.** A lemma's instance is compared with the goal by β, ζ and ι with every definition folded. So a lemma about `flat_map` of `Monad Option` closes no goal about another definition, even one with the same body (`tests/check/fail/proofs/lemmas.fl`). A proof names only proofs before it and, at a shorter list, itself. One that failed is no lemma: the proofs of a module form no cycle.
- **Induction.** The hypothesis is the whole statement at a shorter list, with the other parameters free. So `reverse_onto ([x] ++ done) rest` may use it at a longer `done`. The type variables stand for themselves in it: the hypothesis is at the statement's own types. Its premises are proved at each use, as a lemma's are. What the kernel checks is the argument, not the equation: a use at the list itself, at a longer one, at the rest of another parameter, or at two parameters by turns is no certificate (`FLICK-T083`, `tests/check/fail/proofs/lists.fl`). The suggestions of an editor never offer it.
- `refl` reads no claim: a certificate is the tree of these rules, and the checker trusts no part it did not check.

## 5. Outcomes

| Outcome | Code | Meaning |
| - | - | - |
| proved | — | the certificate checks |
| disproved | `FLICK-T080` | the two sides normalize to different constructors or literals, or a `same_type` compares different type constructors |
| unproved | `FLICK-T081` | the rule leaves the sides different; the message shows them. The statement may be true. |
| outside the domain | `FLICK-T082` | the statement names a form or a type §3 refuses |
| no certificate | `FLICK-T083` | the body is no tree of §4's rules, or a rule does not apply: a split of what is no variable, a case split twice or missed, `funext` of a non-function, a fact not written |
| budget | `FLICK-T084` | normalization took more than its steps (200 000) or depth (400). Nothing is proved. |

A split that misses a constructor is usually reported first by the ordinary check of `match` (`FLICK-T009`); either way the proof gives nothing. The budget is the same on every platform: a proof that checks natively checks in WASM.

Checked by: `logic/tests.rs` (each rule and each failure on hand-built statements), `tests/check/pass/proofs/`, `tests/check/fail/proofs/`.

## 6. Definitions

A statement may name the definitions of its module and of the built-in modules, and the methods of their instances. Each one is admitted before any proof is checked (`logic/defs.rs`):

- **Bodies.** A body is read from the IR the module is compiled to (`ir::lower` of the module; the built-in bundle for the core). It goes through the same strict extraction as a statement (§3). For a method, this is the method of the instance its dictionary resolves to: the instance the checker chose at that use, or a superclass field of one, followed through `InstanceInfo.supers`.
- **Closure.** Admission covers everything the statement, its premises and its proof name, and everything those bodies name in turn. It does so whether or not a computation reaches it. A cycle anywhere in that closure is refused: a `rec` group, a helper that calls back, and a definition that calls itself in any way but the next one.
- **Structural recursion.** A definition may call itself when one of its parameters is a list and every call passes there the rest of that list, which a `match` of the parameter gave (`logic/recursion.rs`). The check reads the calls of the body, through other names of the list and a `match` of a tuple of parameters, and wherever a call stands. A call at a value a function returns, at the rest of another parameter, two elements on (`[_, _, ...rest]`), or without that argument is refused (`FLICK-T082`). An empty effect row is no witness of termination, so none is asked for.
- **Refused:**
  - foreign code, including `foreign pure`;
  - a definition that takes dictionaries;
  - an instance with a context;
  - a default method;
  - a definition another project module compiles (phase 4).

  Each reports the definition and the reason (`FLICK-T082`).
- **Unfolding.** Normalization unfolds an admitted definition where it is evaluated (δ). One that calls itself is unfolded only where its list is `[]` or has a first element, so the normal form of `map f xs` at an unknown `xs` is itself.

So `equal (map (fun x -> x) v) v` is proved by a split of `v` against the real `Functor Option`. A diverging definition never enters a proof, even as an argument a function ignores: `(fun _ -> None) (forever ())` is refused, not reduced to `None` (`tests/check/fail/proofs/definitions.fl`). Defining such functions stays legal; only the proofs that name them fail.

## 7. Proof modules

- **The proof root.** `project.proof-dir` (default `proofs`) holds proof modules. They may import the project's source modules and each other, and a source module never imports one (`project/load/imports.rs`, `Root::Proof`).
- **What reads it.** Only `flick prove [paths]` selects that root, and the LSP analyzes a proof module that is open. `flick check`, `build`, `test` and `pack` never read it, so a library's proofs cost its users nothing (`flick/tests/cli/prove_command.rs`).
- **Definitions across modules.** A proof unfolds the definitions of every module of the run it names, from the IR that run lowers. A run with proofs lowers every module that checks, and in an editor too it keeps that IR (`project/load/loaded.rs`, `Loader::size_lowered`).
- **Lemmas across modules.** An interface lists the proofs its module declares (`Interface.proofs`, since `iface-version` 30). It gives the type of each as a lemma (`Interface.lemmas`, since `iface-version` 62), so the arguments of a lemma of another module are checked as those of a local one. A proof of an importer names one as `M.name`, through an alias too. Before using it, the importer replays every proof of that module, in order, against the IR of the module (`ir/lower/proofs.rs`, `imported_lemmas`). A proof that does not check again is no lemma (`FLICK-T083`), and no success is read from the interface.
- **Rechecking.** A module with proofs is checked again on every run and never taken from a cache, because its proofs read bodies that no interface shows. An edit of a body it names, though the signature stays, is rechecked by `flick prove` and by the editor alike (`flick/tests/cli/prove_command.rs`, `lsp_editor/proofs.rs`). Ordinary modules keep their cache, and their dependents are not recompiled for a proof.
- **Not covered.** Proof modules of installed packages: a package ships its source root, not its proofs.

## 8. The laws of `Option`

`packages/core/proofs/Laws/Option.fl` proves the laws of the `Functor`, `Applicative` and `Monad` instances of `Option` from their definitions in `Instances`. Here `ap fs xs` stands for `map2 (fun g x -> g x) fs xs`, and `compose` for its lambda: the laws and the lemmas write both out. Each lemma states its law exactly as its class does (§9), and the bundle `option` of that module certifies all twelve as the laws of `Monad Option`.

| ID | Law |
| - | - |
| F1 | `map (fun x -> x) v = v` |
| F2 | `map (compose g f) v = map g (map f v)` |
| A1 | `ap (pure (fun x -> x)) v = v` |
| A2 | `ap (ap (ap (pure compose) fs) gs) xs = ap fs (ap gs xs)` |
| A3 | `ap (pure f) (pure x) = pure (f x)` |
| A4 | `ap fs (pure x) = ap (pure (fun f -> f x)) fs` |
| A5 | `map f v = ap (pure f) v` |
| M1 | `flat_map f (pure x) = f x` |
| M2 | `flat_map pure v = v` |
| M3 | `flat_map g (flat_map f v) = flat_map (fun x -> flat_map g (f x)) v` |
| C1 | `map f v = flat_map (fun x -> pure (f x)) v` |
| C2 | `map2 h va vb = flat_map (fun a -> map (fun b -> h a b) vb) va` |

Each holds for every payload and every total function. `flick prove --project packages/core` checks them (`flick/tests/cli/prove_command.rs`), and no import of `Option` reads that module.

A change to a method breaks the laws it breaks. A `map2` that answers `None` to two `Some` values fails A1, A3, A5 and C2 (T080). It still satisfies A2 and A4, which hold of it.

## 9. Laws and bundles

- **Laws.** `law name params where goal` is a member of a class, typed as a default method is: the class's parameters are rigid, its constraint is given, and a method of the class or of a superclass is the given dictionary's (`types/proof_decls.rs`, `check_laws`). A law has no proof, and the compiler erases it. `Prelude` states F1–C2 of §8 as the laws of `Functor`, `Applicative` and `Monad`.
- **Bundles.** `proof name where lawful C T = { … }` resolves the constraint `C T` as a call of a method does; its dictionary is the subject of the bundle (`types/proof_bundles.rs`). The record names a lemma, checked before it and local or `M.name`, for each law of `C`, and holds in each superclass's field, as a dictionary does, the record of that superclass's laws. A missing field or one that is no law is `FLICK-T083`. A class with two superclasses whose dictionary fields share a name, `A.X` and `B.X0` beside another `A.X`, gets no bundle (`T082`), and a proof unfolds no method through such a field: the field names neither.
- **Exact subject.** Each law is read at the subject: its given dictionary becomes the subject, a superclass of an instance the dictionary that instance's `supers` names, and the class's parameters the types of `T` (`ir/lower/proofs/bundles.rs`). The law's own type variables are renamed apart from those of `T` first, so `lawful Functor (Pair a)` is about every `Pair a x`. The lemma must take the law's parameters and premises, and state an equation, of the same types up to one renaming of their type variables, and its sides must be the law's with definitions folded. A lemma of another function, type or dictionary proves nothing of the instance (`T081`, `T083`), so a broken method, a broken superclass instance or a local dictionary gets no bundle (`flick/tests/cli/prove_bundles.rs`).
- **Named dictionaries.** `lawful C T from d` types `d` as a `C.Dict T`; `d` must name a top-level value, and its subject is that value (`ir/lower/proofs.rs`, `subject`). Each law is read at the fields the value holds (`ir/lower/proofs/named.rs`). The reading follows the value's definition to the `dictionary { … }` that builds it, through an alias, β of a pure function the definition applies, and `let`, with the function's arguments bound. Each method the law names, and each method of a superclass under its `$C` field, becomes the term of that field. So the obligation is an ordinary statement over the definitions the fields name, and a lemma about another field proves nothing of it (`tests/check/fail/proofs/named_dictionaries.fl`). The law then holds at the dictionary itself, each method a projection of it (§11, `bundle_sound`). A parameter, a call written in the goal, foreign code, a definition with dictionaries or a reading over 4096 steps is refused (`T082`). Its bundle is checked again with its module on every run (`flick/tests/cli/prove_named_bundles.rs`).
- **Contracts.** A `type module` member `proof name where lawful C T from value` asks the module for the proof `name` of a bundle of its value `value`, of the class and types of `C T` after the contract's substitution. The interface lists each bundle of a named dictionary with its constraint and its value (`Interface.certificates`, `iface-version` 48). Contract matching compares them: a module without the proof is `T060`, and one about another value, of another class or at other types is `T061` (`types/module_contract/certificates.rs`). No success is read from the interface. Where the contract is used, at the application of a parameterized module and at `pack`, the bundle is replayed against the definitions of the module that declares it, after the proofs before it (`ir/lower/proofs/certificates.rs`); a failure is `T083` there (`tests/check/projects/certified_dictionaries_broken/`). An `unpack` reads a value that a `pack` built, where the proof was replayed. A required proof is erased: it adds no field to a packed module and no argument to an application, and `flick-model` translates the contract without it.
- **Rechecking.** In a run with proofs, a module with a class that states a law is checked again, never taken from a cache, and the laws of the built-in classes are checked again when a bundle first reads them (`ir/builtins.rs`, `builtin_laws`). A class whose laws the run cannot read, one of an installed package for one, gets no bundle (`T082`). A module of the run is read before a built-in module of the same name, as its definitions are.

## 10. Why the domain is total

With `ap fs xs = map2 (fun f x -> f x) fs xs`, the law `ap (ap (ap (pure compose) fs) gs) xs = ap fs (ap gs xs)` fails for a `g` that fails: with `fs = None` the left side never applies `g`, and the right side does (`tests/run/stdlib/option_ap_strictness.fl`). A proof of the law is about total functions only. It makes no claim about this program, and nothing in the program changes.

## 11. Trust boundary

The logic is host code (`logic/`). It runs no Flick program and accepts no success it did not check.

`formal/Formal/Proofs/` mechanizes the domain as λPT: rigid type variables, `unit`, products, sums and functions, with a data type that does not contain itself written as a sum of products of its fields, finite lists with their recursor `rec_`, and an acyclic environment of globals. A definition that calls itself is the recursor at its list, so the environment stays acyclic. The logical equality relates functions pointwise (funext) and lists element by element (`RList`).

- **`fundamental` and `terminates`:** every typed term terminates, and equal parts make equal wholes. For the recursor this is by induction on the list it reads (`compat_rec`).
- **`check_sound`:** a statement a certificate checks holds at every instance of its type variables and every values of its variables. The checker covers the rules of §4: `refl` by normal forms, `symm`, `trans`, `cong`, `funext`, case splits, premises, and lemmas, whose premises are facts of the statement with the same normal forms (`lemmaF`), as a bundle applies a lemma to a law's own premises.
- **Induction in `check_sound`:** `induct x p` proves a statement about the list `x`, and inside `p` the certificate `ih` is the statement itself. The checker keeps which variables are shorter than `x` (`Ind`): a split of `x`, or of a variable already shorter, adds the rest it gives. `ih` is accepted only at one of those, with the facts of the statement for its premises. The proof is by strong induction on the length of the list, over every value of the other variables at once, which is why the hypothesis may change them.
- **`bundle_sound` (`formal/Formal/Proofs/Bundles.lean`):**
  - A dictionary is a record: a chain of pairs whose fields are its methods and the dictionaries of its superclasses, and a method call projects its field.
  - A law is a statement over its parameters and a variable for each method it names; at a dictionary `d` each is the projection of `d` along that method's path (`Law.atDict`).
  - The checker reads the law at the fields instead (`head`, `readPath`): through a global, an application with its argument in place, a `let` and a projection, to the pair that builds `d`. That is the reading of §9, for a named dictionary and a canonical instance's superclass alike.
  - Each of those is a reduction step, so what `checkLaw` accepts at the fields, by a lemma whose premises are the law's facts, holds at the dictionary.
  - `BundleExamples.lean` certifies `mk equality constant_hash` and an alias of it by `decide`, and refuses `mk equality identity` and a superclass whose equality never holds.
- **`checkConv_sound` (`formal/Formal/TypeIndex/Cert.lean`, [type-level.md](type-level.md#lean-mechanization-and-trust-boundary)):** for `same_type` conversion certificates (`ConvCert`) over the higher-order static index calculus (`Formal/TypeIndex/`), independent replay (`checkConv`) verifies equation membership, digests, structural-descent recursion admission, exact step traces, and α-equal normal forms while keeping `.outsideDomain`, `.budgetExhausted`, `.invalidCertificate`, `.disproved` and `.unproved` distinct (`domain_stop_not_reflexive`, `forged_witness_digest_rejected`, `forged_witness_step_rejected` in `Formal/TypeIndex/Examples.lean`), and implies declarative conversion `Conv E cert.lhs cert.rhs`; `flick-model/src/type_let/conversion.rs` implements the executable model counterpart (`flick-model/tests/model/type_conversion_certs.rs`).

What stays trusted:
- **The Rust side:** the Rust checker and `logic/conversion/` verifier themselves, interface serialization/loading, and the extraction from IR. The reading of a law at a dictionary's fields is proved of λPT's records (`bundle_sound`). The Rust code that implements it (`ir/lower/proofs/named.rs`, `bundles.rs`) is trusted to follow it.
- **Dictionaries with polymorphic methods:** a method whose type has variables of its own, as `map` of `Functor`, needs a record field over a scheme, which λPT's products do not have. Its law is read at the instance's global, as a call resolves it, and that reading stays in the translation.
- **The translation:** of Flick's terms, data types, index equations and certificates into λPT and `Flick.TypeIndex`.
- **Dependent features outside the static index fragment:** ordinary runtime value binders in types, $\Pi$, $\Sigma$, and runtime erasure for dependent features are not part of λPT or `Flick.TypeIndex`.
- **Execution:** the compiler and runtimes that run the program.

**Replays.** `just formal-proofs` also translates the proofs of `tests/check/pass/proofs/lists.fl`, about a `map`, an `append` and a reversal onto a list, into `formal/FormalCert/Gen/Lists.lean` (`Flick.PT.Gen.Lists.sound`). `formal/Formal/Proofs/Examples.lean` has Lean refuse the same induction with its hypothesis at the whole list, without it, and with a wrong step. The recipe translates the proofs of `packages/core/proofs/Laws/Option.fl` into λPT: the five definitions they unfold, and each statement with its certificate. It writes the result to `formal/FormalCert/Gen/Proofs.lean`, where `decide` checks all twelve and `Flick.PT.Gen.Option.sound` concludes that they hold (`ir/lower/proofs/replay.rs`, test-only).
- **Drift:** a test fails when the proofs or the definitions change and the file was not written again.
- **A broken method:** a `map2` that answers `None` to two `Some` values fails the Rust proofs, and its replay is refuted by `decide`.
- **What a replay checks:** the certificate again, in the mechanized checker, not the Rust one.
- **The translation:**
  - it encodes data types and compiles patterns;
  - Lean checks every annotation it infers;
  - it writes a definition that calls itself as the recursor of its list, reading the body once for `[]` and once for a first element with its rest, where the call is the recursor's result for the rest (`logic/lean/lists.rs`);
  - it translates `refl`, `symm`, `trans`, splits, premises, a proof's uses of itself, and `cong` over them.

## 12. The contracts of `PureTotalV2`

`flick prove` checks a contract (`require`, `ensure`) in the domain `PureTotalV2`. The prover runs the clauses and the body on unknown arguments and searches for a certificate; the checker (`logic/contract/verify/`) runs them again, takes one part of the certificate for each thing it must know, and searches for nothing. `formal/Formal/Contract/` mechanizes that checker, and `formal/Formal/Omega/` the arithmetic under it.

### What a contract means

`Meets` (`Contract/Run.lean`): for all arguments of the parameters' types at which every `require` is true, the body has a value of the result type, and every `ensure` is true of it.

- **The body** computes as the program does: `+`, `-` and negation wrap to signed 32 bits ([numeric policy](../backends/numeric-policy.md)).
- **A clause** computes over the integers: `x + 1 > x` is true at every `x`. That a result is an `Int` is an obligation of the body, never of a clause. A definition that a clause names is a function of the program and would wrap, so arithmetic in it is refused (`FLICK-T082`), and so is arithmetic in a method of a known instance. Only the operators of `Int`, the methods of `Numeric Int`, are read as the clause is.
- **A comparison of two revisions reads a clause the same way** ([revision-comparison.md](revision-comparison.md) §3). `HoldsOf.wrapped` (`Contract/Ranged.lean`) joins this reading with that of the program: an `ensure` clause whose every intermediate result is an `Int` at the arguments and the result, and that the contract promises, is true as the program itself would compute it.

### The checker

| Form | The certificate has | Without it |
| - | - | - |
| `+`, `-`, negation in the body | a refutation of each side of the range | `range`, `lowerBound`, `upperBound` |
| `if`, `&&`, `\|\|`, a pattern of `Bool` or `Int` | both branches, unless the condition is known | `ifBranches`, `boolBranches`, `patternBranches` |
| `match` on data | one branch for each constructor of the declaration, in order | `constructorCount`, `constructorName` |
| the end of a `match` | a refutation: no value is left | `fallthrough`, `fallthroughLive` |
| an assumed condition | nothing, or a refutation that closes the path | `contradiction` |
| the same, where it is a `\|\|`, a negated `&&` or a `!=` | both branches | `orBranches`, `andBranches`, `neBranches` |
| a call of a function with a contract | its name, its `require` clauses at the arguments, and the rest under its `ensure` clauses | `call`, `callee`, `preconditions` |
| the same in a clause | besides, the range of each integer it passes, also inside a constructor or a tuple | `argument` |
| each `ensure`, and each `require` of a callee | a refutation of its opposite; `&&` one part for each side | `fact`, `conjunction`, `postconditionCount` |

The last column names the obligation in the model; the Rust checker reports `FLICK-T083` with its own words.

- **`checkFn_sound`:** a function whose certificate is accepted meets its contract, if each function known to the checker by its contract meets that one. It covers every form of the extracted terms: `let`, lambdas, constructors, nested patterns, unfolded definitions, methods of known instances.
- **`session_sound`:** the functions of a project are checked one after another, in any order. Each that is answered `ok` meets its contract, with no premise left. A function may be assumed only after its own certificate was accepted: before that a call of it is refused (`no_own_contract`), so neither a function nor a circle of functions uses its own conclusion. The compiler finds the order of the calls and refuses a cycle first; the theorem does not rely on either.
- **`vacuous_sound`:** when no path reaches the body, no arguments satisfy the `require` clauses. The answer is then `vacuous` and not `reached`: the contract holds and promises nothing (`FLICK-T146`).
- **`session_never`:** a contract that is false for some arguments is never accepted, whatever the certificate.

### Arithmetic

A fact is a linear form read as `>= 0`. The Omega test finds a refutation (`logic/omega/search.rs`), and `check` in `logic/omega/mod.rs` checks it alone. It derives facts and ends in a negative constant.

| Form | Gives | When |
| - | - | - |
| `Comb` | a sum of facts times coefficients | each coefficient is positive |
| `Tighten` | a fact divided by `d`, its constant rounded down | `d` is positive and divides every coefficient |
| `Fresh` | `m * s = form` for the next variable `s`, as two facts | `m` is positive, `e` and `-e` are facts, `m` divides `form - e`, and `form` names only earlier variables |
| `Split` | `form >= 0` in one branch, `-form - 1 >= 0` in the other | both branches are refuted |
| `Absurd` | the end | the fact is a constant below zero |

- **`check_sound`:** no integers satisfy the hypotheses of a certificate that `check` accepts. It covers all five forms, and assumes nothing of the hypotheses, of the certificate or of the number of variables.
- **Limits.** A coefficient is an `i128` in Rust. Each operation that can overflow is a checked one there, and in the model the same operation gives nothing outside `[-2^127, 2^127 - 1]`. So a certificate that leaves `i128` is refused, though its facts may have no integer point. Fresh variables past the largest `usize` are refused too; the largest `usize` is a parameter of the model, since hosts differ. The search has a budget of its own: when it runs out there is no certificate, and nothing here says that one is found.
- **Reports.** `check` answers only yes or no. Around it, a certificate that is missing or does not check is `FLICK-T083`, a form that leaves `i128` is `FLICK-T084`, and a literal outside `Int` is `FLICK-T082` (`Failure` in the model).

**From integers to `Int`.** Each `+`, `-` and negation a body evaluates has two certificates, that its result is not below `-2147483648` and not above `2147483647` on its path (`logic/contract/verify/ops.rs`). `formal/Formal/Omega/Range.lean` states what they give for an expression alone:

- **`range_sound`:** one accepted pair bounds the result at every point of the path.
- **`verify_sound`:** in an accepted expression of literals, names, `+`, `-` and negation, every intermediate result is in range, and the linear form has its value.
- **`body_wrapped`:** for every `Int` arguments that satisfy the facts the contract assumes, wrapping arithmetic computes the value over the integers. An accepted comparison of two such values is therefore the program's.
- **`never_accepted`:** if some allowed arguments take an intermediate result out of range, no certificate gets the body accepted. The last result may still look right: `x + 1 - 1` wraps back to `x` at every `x` (`looks_right`).

### Replays

`just formal-proofs` writes two files from the compiler, and a test fails when one is stale.

- **`FormalCert/Gen/Omega.lean`** (`logic/contract/tests/replay.rs`) has certificates of the search and of range obligations, and altered ones: a wrong divisor, a fresh variable that is not fresh, a split with a gap, an omitted branch, a missing range check, a number past `i128`. Beside a refused certificate of facts that hold somewhere stands an integer point where they do, with values written by hand.
- **`FormalCert/Gen/Contract.lean`** (`ir/lower/contracts/replay_tests.rs`) has a small project, checked and lowered from source: a `consume`, an increment that would overflow, a caller that has to guard its call, a state machine with a closed state, and contracts called in clauses.
  - Each function with an accepted certificate has the theorem that it meets its contract.
  - Eleven altered certificates are refused, each on its own and with the obligation it fails. Six omit a part: a branch (`ifBranches`), a constructor (`constructorCount`), a range (`range`), the range of an argument (`argument`), a call (`call`), a postcondition (`postconditionCount`). Five claim what is not shown: a fact the path does not have (`fact`), an impossible path (`leaf`), a bound (`upperBound`), a precondition (`fact`), another callee (`callee`).
  - Two functions whose certificates assume each other's contracts are refused in a session, though each certificate is right once the other contract is known.
  - Six changes of the source are checked with the old certificates: of a body, of a guard, of a `require`, of a helper that a clause names, of the promise a caller relies on, and of the state machine. Where the prover finds other certificates for the change, those are checked too. With a callee that promises less, the callee is then accepted and its caller is not.
  - Where a contract is false, arguments written by hand show it. So no certificate of it can be accepted, not only the old one.

Lean's checker gives each certificate the answer the Rust checker gave. The replays belong to this repository: `flick prove` neither needs nor runs Lean.

### What stays trusted

- **The Rust code.** That it does what the model does is compared on the replays, and no theorem relates them. Four readings are ours: names are numbers; a certificate names a callee with its module, which Rust leaves out and takes from the term; a coefficient is found by binary search in Rust and from the left in the model; and Rust undoes the changes of a branch where the model copies the state.
- **What comes before the checker:** the parser, the type checker, the lowering to IR, the extraction of terms from it (`logic/contract/term/`), the types of the data, which the checker takes from the type of the function and, for those that only a helper names, from the IR (`logic/contract/state/declared.rs`), and which instance a method belongs to.
- **What comes after:** the compiler and the runtimes that run the program.

### Limits

- **Budgets.** Steps and depth are not in the model, which has fuel instead. Both only refuse more (`FLICK-T084`).
- **Types.** The model checks the arguments of a call and the result of a body against the types of the contract, where Rust relies on the type checker. So the theorems assume nothing of the body.
- **Refusals before the certificate.** A function with effects, dictionaries, recursion or a foreign part is refused before any certificate is read (`FLICK-T082`). The model has no such functions, and nothing here says that one is accepted.
- **Types applied through a class parameter** have no form in the model. No contract admits one.
- **The search.** Nothing here says that a true contract gets a certificate.

## 13. The conditions of a machine

`flick spec verify --backend proof` proves the invariants of a [`spec`](../src/content/docs/reference/machine-spec.md#proving-it-for-every-run) by induction over the steps of its machine. It adds no rule and no checker: it asks two questions of section 12 (`flick-core/src/project/machine_induction/`).

| Function | Takes | `require` | `ensure` |
| - | - | - | - |
| `first` | nothing of the machine | | each condition on a state, of the first state |
| `step` | any state and any input | each condition on a state, of the state before | of a decision to accept: each condition on a state, of the state after, and each condition on a step |

A rejected input leaves the state, so its decision has nothing to show. `formal/Formal/Contract/Machine.lean` has both functions (`firstFn`, `stepFn`) for a machine and a list of conditions, and says what follows from their contracts:

- **`reached_holds`:** each condition on a state is true of every state that the machine comes to (`Reached`), after any number of steps with any inputs.
- **`step_holds`:** each condition on a step is true of every input that the machine accepts in such a state.

Both are for any rules of arithmetic under which the contracts are met. What the prover does not look into, as whether two texts are equal, is a parameter of both functions. `Reached` allows any value for it at each step, so it has every run of the program and maybe more.

**The replay** is `FormalCert/Gen/Machine.lean` (`machine_induction/tests/replay.rs`): an upload with a budget and a last phase, read from source as one of a user is.

- `asked`: the two questions that Rust asked are the ones that Lean makes of the machine and its conditions. So another way to put them in Rust fails there.
- `accepted`: Lean's checker accepts both certificates. With `reached_holds`, `FormalCert/Machine.lean` reads the result as a law of numbers: in every state of every run `used <= 1000`.
- Four changes leave no proof: another first state, a guard that lets too much in, a step out of the last phase, and a spec without the condition that the others need. The old certificates are refused. Arguments at which a condition is false show that no other certificate helps.

**What stays trusted**, besides what section 12 names: that the description of a machine (`flick-spec`) says what its `step` does, and that the two functions say what the description does. Tests compare each pair on many values (`flick-core/tests/compiler/`).

**Limits.** A true condition may have no proof, as it may hold only of states that runs come to. Nothing is proved of a system around a machine, and nothing of what has to happen in the end.
