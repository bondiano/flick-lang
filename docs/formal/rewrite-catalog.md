# The catalog of rewrite rules

Status: **contract** of which rules a checked rewrite may apply. The registry is
implemented in `flick-core/src/logic/rewrite/registry.rs`. It admits rules for
bindings and calls, for a `match` of known data and for three functions of `Option`. [Rewrites](rewrites.md) says what a
checked rewrite is.

The release optimizer makes many of the rewrites below, and its tests pass. That
is not enough for a proof to use one. A proof may apply a rule only if the
**registry** admits it. This page has both: the rules with what is known about
each, and how a rule gets into the registry and out of it.

## 1. Names

An ID such as `RW-D04` stands for an idea and never changes its meaning. What is
proved and applied is a **variant**: one form of the rule with its own premises
and one profile, such as `RW-D04/value` in version 1. Two variants of an ID can
be admitted at once, when they have different premises. A change of the form, of
a premise or of the profile is a new version.

## 2. Admission

The registry is a list of changes, in `REGISTRY`. Its version is the length of
the list, so each version is a prefix of the next one and can be read at any
time. The list is only appended to.

| Change | What it says |
| - | - |
| `Admit` | A proof may apply this version of the variant, in this mode |
| `Revoke` | No proof may apply this version again, in any mode, with the reason |

A variant is admitted for one **mode** at a time:

| Mode | Who applies it | What admission needs |
| - | - | - |
| `Local` | A pass, at one place and in one direction | A profile that exists; a checker that finds each premise itself; a certificate that replays; for each premise, a case that violates it and is refused |
| `EGraph` | Equality saturation, in both directions and wherever the left or the right side occurs | The same, and: neither side binds a name, the relation is symmetric and every form of the domain keeps it ([§3](rewrites.md#3-totality-congruence-and-symmetry)), and the premises do not depend on the branch a term stands in |

Passing tests and a theorem in Lean are not in this table. They say that a rule is
worth admitting. They are in the columns of §4 and the registry does not read
them. An admission for `Local` says nothing about `EGraph`, and neither does the
priority of a rule.

A revoked version does not come back. A repaired rule is a new version, and the
certificates of the old one stay refused.

## 3. Replay

A [rewrite task](../architecture/semantic-code-identities.md#rewrite-tasks-and-claims-v1)
has the version of the registry it was written for, and each rule in one version.
A replay reads the registry as it was then, and after that asks the current one:

| Then | Now | Replay |
| - | - | - |
| admitted | admitted | The result may be used |
| admitted | revoked | The steps can be shown again, and the result is not used |
| not admitted | anything | Refused, also where the rule was admitted later: the record claims what it could not do |

A registry version that this compiler does not have is refused too.

## 4. The rules

Each family has two tables. The first says what a rule is, the second how far it
is. In the first:

- **Relation** is what the two sides have in common. `value`: the
  [profile](rewrites.md#1-what-is-observed) `pure-value`, or `numbers` for a rule on
  numbers, with both sides in its domain. `every run`: the same
  value, defect or divergence and the same effects in the same order. `may`: one
  side can end in what the other can, which no profile accepts. `machine`: the
  same decision, next state and ordered commands for each state and event.
  `same search`: the optimizer writes the same
  [record](../architecture/optimizer-experiments.md#the-record). Only `value` has
  a profile so far.
- **Premises** are what the checker has to find out at the place of the rule:
  `Value(e)`, `e` is a literal, a function, an immutable local or a constructor of
  such; `DropSafe(e)`, `e` ends with a value and has no effect, so it can be left
  out; `TotalPure(e)`, it can also be repeated and moved; `Exact(f)`, the
  definition or the instance is this one, not one of the same type; `Fact(p)`, the
  branch around the place has found `p` out; `Range(e)`, no `Int` operation in `e`
  wraps; `OneUse(x)` and `NoEscape(x)`, of a local. Names are kept apart in every
  rule, so no premise says it.
- **Needs** are the rules whose variants this one is made of.
- **Modes** are those it can ever be admitted for. `module` and `engine` are not
  modes of the registry: such a rule adds definitions, or changes the optimizer
  and not the program.

In the second, **Pass** is where the reference optimizer does it, in
`flick-backend-support/src/opt`, or the rules it comes from. **Lean** is a theorem
about the core calculus with its relation; that the pass does what the theorem
says is not proved. **Certificate** is the code that writes one. **Priority** is
1 for the first certified rules, 2 for the search over small functions, 3 for
later.

### Bindings and calls

| ID | Rule | Relation | Premises | Needs | Modes |
| - | - | - | - | - | - |
| `RW-B01` | `(fun x -> e) v` is `e[v/x]` | value | `Value(v)` | — | local |
| `RW-B02` | `(fun x -> e) a` is `let x = a in e` | every run | — | — | local |
| `RW-B03` | `let x = v in e` is `e[v/x]` | value | `Value(v)` | — | local |
| `RW-B04` | `let x = y in e` is `e[y/x]` | value | `y` is an immutable local | — | local |
| `RW-B05` | `let x = a in e` is `e` | value | `e` does not read `x`; `DropSafe(a)` | — | local |
| `RW-B06` | `let x = (let y = a in b) in e` is `let y = a in let x = b in e` | every run | — | — | local |
| `RW-B07` | `f a` is the body of `f` with `a` bound to its parameter | every run | `Exact(f)`; `f` does not reach itself | `RW-B02` | local |
| `RW-B08` | `f` is `fun x -> f x` | every run | `Value(f)`, and `f` is a function | — | local |
| `RW-B09` | `f d a` is `g a`, where `g` is a copy of `f` for the types and the instances `d` | every run | `Exact(f)`, `Exact(d)` | `RW-B07`, `RW-B10` | module |
| `RW-B10` | A method of a known instance is its code | every run | `Exact(d)` | — | local |

| ID | Pass | Test | Lean | Certificate | Priority |
| - | - | - | - | - | - |
| `RW-B01` | `beta.rs` | `an_applied_composition_is_the_nested_call` | — | `certify.rs` | 1 |
| `RW-B02` | `beta.rs` | `an_operand_that_runs_code_is_evaluated_once_before` | — | `certify.rs` | 1 |
| `RW-B03` | `propagation.rs`, `constants.rs` | `a_private_literal_constant_inlines_at_its_uses` | — | `certify.rs` | 1 |
| `RW-B04` | `propagation.rs` | `already_evaluated_aliases_and_old_context_owner_can_still_substitute` | — | `certify.rs` | 1 |
| `RW-B05` | `propagation.rs` | `unused_pure_code_is_dropped_and_effects_stay` | — | `certify.rs` | 1 |
| `RW-B06` | `simplify.rs` | `flatten_keeps_mutable_bindings_in_order_around_a_rewrite` | — | `certify.rs` | 1 |
| `RW-B07` | `cost/pass.rs` | `a_small_function_of_another_module_is_inlined` | `Equiv.Ends.inl` (may) | `certify.rs` | 1 |
| `RW-B08` | `eta.rs` | `a_partially_applied_value_is_the_function_it_stands_for` | `Equiv.eta` (may) | — | 3 |
| `RW-B09` | `specialize/mod.rs` | `a_numeric_function_is_copied_for_the_instances_it_is_called_with` | `Equiv.specialize` (may) | — | 3 |
| `RW-B10` | `devirt.rs` | `a_default_through_generic_is_the_method_written_by_hand` | `Equiv.specialize_method` (may) | — | 3 |

### Data and branches

| ID | Rule | Relation | Premises | Needs | Modes |
| - | - | - | - | - | - |
| `RW-D01` | A `match` of a known constructor is the arm it takes, with the fields bound in order | every run | No earlier arm can match; each guard before it is known | `RW-B02` | local |
| `RW-D02` | `if true then a else b` is `a` | value | The literal of the built-in `Bool` | — | local, e-graph |
| `RW-D03` | `if false then a else b` is `b` | value | The literal of the built-in `Bool` | — | local, e-graph |
| `RW-D04` | `if p then a else a` is `a` | value | `Value(p)` | — | local, e-graph |
| `RW-D05` | `match (a, b) with (x, _) -> x` is `a`, and so for each place of a tuple | value | `Value` of every field | — | local, e-graph |
| `RW-D06` | `match (a, b) with (x, y) -> e` is `let x = a in let y = b in e` | every run | The pattern has names, wildcards and tuples only | — | local |
| `RW-D07` | `{ x = a, … }.x` is `a`, with the other fields evaluated in their order | every run | — | `RW-B02` | local |
| `RW-D08` | A `match` of a choice whose branches end in data goes into the branches | every run | — | `RW-D01` | local |
| `RW-D09` | A `match` of `s` inside the arm `C x` of a `match` of `s` is its arm of `C x` | value | `Fact(s = C x)`; `s` is an immutable local | `RW-D01` | local |
| `RW-D10` | A `match` of `s` that builds in every arm what it took apart is `s`, as `if p then true else false` is `p` | value | The arms have every constructor; `Value(s)` | — | local |
| `RW-D11` | A local record, tuple or variant that is only read in parts is one local for each part | every run | `NoEscape(x)` | `RW-D01`, `RW-D07` | local |
| `RW-D12` | Data made of constants in a function is one constant of the module | value | Identity is not observed | — | module |

| ID | Pass | Test | Lean | Certificate | Priority |
| - | - | - | - | - | - |
| `RW-D01` | `devirt_match.rs` | `a_match_of_a_known_constructor_is_the_arm_it_takes` | — | `certify.rs` | 1 |
| `RW-D02` | `fold.rs` | `literal_expressions_fold_with_js_semantics` | — | `certify.rs` | 1 |
| `RW-D03` | `fold.rs` | `a_known_or_copied_condition_leaves_no_branch` | — | `certify.rs` | 1 |
| `RW-D04` | — | — | — | `certify.rs` | 1 |
| `RW-D05` | `RW-D06`, `RW-B05` | `a_partial_tuple_match_folds_into_one_binding_per_element_in_order` | — | `certify.rs` | 1 |
| `RW-D06` | `tuple_match.rs` | `a_nested_tuple_pattern_folds_through_both_levels` | — | — | 3 |
| `RW-D07` | `shape.rs` | `every_field_runs_once_in_order_selected_or_not` | — | — | 3 |
| `RW-D08` | `known.rs` | `a_value_built_only_to_be_taken_apart_is_not_built` | — | — | 3 |
| `RW-D09` | — | — | `ExhVariant.inArm` (typing) | — | 3 |
| `RW-D10` | `fold.rs` (for `Bool`) | `a_known_or_copied_condition_leaves_no_branch` | — | `certify.rs` | 1 |
| `RW-D11` | `sroa.rs`, `variant_sroa/mod.rs` | `choice_read_by_two_matches_with_intervening_statements_splits` | — | — | 3 |
| `RW-D12` | `variant_sroa/hoist.rs` | `hoist_constants_lifts_and_deduplicates_inside_functions` | — | — | 3 |

### Numbers and logic

`a`, `b` and `c` are `Int` here, and every rule has the premise `Exact` for the
operators and the instances it names. `Int` wraps and the integers of a proof do
not, so `Range` is a premise of both sides wherever a rule needs it. No rule is
about `Float`: `a + 0.0` is not `a` for `-0.0`, and a comparison with `NaN` is
false both ways.

| ID | Rule | Relation | Premises | Needs | Modes |
| - | - | - | - | - | - |
| `RW-N01` | An operator of literals is the literal it gives | value | The width and what the operator does outside it; the result is no defect | — | local, e-graph |
| `RW-N02` | `a + 0`, `a - 0` and `a * 1` are `a` | value | — | — | local, e-graph |
| `RW-N03` | `a * 0` and `a - a` are `0` | value | `DropSafe(a)` | — | local, e-graph |
| `RW-N04` | `a + b` is `b + a`, and `a * b` is `b * a` | value | — | — | local, e-graph |
| `RW-N05` | `(a + b) + c` is `a + (b + c)`, and so for `*` | value | `Range` where the proof is about integers | — | local, e-graph |
| `RW-N06` | `a * c + b * c` is `(a + b) * c` | value | As `RW-N05` | — | local, e-graph |
| `RW-N07` | `not (a < b)` is `b <= a`, and so for each order | value | — | — | local, e-graph |
| `RW-N08` | `a + c < b + c` is `a < b` | value | `Range` of both sums | — | local, e-graph |
| `RW-N09` | `true && p`, `p \|\| false` and `p && p` are `p`; `false && p` is `false`; `not (not p)` is `p` | value | `Value(p)` where `p` is dropped or read once instead of twice | — | local, e-graph |
| `RW-N10` | `a == a` and `a <= a` are `true`, and `a < a` is `false` | value | `DropSafe(a)` | — | local, e-graph |
| `RW-N11` | `if a < b then a else b` is `Int.min a b`, and so for `max` and `clamp` | value | `Value(a)`, `Value(b)` | `RW-B07` | local, e-graph |
| `RW-N12` | `if p then a else b` is `a` where the branches around it imply `p`, and `b` where they imply `not p` | value | `Fact` of each condition used; `Range` of each sum in them; `DropSafe(p)` | `RW-D02`, `RW-D03` | local |

| ID | Pass | Test | Lean | Certificate | Priority |
| - | - | - | - | - | - |
| `RW-N01` | `fold.rs` | `literal_expressions_fold_with_js_semantics` | — | `numbers.rs` | 1 |
| `RW-N02` | — | — | — | — | 2 |
| `RW-N03` | — | — | — | — | 2 |
| `RW-N04` | — | — | — | — | 2 |
| `RW-N05` | — | — | — | — | 2 |
| `RW-N06` | — | — | — | — | 2 |
| `RW-N07` | — | — | — | — | 2 |
| `RW-N08` | — | — | — | — | 2 |
| `RW-N09` | `fold.rs` (for literals) | — | — | — | 2 |
| `RW-N10` | — | — | — | — | 2 |
| `RW-N11` | — | — | — | — | 2 |
| `RW-N12` | — | — | — | — | 2 |

### `Option`, `List` and `Seq`

Each rule has the premise `Exact` for the functions of the standard library it
names. `map` and the others are strict: `List.map g (List.map f xs)` calls `f` for
every element before it calls `g`.

| ID | Rule | Relation | Premises | Needs | Modes |
| - | - | - | - | - | - |
| `RW-C01` | `Option.map f None` is `None` | value | `Value(f)` | `RW-B07`, `RW-D01` | local |
| `RW-C02` | `Option.map g (Option.map f o)` is `Option.map (fun x -> g (f x)) o` | every run | — | `RW-B07`, `RW-D08` | local |
| `RW-C03` | `Option.map f (Some v)` is `Some (f v)` | every run | `Value(f)`, `Value(v)` | `RW-B07`, `RW-D01` | local |
| `RW-C04` | `Option.bind f (Some v)` is `f v`, and of `None` is `None` | every run | `Value(f)`, `Value(v)` | `RW-B07`, `RW-D01` | local |
| `RW-C05` | `Option.map (fun x -> x) o` is `o` | value | `Value(o)` | `RW-D10` | local |
| `RW-C06` | `Option.with_default d (Some v)` is `v`, and of `None` is `d` | value | `Value(d)`, `Value(v)` | `RW-B07`, `RW-D01` | local |
| `RW-C07` | `List.map g (List.map f xs)` is one `List.map`, and so for `filter` | every run | `TotalPure` of a call of `f` or of `g` | — | local |
| `RW-C08` | A fold of `List.map`, `List.filter` or `List.zip` is one loop | every run | As `RW-C07`, for each step before the last | — | local |
| `RW-C09` | Two folds of one list are one loop | every run | `TotalPure` of a call in all of them but one; `NoEscape` of the list | `RW-C08` | local |
| `RW-C10` | `List.length` and `List.get` of a list literal are known | every run | The elements are evaluated in their order | — | local |
| `RW-C11` | `List.sort` of a list that is sorted by the same order is the list | every run | `Exact` for `Ord Int`; only `filter` and `take` between the two | — | local |
| `RW-C12` | A strict use of a `Seq` of `map`, `filter` and `take` is one loop | every run | The sequence has nothing to close and is read once | — | local |

| ID | Pass | Test | Lean | Certificate | Priority |
| - | - | - | - | - | - |
| `RW-C01` | `RW-B07`, `RW-D01` | `a_value_built_only_to_be_taken_apart_is_not_built` | — | `certify.rs` | 1 |
| `RW-C02` | `RW-B07`, `RW-D08` | `a_value_built_only_to_be_taken_apart_is_not_built` | — | — | 3 |
| `RW-C03` | `RW-B07`, `RW-D01` | `a_value_built_only_to_be_taken_apart_is_not_built` | — | `certify.rs` | 1 |
| `RW-C04` | `RW-B07`, `RW-D01` | — | — | `certify.rs` | 1 |
| `RW-C05` | — | — | — | — | 3 |
| `RW-C06` | `RW-B07`, `RW-D01` | `a_value_built_only_to_be_taken_apart_is_not_built` | — | `certify.rs` | 1 |
| `RW-C07` | `fuse.rs` | `combinators_of_a_for_fuse_into_its_loop` | — | — | 3 |
| `RW-C08` | `fuse_list/mod.rs` | `fuses_range_map_filter_fold_into_single_loop` | `Equiv.map_filter_fold_ctxEquiv` (may) | — | 3 |
| `RW-C09` | `fuse_list/shared.rs` | `two_parts_that_can_fail_keep_their_passes` | — | — | 3 |
| `RW-C10` | `shape.rs` | `lengths_and_lookups_of_list_literals_are_known` | — | — | 3 |
| `RW-C11` | `resort.rs` | `a_sort_that_may_change_the_list_stays` | `Refine.repeated_sort` (lists of integers) | — | 3 |
| `RW-C12` | `fuse.rs`, `fuse_list/driver_seq.rs` | `fuses_seq_range_to_from_unfold_singleton_empty_and_seq_to_list_bridge` | — | — | 3 |

### Lazy cells and ownership

The first seven are the equivalences of
[lazy cells](lazy.md#6-optimizations-as-equivalences), which has their exact
premises.

| ID | Rule | Relation | Premises | Needs | Modes |
| - | - | - | - | - | - |
| `RW-L01` | O1a: a cell that nothing reads is not made | every run | `e` does not read the cell | — | local |
| `RW-L02` | O1b: a cell of a value is made done | may | `Value(v)` | — | local |
| `RW-L03` | O1c: a cell forced where it is made is its computation | every run | — | — | local |
| `RW-L04` | O2a: a second force of a cell is the result of the first | every run | The first force returned; the cell is not bound again | — | local |
| `RW-L05` | O2b: `let lazy` with one read is evaluated at the read | every run | `OneUse`, and not under a loop or a function | `RW-L03` | local |
| `RW-L06` | O3: a cell of one fiber has no lock | every run | `NoEscape` of the cell | — | local |
| `RW-L07` | O4: a pure cell is made once before a loop | may | `TotalPure(e)`; the loop changes nothing `e` reads | — | local |
| `RW-L08` | An update of a collection or a record whose old version is dead is made in place | every run | `OneUse` of each version; no step can keep one | — | module |

| ID | Pass | Test | Lean | Certificate | Priority |
| - | - | - | - | - | - |
| `RW-L01` | `lazy/mod.rs` | `a_lazy_nothing_reads_is_not_made` | `Equiv.o1a_all` (every run) | — | 3 |
| `RW-L02` | `lazy/mod.rs` | `a_lazy_of_a_value_is_made_done` | `Equiv.o1b` (may) | — | 3 |
| `RW-L03` | `lazy/mod.rs` | `a_lazy_forced_where_it_is_made_is_not_made` | `Equiv.o1c_all` (every run) | — | 3 |
| `RW-L04` | `lazy/mod.rs` | `a_lazy_forced_again_reuses_the_first_force` | `Equiv.o2a_all` (every run) | — | 3 |
| `RW-L05` | `lazy/state.rs` | `a_let_lazy_read_once_keeps_no_state` | `lzOnce` (one run of the initializer) | — | 3 |
| `RW-L06` | `lazy/local.rs` | `escaping_lazies_into_tasks_closures_and_handlers_stay_synchronized` | `RT.R9_owner` (the protocol) | — | 3 |
| `RW-L07` | `lazy/hoist.rs` | `a_pure_loop_invariant_lazy_in_a_while_loop_is_hoisted` | `Equiv.o4_open` (may) | — | 3 |
| `RW-L08` | `transient/mod.rs` | `approves_fold_left_and_fold_right_and_respects_target_caps` | `Equiv.transient_chain_ctxEquiv` (may) | — | 3 |

### Machines

For machines with finitely many states and events, whose step is pure and total.
The compiler does none of these yet.

| ID | Rule | Relation | Premises | Needs | Modes |
| - | - | - | - | - | - |
| `RW-M01` | A step by nested `match` is a step by a table, and back | machine | The table has every state and event, and an answer for an encoding of neither | — | module |
| `RW-M02` | A step with a known event is the part of the step for that event | machine | `Exact` of the machine | `RW-B09` | module |
| `RW-M03` | A step from a known phase is the part of the step for that phase | machine | `Exact` of the machine; `Fact` of the phase | `RW-B09` | module |
| `RW-M04` | A step through a model that is known is a call of its step | machine | `Exact` of the model | `RW-B07`, `RW-D07` | local |
| `RW-M05` | Two maps of the commands of a model are one | machine | `TotalPure` of both; a refused event calls neither | `RW-C07` | local |
| `RW-M06` | Two maps of the view of a model are one | machine | `TotalPure` of both; the state is kept whole | `RW-B07` | local |
| `RW-M07` | The internal steps after an event are one step | machine | A bound on their number that is checked; the same failures at the same step | — | module |
| `RW-M08` | States that no event reaches are left out | machine | The whole set of reached states is checked | — | module |

| ID | Pass | Test | Lean | Certificate | Priority |
| - | - | - | - | - | - |
| `RW-M01` | — | — | — | — | 3 |
| `RW-M02` | — | — | — | — | 3 |
| `RW-M03` | — | — | — | — | 3 |
| `RW-M04` | — | — | — | — | 3 |
| `RW-M05` | — | — | — | — | 3 |
| `RW-M06` | — | — | — | — | 3 |
| `RW-M07` | — | — | — | — | 3 |
| `RW-M08` | — | — | — | — | 3 |

### The optimizer itself

These change how the optimizer works and not what it decides. Their evidence is a
[replay](../architecture/optimizer-experiments.md#same-policy-replay), never a
certificate about a program.

| ID | Rule | Relation | Premises | Needs | Modes |
| - | - | - | - | - | - |
| `RW-O01` | A round visits only the bodies that the last one changed, and what calls them | same search | Everything a body reads is in the graph | — | engine |
| `RW-O02` | A refused trial is not repeated on the same call | same search | The call, the function and the policy are unchanged | — | engine |
| `RW-O03` | Rules are found by the operator and the type of a node | same search | The index follows each change of the program | — | engine |
| `RW-O04` | The result of an analysis is used again | same search | The same bodies and instances, as far as they reach | — | engine |
| `RW-O05` | A part of a program is shared and not copied | same search | Nobody sees which copy it is | — | engine |
| `RW-O06` | The evaluator does a step with less work | same search | The same steps are charged, also by a step that is skipped | — | engine |
| `RW-O07` | The result of a finished task is read from a store | same search | The key of the task; its certificate is checked again | — | engine |
| `RW-O08` | Bodies are optimized at once | same search | Results are joined in the order of the program | — | engine |

| ID | Pass | Test | Lean | Certificate | Priority |
| - | - | - | - | - | - |
| `RW-O01` | `worklist.rs` | `transitive_consumers_and_mutual_recursion_enqueue_exact_group` | — | — | 2 |
| `RW-O02` | `cost/retry.rs`, `eval/pass/retry.rs` | `declined_speculative_call_is_not_retried_unchanged_across_rounds` | — | — | 2 |
| `RW-O03` | — | — | — | — | 2 |
| `RW-O04` | — | — | — | — | 2 |
| `RW-O05` | — | — | — | — | 2 |
| `RW-O06` | — | — | — | — | 2 |
| `RW-O07` | — | — | — | — | 2 |
| `RW-O08` | — | — | — | — | 3 |

The reference optimizer also turns a guarded read into one checked read
(`bounds.rs`) and `List.map` of a projection into a loop (`project.rs`). They have
no ID, since no certificate is planned for them.

## 5. What is admitted

The registry is at version 26. An admission adds a row here:

| Variant | Version | Profile | Mode | Since | Revoked |
| - | - | - | - | - | - |
| `RW-B01/value` | 1 | `pure-value` | local | 1 | |
| `RW-B02/let` | 1 | `pure-value` | local | 2 | |
| `RW-B03/value` | 1 | `pure-value` | local | 3 | |
| `RW-B04/local` | 1 | `pure-value` | local | 4 | |
| `RW-B05/unused` | 1 | `pure-value` | local | 5 | |
| `RW-B06/nested` | 1 | `pure-value` | local | 6 | |
| `RW-B07/one` | 1 | `pure-value` | local | 7 | |
| `RW-B07/two` | 1 | `pure-value` | local | 8 | |
| `RW-B07/three` | 1 | `pure-value` | local | 9 | |
| `RW-D01/none-1` | 1 | `pure-value` | local | 10 | |
| `RW-D01/some-2` | 1 | `pure-value` | local | 11 | |
| `RW-D01/some-1` | 1 | `pure-value` | local | 12 | |
| `RW-D01/none-2` | 1 | `pure-value` | local | 13 | |
| `RW-D02/literal` | 1 | `pure-value` | local | 14 | |
| `RW-D03/literal` | 1 | `pure-value` | local | 15 | |
| `RW-D04/value` | 1 | `pure-value` | local | 16 | |
| `RW-D05/pair-1` | 1 | `pure-value` | local | 17 | |
| `RW-D05/pair-2` | 1 | `pure-value` | local | 18 | |
| `RW-D10/bool` | 1 | `pure-value` | local | 19 | |
| `RW-C01/value` | 1 | `pure-value` | local | 20 | |
| `RW-C03/value` | 1 | `pure-value` | local | 21 | |
| `RW-C04/some` | 1 | `pure-value` | local | 22 | |
| `RW-C04/none` | 1 | `pure-value` | local | 23 | |
| `RW-C06/some` | 1 | `pure-value` | local | 24 | |
| `RW-C06/none` | 1 | `pure-value` | local | 25 | |
| `RW-N01/literal` | 1 | `numbers` | local | 26 | |

The equations are in `flick-core/src/logic/rewrite/rules.rs` and, for the 16 with a
`D` or a `C`, in `rules/data.rs` beside it. A test proves each of them with the
kernel. `RW-N01` has no equation: each operator is computed again
([Rewrites](rewrites.md), section 8, "Numbers"). No rule is
admitted for its own sake: what both sides of a rewrite compute to is compared
without one ([Rewrites](rewrites.md), section 8), and a rule says in the proof what
was done and why it may be.

A variant is narrower than its rule. `f`, `d`, `a`, `b`, `v` and `p` are its
variables. What is not in the last column has no premise:

| Variant | The step | Premises |
| - | - | - |
| `RW-B07/one`, `/two`, `/three` | A call of a definition with so many arguments | `Exact` of the definition, and its body |
| `RW-D01/none-1`, `/some-2` | `match None with None -> d, Some x -> f x` is `d`, and of `Some v` it is `let x = v in f x` | |
| `RW-D01/some-1`, `/none-2` | The same with the arm of `Some` first | |
| `RW-D02/literal`, `RW-D03/literal` | `if` of the literal `true`, of the literal `false` | |
| `RW-D04/value` | `if p then a else a` is `a` | `Value(p)` |
| `RW-D05/pair-1`, `/pair-2` | `match (v1, v2) with (x, _) -> x` is `v1`; with `(_, x)` it is `v2` | `Value(v1)`, `Value(v2)` |
| `RW-D10/bool` | `if p then true else false` is `p` | `Value(p)` |
| `RW-C01/value` | `Option.map f None` is `None` | `Value(f)`, the definition |
| `RW-C03/value` | `Option.map f (Some v)` is `Some (f v)` | `Value(f)`, `Value(v)`, the definition |
| `RW-C04/some`, `/none` | `Option.bind f (Some v)` is `f v`, and of `None` it is `None` | `Value(f)`, `Value(v)`, the definition |
| `RW-C06/some`, `/none` | `Option.with_default d (Some v)` is `v`, and of `None` it is `d` | `Value(d)`, `Value(v)`, the definition |
| `RW-N01/literal` | Operators of literals are the literal they give: `+`, `-`, `*`, unary `-` and the comparisons of each number with a width, `/` of all of them, and `%` of integers | The type of each operand is that of the operator |

`Option` here is the one of the Prelude. `Option.map` and `Option.bind` are their
pure copies, which the IR calls `map_pure` and `bind_pure`. The **definition** is a
premise with a step of its own: the function has to compute to the `match` of the
standard library, the arm of `None` first. So a proof holds only in a program with
this code, and no other function of the same type will do. A `match` of data that a
program declares, one with a name for a part that it does not use, and a tuple of
three parts have no variant. A rewrite of them can still have a proof that both
sides compute to the same.

Checked by: `flick-core/src/logic/rewrite/registry/tests.rs`, which reads the
tables of this page. A rename of a pass, a test or a theorem named here needs
`cargo test -p flick-core --lib logic::rewrite::registry`.
