# Record spread

Status: accepted
Class: feature

## Problem

The old record update syntax only replaces existing fields of the same type.
Programs need to compose structural records, including fields whose names are
known only when a polymorphic function is instantiated.

## Decision

A record expression contains explicit fields and `...expression` entries in
source order. Later entries replace earlier fields, including their types.
Explicit labels cannot repeat in one expression. Every operand executes once,
left to right, even if a later entry replaces all its fields. The result is a
shallow immutable record with canonical labels; foreign objects are not operands.

The compiler owns `Record.Overlay a b out | a b -> out`. The relation is erased
at runtime and determines `out` from both inputs. Unknown right tails remain
constraints because they can replace any left label. Eligible local bindings
generalize these constraints together with their functional-dependency outputs.
The ordinary restrictions on generalization and top-level signatures still apply.

The portable IR has a distinct `RecordOverlay` operation. Its memory intrinsic
is shared by both VM tiers; each backend implements the same field-map contract.
The existing internal `Update` retains its same-shape, same-type meaning.
TypeScript projection derives output types from the input types rather than
exposing a freely chosen output parameter. Model schemes retain the erased
relation as logical evidence.

## Alternatives considered

**Only rename `with`.** This does not provide the requested composition or
shape-changing updates.

**Reuse disjoint union or row union.** Disjoint union rejects overlapping fields;
ordinary row union unifies overlapping field types. Neither has right precedence.

**Change `Update` in place.** Its model, memory and backend contracts assume
existing fields of the same type. A separate operation preserves those contracts.

**Add a general row type operator.** A new type form would expand normalization,
unification and serialization. Existing constrained schemes can express the
relation and propagate it through local aliases and higher-order functions.

**Infer arbitrary class constraints.** Only the compiler-owned `Overlay`
relation is eligible for automatic generalization; unrelated class inference
keeps its existing policy.

## Acceptance criteria

- Multiple and interleaved spreads work on closed and polymorphic records.
- Right precedence, field types, effects, captures and value lifetimes agree
  across native/browser compilers, JS, Go and both VM tiers.
- Old source syntax is rejected and tracked programs/documentation are migrated.
- The independent model and Lean record proofs cover the new field-map contract.
- No unchecked output type parameter, new model gap or relaxed budget is added.

## Risks

An unknown right tail must not preserve a left field speculatively. Constraint
ownership and functional-dependency coherence must survive local generalization.
Canonicalizing fields must not reorder operand evaluation or keep overwritten
owned values alive. Targeted regressions cover these boundaries before broad
compiler, runtime and model validation.
