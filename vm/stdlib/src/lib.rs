//! Tier-neutral standard primitive library, cooperative runtime helpers, CLI
//! engine, formatting, test discovery helpers, and host hooks shared across
//! all Flick VM tiers.
//!
//! Strictly `#![forbid(unsafe_code)]` and `wasm32`-clean.

#![forbid(unsafe_code)]
#![allow(
    clippy::many_single_char_names,
    reason = "primitive and VM algorithms use concise mathematical names matching the formal specs"
)]

use flick_core::ir::BinOp;
use flick_core::ir::memory::{HostPrimitive, HostServiceIntrinsic, Intrinsic};
use flick_core::numeric::Num;
use flick_vm_core::{Error, Heap, Value};

pub mod cli;
pub mod ffi_abi;
pub mod foreign_bridge;
pub mod format;
pub mod hooks;
pub mod host;
pub mod host_callbacks;
pub mod primitives;
#[cfg(test)]
mod record_overlay_tests;
pub mod runtime;
pub mod session_types;
pub mod test_helpers;

pub use flick_vm_core::accounting::{
    Accounting, CountingHooks, Fuel, FuelCounter, Unmetered, charge, with_alloc_accounting,
};
pub use foreign_bridge::HostRuntime;
pub use hooks::{HostContext, HostEnv, VmHooks};
pub use host::{
    DRAW, HostMode, HostServices, HostWaitAction, HostWakeHub, HostWakeKey, MILLIS,
    MONOTONIC_NANOS, NANOS, NativeHostOps, NativeHostState, SessionPluginBridge,
    format_uncaught_cause, format_uncaught_raised,
};
pub use host_callbacks::{ConsoleSink, HostCallbacks, HostFetchRequest, HostFetchResponse};
pub use primitives::{
    DirectCbStep, DirectSortStep, FlatDirectCbStep, FlatDirectSortStep, FlatListCbState,
    FlatListCbStep, FlatListSortState, FlatListSortStep, ListCbState, ListCbStep, ListSortState,
    ListSortStep, SORT_RUN, is_metered_primitive, parse_float, parse_number, resume_direct_sort_by,
    resume_list_cb, resume_list_cb_on, resume_sort_by, resume_sort_by_on, show_value,
    start_list_cb, start_list_cb_on, start_sort_by, start_sort_by_on,
};
pub use runtime::{DEFAULT_VIRTUAL_NOW_NS, FIBER_QUANTUM, QUANTUM_VIRTUAL_NS, with_host_interrupt};

/// Evaluates a binary IR operation (`+`, `-`, `*`, `/`, `%`, `**`, `==`, `!=`,
/// `===`, `<`, `<=`, `>`, `>=`, `&&`, `||`, `++`, list `++`) with caller-supplied
/// fuel and allocation accounting.
pub fn eval_binary(
    heap: &mut Heap,
    op: BinOp,
    left: &Value,
    right: &Value,
    hooks: &mut dyn Accounting,
) -> Result<Value, Error> {
    with_alloc_accounting(heap, hooks, |heap, hooks| {
        primitives::binary_metered(heap, op, left, right, hooks)
    })
}

/// Evaluates a binary IR operation from a two-element operand slice.
pub fn eval_binary_slice(
    heap: &mut Heap,
    op: BinOp,
    args: &[Value],
    hooks: &mut dyn Accounting,
) -> Result<Value, Error> {
    heap.admit_values(args)?;
    eval_binary(heap, op, &args[0], &args[1], hooks)
}

/// Evaluates `BinOp::ListConcat` (`left ++ right`) consuming both owned operands
/// so unaliased backings append in place in amortized O(1) time.
pub fn eval_list_concat_owned(
    heap: &mut Heap,
    left: Value,
    right: Value,
    hooks: &mut dyn Accounting,
) -> Result<Value, Error> {
    with_alloc_accounting(heap, hooks, |heap, _hooks| {
        heap.list_concat_owned(left, right)
    })
}

/// Evaluates boolean negation (`not`).
pub fn eval_not(value: &Value) -> Result<Value, Error> {
    primitives::not(value)
}

/// Evaluates numeric unary negation (`-`) for all numeric types including `BigInt`.
pub fn eval_neg(
    heap: &mut Heap,
    num: Num,
    value: &Value,
    hooks: &mut dyn Accounting,
) -> Result<Value, Error> {
    with_alloc_accounting(heap, hooks, |heap, _| primitives::neg(heap, num, value))
}

/// Evaluates `String.starts_with` / `String.includes` predicates.
pub fn eval_string_predicate(
    heap: &Heap,
    kind: Intrinsic,
    needle: &Value,
    subject: &Value,
) -> Result<Value, Error> {
    primitives::string_predicate(heap, kind, needle, subject)
}

/// Evaluates any pure/metered standard-library primitive intrinsic with
/// caller-supplied fuel and allocation accounting.
pub fn eval_primitive(
    heap: &mut Heap,
    kind: Intrinsic,
    arguments: &[Value],
    hooks: &mut dyn Accounting,
) -> Result<Value, Error> {
    with_alloc_accounting(heap, hooks, |heap, hooks| {
        primitives::metered_primitive(heap, kind, arguments, hooks)
    })
}

/// Evaluates `echo` (`Debug(Echo)`): writes its place and value to the
/// caller's stderr and returns the value.
pub fn eval_echo(
    heap: &mut Heap,
    arguments: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    let before = heap.stats();
    let result = primitives::echo(heap, arguments, hooks);
    let after = heap.stats();
    let alloc_delta = after.allocations.saturating_sub(before.allocations);
    let free_delta = after.frees.saturating_sub(before.frees);
    if alloc_delta > 0 || free_delta > 0 {
        hooks.record_allocation_delta(alloc_delta, free_delta);
    }
    result
}

/// Evaluates `PrintLine`, `Show`, or `Host(_)` intrinsics through the caller's
/// [`VmHooks`] environment and accounting hooks.
pub fn eval_intrinsic(
    heap: &mut Heap,
    kind: Intrinsic,
    value: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    let before = heap.stats();
    let result = primitives::intrinsic_with_hooks(heap, kind, value, hooks);
    let after = heap.stats();
    let alloc_delta = after.allocations.saturating_sub(before.allocations);
    let free_delta = after.frees.saturating_sub(before.frees);
    if alloc_delta > 0 || free_delta > 0 {
        hooks.record_allocation_delta(alloc_delta, free_delta);
    }
    result
}

/// Evaluates a Stage 5 host primitive (`HostPrimitive`) using the caller's
/// [`VmHooks`].
pub fn eval_host_primitive(
    heap: &mut Heap,
    primitive: HostPrimitive,
    value: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    eval_intrinsic(heap, Intrinsic::Host(primitive), value, hooks)
}

/// Evaluates a native Rust VM host service intrinsic (`HostServiceIntrinsic`)
/// using the caller's [`VmHooks`].
pub fn eval_host_service(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    let before = heap.stats();
    let result = host::run_service_with_hooks(heap, op, args, hooks);
    let after = heap.stats();
    let alloc_delta = after.allocations.saturating_sub(before.allocations);
    let free_delta = after.frees.saturating_sub(before.frees);
    if alloc_delta > 0 || free_delta > 0 {
        hooks.record_allocation_delta(alloc_delta, free_delta);
    }
    result
}

/// Structural value equality (`==`) with caller-supplied fuel accounting.
pub fn values_equal(
    heap: &Heap,
    left: &Value,
    right: &Value,
    hooks: &mut dyn Accounting,
) -> Result<bool, Error> {
    primitives::values_equal(heap, left, right, hooks)
}

#[cfg(test)]
mod hooks_tests {
    use std::slice;

    use flick_core::ir::memory::{HostPrimitive, IntIntrinsic, Intrinsic};
    use flick_core::ir::{BinOp, Lit, Pat};
    use flick_vm_core::{Data, patterns};

    use super::*;

    #[test]
    fn counting_hooks_observe_exact_fuel_and_allocations() {
        let mut heap = Heap::new();
        let mut fuel = 100;
        let mut hooks = CountingHooks::new(&mut fuel);
        let text = heap
            .literal(&Lit::String("42".into()))
            .expect("string literal");
        let before_allocs = heap.stats().allocations;

        let res = eval_primitive(
            &mut heap,
            Intrinsic::Int(IntIntrinsic::Parse),
            slice::from_ref(&text),
            &mut hooks,
        )
        .expect("parse int");

        let delta = heap.stats().allocations - before_allocs;
        assert_eq!(hooks.allocations_observed, delta);
        assert_eq!(hooks.fuel_charged, 3); // 1 base + 2 chars
        assert_eq!(fuel, 97);

        heap.drop_values(vec![text, res]).expect("drop values");
        heap.finish().expect("zero leaks");
    }

    #[test]
    fn host_context_routes_stdout_virtual_clock_and_rng() {
        let mut heap = Heap::new();
        let mut fuel = 10;
        let mut stdout = String::new();
        let mut rng = primitives::IsaacRng::from_seed(7.0);
        let expected_draw = primitives::IsaacRng::from_seed(7.0).next_f64();
        let mut ctx = HostContext::new(&mut fuel, HostMode::Deterministic, &mut stdout)
            .with_virtual_now_ns(12_345_000_000)
            .with_seeded_rng(&mut rng);

        let msg = heap.literal(&Lit::String("hi".into())).expect("msg");
        let unit =
            eval_intrinsic(&mut heap, Intrinsic::PrintLine, &msg, &mut ctx).expect("print line");
        assert_eq!(unit, Value::Unit);

        let ms = eval_host_primitive(
            &mut heap,
            HostPrimitive::CurrentTimeMillis,
            &Value::Unit,
            &mut ctx,
        )
        .expect("millis");
        assert_eq!(ms, Value::Float(12_345.0));

        let draw =
            eval_host_primitive(&mut heap, HostPrimitive::RandomNext, &Value::Unit, &mut ctx)
                .expect("random draw");
        assert_eq!(draw, Value::Float(expected_draw));
        assert_eq!(stdout, "hi\n");

        heap.drop_value(msg).expect("drop msg");
        heap.finish().expect("zero leaks");
    }

    #[test]
    fn invalid_internal_boundaries_return_errors_without_slicing_or_losing_fields() {
        let mut heap = Heap::new();
        let input = heap.allocate(Data::Tagged {
            tag: "T.Box".into(),
            ordinary_fields: 2,
            fields: vec![Value::Int(1)],
            layout: None,
        });
        let expected = || Error::InvalidTaggedBoundary {
            ordinary: 2,
            physical: 1,
        };
        for op in [BinOp::Eq, BinOp::NotEq, BinOp::Same, BinOp::NotSame] {
            assert_eq!(
                eval_binary(&mut heap, op, &input, &input, &mut Unmetered),
                Err(expected())
            );
        }
        assert_eq!(heap.field(&input, 0), Err(expected()));
        assert_eq!(heap.project_named(&input, "_tag"), Err(expected()));
        heap.drop_value(input)
            .expect("invalid boundary still drops all physical fields");
        for tag in ["$tuple", "$list", "$match"] {
            let evidence = heap
                .literal(&Lit::String("owned hidden value".into()))
                .expect("evidence");
            let input = heap.allocate(Data::Tagged {
                tag: tag.into(),
                ordinary_fields: 1,
                fields: vec![Value::Int(1), evidence],
                layout: None,
            });
            let expected = || Error::ReservedConstructorEvidence(tag.into());
            assert_eq!(heap.field(&input, 0), Err(expected()));
            let pattern = if tag == "$list" {
                Pat::List(vec![Pat::Wild, Pat::Wild], None)
            } else {
                Pat::Tuple(vec![Pat::Wild, Pat::Wild])
            };
            let mut scratch = vec![];
            assert_eq!(
                patterns::execute(&mut heap, &input, &pattern, &mut 1000, &mut scratch),
                Err(expected())
            );
            assert!(scratch.is_empty());
            if tag == "$list" {
                assert_eq!(
                    eval_binary(&mut heap, BinOp::ListConcat, &input, &input, &mut Unmetered),
                    Err(expected())
                );
            }
            heap.drop_value(input)
                .expect("corrupted metadata does not truncate owned evidence on drop");
            heap.finish()
                .expect("all physical fields released even for rejected internal layout");
        }
    }
}
