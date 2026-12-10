# Bounded projection on the counted VM heap

The probe exercises the named-layout heap operations in the uninstrumented the Engine field-read path at `feaee23e3d18d307241784e07732398282abaa3c`. Both variants use `Heap::new()`, which enables storage reuse. The timed loop excludes bytecode dispatch, type checking, process startup and teardown.

- **Local baseline.** `Heap::project_named` returns an owned field token. The reader observes the child's constructor tag, then releases the token.
- **Local candidate.** The same reader uses `Heap::named_field` while the record remains live. This checked loan ends before any heap mutation. Sharing an immutable receiver is compatible with this optimization. A production backend must establish the loan's lifetime at the use site.
- **Shared control.** The reader retains both the old record and its projected child. Updating the record forces a reuse fallback. The probe verifies the old and new field values independently, releases both records and then reads the escaping child. Both variants select the owned path in this case.

The local inputs alternate between boxed constructors with tag lengths 3 and 7. A run of `n` reads must produce `10 * floor(n / 2) + 3 * (n % 2)`. The heap must finish with zero live objects. The allocation counter counts VM cells. The reported nanoseconds measure host time inside the probe.

From the repository root:

```sh
cargo build --locked --release -p flick-vm --no-default-features --features record-shapes --example ownership_projection_bench
target/release/examples/ownership_projection_bench baseline local 5000000
target/release/examples/ownership_projection_bench candidate local 5000000
target/release/examples/ownership_projection_bench baseline shared 100000
target/release/examples/ownership_projection_bench candidate shared 100000
```

Each process emits one JSON sample. Alternate baseline/candidate order across repetitions. Compare elapsed time within each workload. The local case expects one fewer counted duplication and release per read, with zero VM cell allocations in either timed loop. The shared case must keep both duplications and one reuse fallback per iteration.

[Probe source](../../../../flick-vm/examples/ownership_projection_bench.rs) · [Engine read path](../../../../flick-vm/src/engine/machine_record_fields.rs) · [Heap projections](../../../../flick-vm/src/reference/allocation.rs)
