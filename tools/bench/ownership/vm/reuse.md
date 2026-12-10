# Incremental cost of the VM's record uniqueness guard

This probe times the three-field record update used by the Engine. The baseline uses the existing checked `update_labels` path with FBIP enabled. On a fresh record whose only reference is carried through the loop, the candidate runs a private copy of the exact same update with the `references == 1` test removed. Both paths still check storage reuse policy, validate the record and fields, charge fuel, release operands and maintain VM heap statistics.

Build from the repository root with Python 3, Git, tar and the pinned Rust toolchain:

```sh
python3 tools/bench/ownership/vm/reuse_build.py
probe=target/ownership-vm-reuse/release/ownership-reuse-probe
"$probe" baseline local 1000000
"$probe" candidate local 1000000
"$probe" baseline shared 100000
"$probe" candidate shared 100000
```

The build script exports commit `feaee23e3d18d307241784e07732398282abaa3c` into a temporary directory, verifies the SHA-256 of `record_update.rs`, and generates the specialization there. Existing update entry points keep their original code. The only public probe API runs the closed fixture. The shared fixture duplicates the record before every update and always calls the original checked path. It reads every retained version after the write.

For `n` updates, each local variant must record `n` reuses and zero new VM cells; both shared runs must record `n` new cells and `n` fallbacks. Each run must use exactly `28n` fuel, preserve the two untouched fields, and release all VM objects. The reported elapsed time covers the update loop, operand cleanup and shared-snapshot verification. Process startup, bytecode dispatch and source-level ownership proof construction lie outside this kernel. Alternate execution order across fresh processes and keep the raw distribution; the existing dynamic test may already be cheap on a predictable path.

[Original update](../../../../flick-vm/src/reference/record_update.rs) · [Engine dispatch](../../../../flick-vm/src/engine/machine_ops.rs) · [Probe workload](reuse_probe.rs) · [Overlay builder](reuse_build.py)
