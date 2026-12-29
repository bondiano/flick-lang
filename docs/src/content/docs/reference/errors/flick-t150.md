---
title: "FLICK-T150"
---

`Buffer.Stack` requests physical host task-stack storage with a statically
known element width, power-of-two alignment, constant `Nat` capacity, scoped
non-escaping lifetime, and proven byte budget (including alignment padding,
nested call frames, and 4,096 bytes of cleanup headroom).

The compiler or build driver raises `FLICK-T150` when:

- the layout or capacity is dynamic or polymorphic (for example via
  `Buffer.with_size`), or the alignment is not a power of two at least the
  element width (up to 4,096 bytes);
- the required bytes plus nested call frames and cleanup headroom exceed the
  frame budget (64 KiB default, 16 KiB inside concurrent fibers) or cannot be
  bounded statically because of recursion;
- the buffer handle escapes through a return value, escaping closure capture,
  foreign call, transfer, tail call, or crosses a suspension or async boundary;
- the selected target cannot certify physical host stack placement. Only
  native LLVM targets (`linux-x86_64`, `linux-aarch64`) advertise
  `memory.host-stack`. JavaScript local bindings, Go fixed arrays, WebAssembly
  linear scratch, and VM frame vectors are not proof of physical host stack
  placement and are explicitly refused.

Where portable bounded frame-scoped storage is sufficient, use `Buffer.Frame`
(`Memory.Placement.VmFrame`), `Buffer.Local`, `Arena`, or `Static.area`
instead. Ordinary `Buffer` values remain legal on every target.
