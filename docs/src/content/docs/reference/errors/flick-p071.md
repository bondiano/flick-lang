---
title: "FLICK-P071"
---

Code pinned by its reference, `<group>:<member>`, did not load, so nothing
ran. `flick run --target vm --store <dir> --code <ref>` and the REPL's
`:pin` and `-- code:` load the member from the store alone. Loading fails
when the group or an object of the program's closure is missing from the
store, when the store has no VM image recorded for this compiler and profile,
when the member is out of range or is no value, when the image's contract
differs from the one the program pins, or when the member needs a capability
the instance does not grant. The message names the case.

Pin the code again with the compiler that loads it, then use the reference
the build prints:

```sh
flick build --target vm --store ../pins
```
