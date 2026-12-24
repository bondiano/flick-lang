---
title: "FLICK-T146"
---

`flick prove` established that no input satisfies all the `require` clauses
together. The contract holds vacuously. Its `ensure` clauses tell you nothing
about the result for any actual call.

Check the bounds and the direction of each comparison. For example,
`require (x >= 4)` together with `require (x <= 2)` rules out every integer.
If the intended interval is 2 through 4, use `require (2 <= x && x <= 4)`
and run `flick prove` again.

This warning is emitted when checking the certificate rules out every path
before reaching the body. It does not establish that other contracts have
a satisfying input. Use `--warnings-as-errors` to fail the command on it.
