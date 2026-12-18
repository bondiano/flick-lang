---
title: "FLICK-C003"
---

Two instance heads can satisfy the same constraint after aliases expand.
A more specific head, a different context or a different import order cannot
resolve the overlap. Keep one instance or give the special case a nominal
wrapper.

In `std`, `From B A` also supplies `Into A B`. If both declarations implement
the same conversion, keep `From B A` and write `into` at sites that relied
on `@implicit`. The generated instance requires an explicit call. If the
implementations differ, move one operation to a named function and update
its callers, including any implicit uses.

Flick reserves `Into T T` for identity. Remove a handwritten `Into T T` or
`From T T` that returns its input unchanged. Replace calls to that
`from_value` with the value itself. If the method changes the value, move
its body to a function and call it explicitly wherever that behavior matters.

```flick fail C003 C006
instance Show a => Show (List a) =
  show : List a -> String
  let show items = "[…]"

type Numbers = Numbers (List Float)

instance Show Numbers =
  show : Numbers -> String
  let show numbers = "numbers"
```
