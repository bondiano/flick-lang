---
title: "FLICK-F001"
---

Foreign metadata must fit the signature, the mode, and the active backend's
adapter rules: core contract words require `arity` to be at most the number of
parameters (`arity 0` drops a first `()` argument), `optional i` to name an
`Option` argument, `nullable` to have an `Option` result, `owned i` to name a
valid argument, and `catch` to be used on a mode that can fail. Backend-declared
adapter words (such as `this`, `variadic`, and `cancel signal` /
`cancel context` on `flick/js` and `flick/go`, or custom words declared by
another backend) are validated against the binding by that backend.
A function that takes a `Range` or a `Writer` only borrows its elements: its
row is the `mut u` of that loan and nothing else, and it has `retention call`
and `reviewed` ([elements in place](../../ffi/#storage-mutation-borrowing-and-retention-at-the-boundary)).
`foreign sync` and `foreign async` are words of before: without a mode word
the signature tells how the host is called.

```flick
now_millis : Unit ->{IO} Float
foreign now_millis from global "Date.now"
  arity 0
```
