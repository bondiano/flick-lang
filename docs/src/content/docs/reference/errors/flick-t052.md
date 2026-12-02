---
title: "FLICK-T052"
---

Retired. The compiler reported a `fun` that only passes its parameter on,
`fun x -> f x`, with a fix to `f` or to `f a`. That fix could make `f a`
run once when the function was made instead of at each call. `FLICK-T097`
now reports such a `fun` with a form that keeps when each part runs: see
`flick explain T097`.

The code remains registered for historical diagnostics and is never reused.
