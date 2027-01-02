---
title: "FLICK-T148"
---

The arguments of a direct call make a `require` clause false. Flick rejects
the call during ordinary type checking, even if the caller has no contract.

```flick fail T148
withdraw : Int -> Int -> Int
let withdraw balance amount
where
  require (0 <= amount && amount <= balance)
=
  balance - amount

let remaining = withdraw 1000 (500 + 600)
```

The amount is `1100`, which exceeds the balance of `1000`. Use an amount
within the balance.

```flick
withdraw : Int -> Int -> Int
let withdraw balance amount
where
  require (0 <= amount && amount <= balance)
=
  balance - amount

let remaining = withdraw 1000 350
```

If the arguments come from user input, check them before the call.
`require` adds no runtime check. When proving a caller's contract,
`flick prove` also checks that the caller establishes the precondition
(`FLICK-T088`).
