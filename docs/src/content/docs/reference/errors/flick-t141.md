---
title: "FLICK-T141"
---

A `provide` block whose body is only another `provide` block is an error,
with a safe fix that writes their providers as one list:
`provide a { provide b { body } }` is `provide a, b { body }`.
`[lint] provider-lists = "warn"` in `flick.toml` makes it a warning and
`"off"` turns it off; `flick fmt` makes the fix as well.

A list installs its providers from left to right, each in the scope of
the ones before it, which are the scopes the nested blocks give, so the
program runs the same. Lists join too, outer providers first:
`provide a, b { provide c { body } }` and
`provide a { provide b, c { body } }` are both `provide a, b, c { body }`,
and a chain of three or more blocks is one report with one fix.

Only a block that holds nothing but the inner block is reported: another
statement or a `let` beside it, or another form between the two, such as
parentheses or a `try`, keeps the blocks apart. So does a comment between
the outer block's last provider and the inner `provide`, or between the
closing braces, since the list has no place for it; such a comment can
say why the blocks stay nested. A comment inside the inner block stays
where it is.

```flick fail T141
module App.Example exposing (run)

service Log =
  write : String ->{} Unit

service Clock =
  now : Unit ->{} Int

run : Log.Impl -> Clock.Impl -> Unit ->{} Int
let run log clock () =
  provide Log log {
    provide Clock clock { Clock.now () }
  }
```

The fix writes:

```flick
module App.Example exposing (run)

service Log =
  write : String ->{} Unit

service Clock =
  now : Unit ->{} Int

run : Log.Impl -> Clock.Impl -> Unit ->{} Int
let run log clock () =
  provide Log log, Clock clock { Clock.now () }
```
