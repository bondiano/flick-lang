---
title: "FLICK-R016"
---

A module marks a declaration with `@lang`, or a module of a source package
binds an export of `flick:`, the runtime of Flick. Lang items are what the
compiler relies on, such as `Option` for `?` or `flat_map` for `do`, and the
runtime's exports are its own: only the built-in modules declare and bind
them. The modules of an official package are built in when it comes from a
trusted source: an official release (`std = "0.4.0"`), `FLICK_STD_PATH`, or
the checkout the compiler is built from. A copy or a fork elsewhere loads as
an ordinary package, which may do neither. Remove the attribute: a program's
own types and functions need none.

A `@capability` claim outside the built-in modules is reported too when no
`@reviewed` stands with it. The claim gives `Send`, `Share` or
`DeepImmutable` to a type whose representation the compiler cannot see, so
someone must have checked that representation: `@reviewed` names the package
and the fingerprint of the version that was reviewed. Write it before the
type, with its claims, or remove the claims.

```flick
module App.Handles exposing (Pool)

@reviewed "native-pool@3.0.1 sha256:9f86d081884c7d659a2feaa0c55ad015a3bf4f1b2b0b822cd15d6c15b0f00a08"
@capability Share when Share a
type Pool a
```

```flick
module App.Ids exposing (UserId)

type UserId = UserId Int
```
