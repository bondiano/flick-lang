---
title: "FLICK-R016"
---

A module marks a declaration with `@lang`, or a module of a source package
binds an export of `flick:`, the runtime of Flick. Lang items are what the
compiler relies on, such as `Option` for `?` or `flat_map` for `do`, and the
runtime's exports are its own: only the built-in modules declare and bind
them. The modules of an official package are built in when it comes from a
trusted source: an official release (`std = "0.3.0"`), `FLICK_STD_PATH`, or
the checkout the compiler is built from. A copy or a fork elsewhere loads as
an ordinary package, which may do neither. Remove the attribute: a program's
own types and functions need none.

```flick
module App.Ids exposing (UserId)

type UserId = UserId Int
```
