---
title: "FLICK-P068"
---

An official package names the version of the roles its modules declare with
`@lang`: `roles` in `[package]` of its manifest.

```toml
[package]
name = "std"
version = "0.3.0"
flick = ">=0.3, <0.4"
roles = 1
```

The compiler relies on those roles: on their names, on the package that
declares each, and on their types. It builds an official package in only
when the package names this compiler's version of the roles, or names none
and declares no role. A package made for another version is rejected before
any module is checked, since the compiler would read its roles wrong.

Use the release of the package made for this compiler: drop its pin from
`flick.lock` and run `flick install`, or point `FLICK_STD_PATH` at the
packages of the checkout the compiler is built from.
