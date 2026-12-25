# Changelog

All notable changes to Flick are recorded here. The project follows
[Semantic Versioning](https://semver.org/); before 1.0 a minor release may
break programs.

## Unreleased

- Set a release optimization goal per function with
  [`@optimize(speed)`, `@optimize(size)` or `@optimize(none)`](docs/src/content/docs/reference/syntax.md#optimization-goals).
- `check`, `build`, `test` and `prove` with `--watch`, and `dev`, start on a
  notification of the file system instead of walking the project every
  200 ms; where none come, they walk it as before. A path dependency added
  to `flick.toml` is [followed without a restart](docs/src/content/docs/reference/cli.md).
- Direct WebAssembly reads a byte without an allocation when a `match` takes
  the result of `Bytes.get` apart at once, so such a scan also satisfies
  [`@no_alloc`](docs/src/content/docs/reference/syntax.md#functions-that-do-not-allocate).

## 0.5.0 — 2026-12-25

The fifth release: [CHANGELOG-0.5.md](CHANGELOG-0.5.md).

## 0.4.0 — 2026-12-19

The fourth release: [CHANGELOG-0.4.md](CHANGELOG-0.4.md).

## 0.3.0 — 2026-12-05

The third release: [CHANGELOG-0.3.md](CHANGELOG-0.3.md).

## 0.2.0 — 2026-11-24

The second release: [CHANGELOG-0.2.md](CHANGELOG-0.2.md).

## 0.1.0 — 2026-11-03

The first public release: [CHANGELOG-0.1.md](CHANGELOG-0.1.md).
