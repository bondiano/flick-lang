# Lishp — reference project for the "Build a Lisp Interpreter" course

A complete, readable tree-walking Lisp interpreter written in idiomatic Flick
for the [Build a Lisp interpreter](../../docs/src/content/docs/course/lisp/index.mdx)
course.

## Modules

- `src/Lishp/Value.fl` — `Value` ADT (`VInt BigInt`, `VList`, closures, macros,
  special forms, operators, predicates), mutable lexical `Env` frames (`Ref` +
  `HashMap`), formatting, and structural equality.
- `src/Lishp/Parser.fl` — linear-time index-based recursive-descent reader.
- `src/Lishp/Parameters.fl` — parameter list parser for `(a b)` and `(a . rest)`.
- `src/Lishp/Operators.fl` — binary arithmetic, string concatenation, and
  comparison predicates.
- `src/Lishp/Eval.fl` — direct-style evaluator using Flick algebraic effects
  (`EvalError`, `Ref`, `scope`/`defer` macro binding restoration) and a
  tail-call loop (`Step`).
- `src/App/` — declarative `cli` command line (`Commands.fl`), REPL and
  `std.lsp` loader (`Handlers.fl`), cross-target stdin layer (`Stdin.fl`), and
  entry point (`Main.fl`).
- `std.lsp` — standard library written in Lishp (`defn`, `defmacro`, `cond`,
  `when`, `and`, `or`, `foldl`, `map`, `filter`, `range`, `match`, `+=`, `-=`).

## Build, test, and run across targets

From `examples/lishp/`:

```sh
cd examples/lishp

# Type-check and format-check
flick fmt --check
flick check --warnings-as-errors

# Flick VM (.fvm image or standalone executable)
flick test --target vm
flick build --target vm
flick run --target vm -- run --eval '(range 1 6)'
flick run --target vm -- run demo.lsp

# Go native binary
flick test --target go
flick build --target go
./dist/flick-main run --eval '(range 1 6)'
./dist/flick-main run demo.lsp
./dist/flick-main repl

# Node.js (`effect` runtime for `cli`)
flick test --target js --runtime effect
flick build --target js --runtime effect
node ./dist/flick-main.js run --eval '(range 1 6)'
node ./dist/flick-main.js run demo.lsp
```
