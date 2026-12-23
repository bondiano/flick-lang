# Changelog of Flick 0.3

## 0.3.0 — 2026-12-05

The third public release. Before 1.0 a minor release may break programs:
the **Breaking** section lists what to change, and `flick fmt`,
`flick check --fix` and `flick migrate numbered-placeholders` rewrite most
of it.

### Language

- **Canonical functions:** operator sections `(+)`, `(* 2)`, `(10 /)`,
  expression sections `(_.price * 0.9)` and `(_2 - _1)` with numbered
  placeholders, and a bare `not` stand for the functions they spell, with
  the same types, effects and code.
- **Multi-clause functions:** a `fun` can open with pattern clauses,
  `| Some x, Some y -> …`, the comma separating curried arguments.
- **`use p <- e`** passes the rest of a block to `e` as a callback.
- **Field accessors:** `.address.city` and optional steps `.?address.?city`
  are functions; release builds inline known projections, also across
  modules through versioned summaries in the IR.
- **Record spread:** `{ ...r; x = value }` composes records in source
  order, the rightmost field and its type winning.
- **Type-level computation:** kind signatures and `type let` functions
  over types, rows, records, exact numbers and symbols, reduced by one
  evaluator; a recursive `type let` must decrease one of its arguments.
- **Native types:** `@native when js || go` after the variants makes a type
  the backend's own where the condition holds, its constructors the Flick
  representation elsewhere (`FLICK-F016`, `FLICK-F017`).
- **Inference:** a function applied where it is written takes its
  argument's type, as `(fun h -> h ()) say` does.

### Tooling

- **The VM target.** `--target vm` runs programs in process on register
  bytecode, with integer loops and pure regions compiled through Cranelift,
  effects, fibers, layers, scopes and HTTP servers. `flick build --target vm
  --exe` builds standalone executables, and the release archives ship
  `flick-vm`, which runs `.fvm` images. The VM saves and loads images,
  hot-swaps definitions with typed state migrations, sandboxes sessions,
  runs on wasm32, and takes plugins that add intrinsics, host functions and
  passes.
- **The REPL.** `flick repl` evaluates phrases on the VM, JS or Go with line
  editing, completion, typed holes, `:fix`, code views (`:js`, `:go`, `:ir`,
  `:bc`), `:time`, `:alloc`, `:profile`, `:compare` and images; `--listen`
  serves editors and `--attach` joins a running VM. The site has a browser
  REPL whose sessions are shared by link.
- **`flick/wasm`:** a backend for WASI commands, WIT components and core
  modules with a JavaScript loader for Node.js and browsers; typed Flick
  compiler plugins build as components.
- **Go and JavaScript output:** whole-program specialization, Go structs
  for closed records, unboxed slices, tuples and ADTs on typed paths,
  direct bindings of Go packages, FFI callbacks (`FuncRef`) and `@export`
  host names; release builds evaluate more known code at compile time.
- **Standard library:** `OrderedMap`, `OrderedSet`, `PriorityQueue`, the
  `.fln` format with a Schema-driven codec, and Flick bodies for `String`,
  the list functions, `HashMap`, `HashSet`, `BigDecimal`, `Chunk` and
  `NonEmpty`, so a backend needs fewer native primitives.
- **Editor:** fixes of every safe problem in a document, a selection or the
  project; proof goals and terms at the cursor; completion, hover and
  expansion of sections; conversion of a `match` to clauses.
- **Plugins** declare their block heads, watched files, derives and checked
  `@attributes` on declarations, variants and record fields.
- **`flick upgrade`** updates a compiler and `flick-vm` installed with
  `install.sh` on macOS and Linux.

### Breaking

- **Record updates:** `{ r with x = value }` is `{ ...r; x = value }`.
- **Numbered placeholders:** `_1`, `_2`, … are placeholders, never names
  (`FLICK-S020`…`S022`); `flick migrate numbered-placeholders --write`
  renames old ones.
- **Shortest functions are required:** `[lint] short-functions =
  "require"`, the default, makes a `fun` that a shorter form spells an
  error (`FLICK-T097`) with a safe fix, which `flick fmt` and
  `flick check --fix` apply; `"warn"` or `"off"` keeps the old forms.
- **Lua** is no longer in this repository: its backend is
  [bondiano/flick-lua](https://github.com/bondiano/flick-lua), pinned with
  `[build.backend]`.
- Interfaces (`.iface`), the IR (`0.21.0`), the plugin protocol (`0.6.0`)
  and the backend components have new versions: rebuild dependencies and
  plugin components with 0.3; older plugin components report `FLICK-P035`.
