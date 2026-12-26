---
title: "Implementation decisions"
---

## Compiler architecture

The compiler is written in Rust around a single-analysis frontend: `flick-core`
parses, expands plugins, resolves module contracts and checks each module once,
feeding every downstream consumer from the resulting `Typing` tables, `.iface`
metadata and lowered IR. Code generators, the proof and contract solver,
TypeScript declaration emitters, the language server, the in-browser playground
and the virtual machine never re-infer a Flick type, effect row or region
capture on their own. The Flick checker is the sole source of truth for types,
effects, regions and diagnostics; TypeScript and Go toolchains check only the
projections or target artifacts emitted from that analysis.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 820 524" role="img" aria-label="Flick compiler pipeline from source files through plugin expansion and single-pass type checking to proofs, TypeScript projections, IDE services, sandboxed WebAssembly backends and the ownership virtual machine">
  <path class="arch-rail arch-violet" d="M 170 68 L 188 68 M 384 68 L 402 68 M 592 68 L 610 68"/>
  <path class="arch-rail-thin arch-violet" d="M 181 63 L 187 68 L 181 73 M 395 63 L 401 68 L 395 73 M 603 63 L 609 68 L 603 73"/>
  <path class="arch-rail arch-violet" d="M 708 118 L 708 128 Q 708 136 700 136 L 44 136 Q 36 136 36 144 L 36 456"/>
  <path class="arch-rail arch-cobalt" d="M 36 179 Q 36 187 44 187 L 72 187 M 430 187 L 448 187"/>
  <path class="arch-rail arch-amber" d="M 36 261 Q 36 269 44 269 L 72 269 M 430 269 L 448 269"/>
  <path class="arch-rail arch-violet" d="M 36 354 Q 36 362 44 362 L 72 362"/>
  <path class="arch-rail arch-coral" d="M 324 362 L 342 362"/>
  <path class="arch-rail arch-green" d="M 520 362 L 538 362"/>
  <path class="arch-rail-thin arch-coral" d="M 335 357 L 341 362 L 335 367"/>
  <path class="arch-rail-thin arch-green" d="M 531 357 L 537 362 L 531 367"/>
  <path class="arch-rail arch-coral" d="M 36 456 Q 36 464 44 464 L 72 464"/>
  <path class="arch-rail arch-green" d="M 358 464 L 376 464"/>
  <path class="arch-rail-thin arch-green" d="M 369 459 L 375 464 L 369 469"/>
  <rect class="arch-box" x="14" y="20" width="156" height="96"/>
  <rect class="arch-bar-violet" x="14" y="20" width="4" height="96"/>
  <text class="arch-title" x="26" y="40">Sources</text>
  <text class="arch-mono" x="26" y="60">.fl, .test.fl</text>
  <text class="arch-mono" x="26" y="78">.fln, plugin load</text>
  <text class="arch-sub" x="26" y="97">UTF-8 byte spans</text>
  <rect class="arch-box" x="188" y="20" width="196" height="96"/>
  <rect class="arch-bar-amber" x="188" y="20" width="4" height="96"/>
  <text class="arch-title" x="200" y="40">Syntax &amp; Plugins</text>
  <text class="arch-mono" x="200" y="60">CST + AST · HeadCatalog</text>
  <text class="arch-sub" x="200" y="78">plugins/* · WASM 0.7.0</text>
  <text class="arch-sub" x="200" y="97">@attributes, expand, derive</text>
  <rect class="arch-box" x="402" y="20" width="190" height="96"/>
  <rect class="arch-bar-violet" x="402" y="20" width="4" height="96"/>
  <text class="arch-title" x="414" y="40">Project &amp; Modules</text>
  <text class="arch-mono" x="414" y="60">project::load (DAG)</text>
  <text class="arch-sub" x="414" y="78">ModuleStore &amp; templates</text>
  <text class="arch-sub" x="414" y="97">Imports &amp; companions</text>
  <rect class="arch-box-hub" x="610" y="14" width="196" height="104"/>
  <rect class="arch-bar-violet" x="610" y="14" width="5" height="104"/>
  <text class="arch-title" x="623" y="36">Checker (types)</text>
  <text class="arch-sub" x="623" y="55">Bidirectional, higher-rank</text>
  <text class="arch-sub" x="623" y="72">Rows, services, Layer.run</text>
  <text class="arch-sub" x="623" y="89">Classes, GADTs, T.prove</text>
  <text class="arch-mono" x="623" y="107">Regions ^c · Typing</text>
  <rect class="arch-box" x="72" y="152" width="358" height="70"/>
  <rect class="arch-bar-cobalt" x="72" y="152" width="4" height="70"/>
  <text class="arch-title" x="84" y="172">Proofs &amp; Contracts (logic)</text>
  <text class="arch-sub" x="84" y="191">PureTotalV1: proof … where …, law, lawful (erased)</text>
  <text class="arch-sub" x="84" y="209">PureTotalV2 + omega: flick prove (require / ensure)</text>
  <rect class="arch-box" x="448" y="152" width="358" height="70"/>
  <rect class="arch-bar-cobalt" x="448" y="152" width="4" height="70"/>
  <text class="arch-title" x="460" y="172">Interfaces &amp; TypeScript</text>
  <text class="arch-sub" x="460" y="191">.iface v35: types, templates, data/dict ABI, hashes</text>
  <text class="arch-sub" x="460" y="209">codegen/ts: strict .d.ts, --typescript, Promise</text>
  <rect class="arch-box" x="72" y="234" width="358" height="70"/>
  <rect class="arch-bar-amber" x="72" y="234" width="4" height="70"/>
  <text class="arch-title" x="84" y="254">Language Server (ide, flick/src/lsp)</text>
  <text class="arch-sub" x="84" y="273">Incremental sync, worker thread, UTF-16 spans</text>
  <text class="arch-sub" x="84" y="291">Hover, go-to-def, rename, fixes, .fln &amp; plugin IDE</text>
  <rect class="arch-box" x="448" y="234" width="358" height="70"/>
  <rect class="arch-bar-amber" x="448" y="234" width="4" height="70"/>
  <text class="arch-title" x="460" y="254">Projections &amp; Browser Core</text>
  <text class="arch-sub" x="460" y="273">js:content-mapper: .d.fl.ts TypeScript span maps</text>
  <text class="arch-sub" x="460" y="291">flick-wasm (/play/): embedded-std, ide &amp; Workers</text>
  <rect class="arch-box" x="72" y="318" width="252" height="88"/>
  <rect class="arch-bar-violet" x="72" y="318" width="4" height="88"/>
  <text class="arch-title" x="84" y="338">Portable IR 0.20 &amp; Opt</text>
  <text class="arch-sub" x="84" y="357">ir/lower + pooled IrType</text>
  <text class="arch-sub" x="84" y="374">opt: inline, fuse, SRA, lazy</text>
  <text class="arch-mono" x="84" y="392">decision, layout, specialize</text>
  <rect class="arch-box-sandbox" x="342" y="318" width="178" height="88"/>
  <text class="arch-title" x="354" y="338">WASM Host 0.1.0</text>
  <text class="arch-mono" x="354" y="357">inputs.read only</text>
  <text class="arch-sub" x="354" y="374">2x generate gate</text>
  <text class="arch-sub" x="354" y="392">SHA-256 + [tools]</text>
  <rect class="arch-box" x="538" y="318" width="268" height="88"/>
  <rect class="arch-bar-green" x="538" y="318" width="4" height="88"/>
  <text class="arch-title" x="550" y="338">Component Targets</text>
  <text class="arch-mono" x="550" y="357">flick/js: ESM/CJS · rt | effect</text>
  <text class="arch-mono" x="550" y="374">flick/go: unboxed Go + flickrt</text>
  <text class="arch-mono" x="550" y="392">[build.backend]: external WASM</text>
  <rect class="arch-box" x="72" y="420" width="286" height="88"/>
  <rect class="arch-bar-coral" x="72" y="420" width="4" height="88"/>
  <text class="arch-title" x="84" y="440">Ownership IR (Phase M)</text>
  <text class="arch-mono" x="84" y="459">opt/perceus -&gt; flick-ir/memory</text>
  <text class="arch-sub" x="84" y="476">dup/drop, FBIP Reuse, ValueRep</text>
  <text class="arch-sub" x="84" y="493">Arenas &amp; C0-C6 LIFO scopes</text>
  <rect class="arch-box" x="376" y="420" width="430" height="88"/>
  <rect class="arch-bar-green" x="376" y="420" width="4" height="88"/>
  <text class="arch-title" x="388" y="440">In-Process VM &amp; Formal Oracles</text>
  <text class="arch-mono" x="388" y="459">flick-vm (.fvm): Engine (default) &amp; Reference</text>
  <text class="arch-sub" x="388" y="476">stdlib kernel · repl · hot swap · flick-vm-wasm</text>
  <text class="arch-sub" x="388" y="493">Differential parity: flick-model &amp; Lean 4 (formal/)</text>
  <circle class="arch-station" cx="708" cy="118" r="5"/>
  <circle class="arch-station" cx="36" cy="179" r="4.5"/>
  <circle class="arch-station" cx="36" cy="261" r="4.5"/>
  <circle class="arch-station" cx="36" cy="354" r="4.5"/>
  <circle class="arch-station" cx="36" cy="456" r="4.5"/>
</svg>
</div>
<figcaption><b>Single-analysis fan-out.</b> Every output branches from the checked module in <code>flick-core/src/types</code>: proofs and contracts, <code>.iface</code> v35 files and strict TypeScript projections, IDE queries and browser workers, portable <code>0.28.0</code> IR for sandboxed WebAssembly backends, and Perceus ownership IR for <code>flick-vm</code>.</figcaption>
</figure>

| Component | Where | Responsibility |
| - | - | - |
| Diagnostics & spans | `flick-diagnostics/src/` | source maps, UTF-8 byte spans, structured code fixes, the `codes!` registry and `explain/<CODE>.md` documentation |
| Parser, CST & `.fln` | `flick-syntax/src/syntax/`, `flick-core/src/fmt`, `flick/src/fln_files.rs`, `packages/std/src/Fln*` | layout-aware recursive descent + Pratt parser building a lossless CST and typed AST; `fmt` formats the CST and verifies AST equivalence; `.fln` (Flick Literal Notation) codec in `fln`/`fln-literals` for CLI/LSP and pure-Flick `Fln` modules in `std` |
| Plugin system | `flick-plugin/`, `flick-core/src/plugin`, `plugins/*`, `flick/src/plugins/` | built-in Rust plugins (`cli`, `derive`, `refined`, `sql`, `test`, `ui`) and sandboxed `flick:plugin@0.7.0` WebAssembly components: `metadata` (`heads`, `watch`, `derives`, `@attributes`, `projections`, `own_codes`), `load`, `collect`/`publish`, `expand`, `derive`, typed `check` / `check-calls` / `check-structure` / `project-facts`, IR `transform`, post-build `emit`, IDE/format hooks and `flick:command@0.1.0` commands (see [Plugins](../../reference/plugins/)) |
| Project loader & modules | `flick-core/src/project`, `flick-core/src/resolve`, `flick/src/package_cache.rs` | workspaces, `flick.lock`, target preflight, parallel level-by-level DAG checking on native hosts, persistent `PackageCache` & `ModuleStore` caching, parameterized/higher-order module instantiation, companion visibility (`Foo.test.fl`) and unused-code warnings |
| Type, effect & region checker | `flick-core/src/types` | kinds and explicit/inferred variance; bidirectional higher-rank inference; open record and effect rows; services and `Layer.run` lifetime soundness (`FLICK-G003`); classes, functional dependencies, `deriving` and GADTs; `T.prove` refinement discharge; capture sets and scoped regions |
| Proofs & contracts | `flick-core/src/logic` | `PureTotalV1` terminating kernel for `proof … where …`, `law` and `lawful` declarations (erased before codegen); `PureTotalV2` + `omega` linear integer solver and `ContractCert` checker for `where require … ensure …` function contracts in `flick prove` (see [Proofs](../../reference/proofs/)) |
| Portable IR (`0.28.0`) | `flick-ir/`, `flick-core/src/ir` | lowered module with explicit application stages, dictionaries, `Lift`, deduplicated `IrType` pool, ownership `memory` IR (`dup`, `drop`, `DropReuse`, `Reuse`), CBOR/JSON wire codecs and `flick_ir::validate` |
| Backend support & optimizer | `flick-backend-support/src/{consteval,opt,decision,layout,specialize,kernel}` | JS-exact constant folding; portable release passes (specialization, inlining, stream/list fusion, scalar replacement, closed-expression evaluation, lazy-cell rewrites O1–O4, workers, direct dictionary calls); pattern decision trees; `LayoutEngine` niche/field packing; `flick.kernel@0.1.0` primitive inventory (see [Release profile](../../reference/codegen/#release-profile)) |
| Perceus ownership lowering | `flick-core/src/opt/perceus` | backward liveness over lowered IR, layout-aware `dup`/`drop` insertion, frame-limited FBIP constructor reuse (`DropReuse`/`Reuse`/`ReuseRecord`) and inline `ValueRep` aggregate projections |
| Component host & backends | `flick-wasmtime-host/`, `flick-backend/`, `flick/src/{component.rs,backends/}`, `backends/{js,go}` | `flick:backend@0.1.0` Wasmtime host (`inputs.read`-only capability, two-run `generate` determinism gate, `[tools]` staging runner, `SIGINT` cancellation) and standalone WASM backends: `flick/js` (`runtime/` RT default, optional `packages/effect-ts/`), `flick/go` (`runtime-go/flickrt` with unboxed records/ADTs/options) and external `[build.backend]` components (see [Backends](../../reference/backends/)) |
| Virtual machine & REPL | `vm/flick-vm/`, `vm/c/`, `vm/wasm/`, `flick-core/src/repl`, `flick/src/{vm,repl}/` | `.fvm` (`FLKM`) self-framing images; the Engine, a register bytecode VM optionally running native code (default for `run`/`test --target vm`), and Reference, the reference-counted oracle and executable specification (default for `flick repl`), over shared `stdlib`; `CapabilitySet` + fuel/heap/time/stack caps; safe-point live hot swap with atomic two-version `Ref` migrations; `wasm32` `VmSession` |
| TypeScript & interfaces | `flick-core/src/codegen/ts`, `flick-core/src/iface.rs`, `flick-core/src/build` | versioned `.iface` JSON (`IFACE_VERSION = 35`) with module `template`s, data/dictionary ABI and transitive fingerprints (see [Interfaces](../../reference/iface/)); strict `.d.ts`, `--typescript` and `--promise-facade` without `any` |
| FFI & foreign inspection | `flick-ffi/`, `tools/dts-importer`, `backends/js/src/component/ffi.rs`, `backends/go/src/component/ffi/` | `js:ffi import` / `js:ffi check` over `.d.ts` via TypeScript and `go:ffi import` / `go:ffi check` via an embedded Go `go/types` inspector; backend-declared `foreign-adapters`, `value-abi` tables (`FLICK-F013`/`FLICK-F014`), `@native` overrides and `@ts` / `@go` attributes (see [FFI](../../reference/ffi/)) |
| Editor, LSP & playground | `flick-core/src/{ide,projection.rs}`, `flick/src/lsp`, `backends/js/src/component/mapper.rs`, `flick-wasm/` | incremental `flick lsp --stdio` with background analysis worker; `.d.fl.ts` TypeScript span projections via `js:content-mapper`; `flick-wasm` + `backend.worker.ts` running the compiler and official `flick/js` component in the browser (see [Editors](../../reference/editor/)) |

### Crate graph and internal layering

Leaf subsystems that do not depend on type checking live in standalone crates
(`flick-diagnostics`, `flick-syntax`, `flick-pretty`, `flick-ffi`, `flick-ir`,
`flick-plugin`, `flick-wasmtime-host`), keeping rebuilds narrow and letting emitters compile without
linking the frontend. Inside `flick-core`, `src/layer_tests.rs` statically
parses every non-test `crate::` import on each test run and enforces a strict
seven-layer directed acyclic graph (`L0` through `L6`), alongside import fences
that prevent non-TypeScript `codegen` adapters from touching `types`, `iface`,
`opt`, `project`, `build`, `syntax` or `std::fs`.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 820 444" role="img" aria-label="Workspace crate split, flick-core L0 to L6 layer hierarchy, standalone backend crates, virtual machine crates and extracted leaf crates">
  <path class="arch-rail-thin arch-violet" d="M 96 62 L 96 78 M 270 62 L 270 78 M 435 62 L 435 78 M 272 354 L 272 374 M 676 132 L 676 146 M 676 354 L 676 374"/>
  <rect class="arch-box" x="14" y="16" width="164" height="46"/>
  <rect class="arch-bar-violet" x="14" y="16" width="4" height="46"/>
  <text class="arch-mono" x="26" y="36">flick</text>
  <text class="arch-sub" x="26" y="53">CLI, LSP, Wasmtime</text>
  <rect class="arch-box" x="188" y="16" width="164" height="46"/>
  <rect class="arch-bar-amber" x="188" y="16" width="4" height="46"/>
  <text class="arch-mono" x="200" y="36">flick-wasm</text>
  <text class="arch-sub" x="200" y="53">embedded-std, ide</text>
  <rect class="arch-box" x="362" y="16" width="168" height="46"/>
  <rect class="arch-bar-cobalt" x="362" y="16" width="4" height="46"/>
  <text class="arch-mono" x="374" y="36">flick-model</text>
  <text class="arch-sub" x="374" y="53">Core &amp; RT oracle</text>
  <rect class="arch-box-hub" x="14" y="78" width="516" height="276"/>
  <text class="arch-title" x="28" y="98">flick-core · Enforced 7-Layer DAG (src/layer_tests.rs)</text>
  <rect class="arch-box-panel" x="28" y="108" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="108" width="34" height="30"/>
  <text class="arch-badge" x="37" y="127">L6</text>
  <text class="arch-mono" x="72" y="127">ide</text>
  <text class="arch-sub" x="112" y="127">hover, completions, rename, code actions, highlights</text>
  <rect class="arch-box-panel" x="28" y="142" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="142" width="34" height="30"/>
  <text class="arch-badge" x="37" y="161">L5</text>
  <text class="arch-mono" x="72" y="161">build · projection · repl</text>
  <text class="arch-sub" x="258" y="161">artifacts, TS spans, REPL</text>
  <rect class="arch-box-panel" x="28" y="176" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="176" width="34" height="30"/>
  <text class="arch-badge" x="37" y="195">L4</text>
  <text class="arch-mono" x="72" y="195">project</text>
  <text class="arch-sub" x="136" y="195">load DAG, ModuleStore, workspaces, flick.lock</text>
  <rect class="arch-box-panel" x="28" y="210" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="210" width="34" height="30"/>
  <text class="arch-badge" x="37" y="229">L3</text>
  <text class="arch-mono" x="72" y="229">ir · opt · codegen · effects</text>
  <text class="arch-sub" x="272" y="229">lowering, perceus, ts</text>
  <rect class="arch-box-panel" x="28" y="244" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="244" width="34" height="30"/>
  <text class="arch-badge" x="37" y="263">L2</text>
  <text class="arch-layer-mods" x="72" y="263">types, resolve, fmt, iface, plugin, doc, numeric, api_diff, logic</text>
  <rect class="arch-box-panel" x="28" y="278" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="278" width="34" height="30"/>
  <text class="arch-badge" x="37" y="297">L1</text>
  <text class="arch-mono" x="72" y="297">syntax · consteval · ffi · builtin_source</text>
  <rect class="arch-box-panel" x="28" y="312" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="312" width="34" height="30"/>
  <text class="arch-badge" x="37" y="331">L0</text>
  <text class="arch-layer-mods" x="72" y="331">source, diagnostics, clock, implicit_packages, manifest, markdown</text>
  <rect class="arch-box" x="546" y="16" width="260" height="116"/>
  <rect class="arch-bar-green" x="546" y="16" width="4" height="116"/>
  <text class="arch-title" x="558" y="36">Standalone Emitters</text>
  <text class="arch-mono" x="558" y="56">backends/{js, go}</text>
  <text class="arch-sub" x="558" y="75">WASM guests without flick-core</text>
  <text class="arch-sub" x="558" y="93">Link flick-backend (0.1.0),</text>
  <text class="arch-sub" x="558" y="111">backend-support &amp; flick-ir</text>
  <rect class="arch-box" x="546" y="146" width="260" height="112"/>
  <rect class="arch-bar-cobalt" x="546" y="146" width="4" height="112"/>
  <text class="arch-title" x="558" y="166">Virtual Machine Crates</text>
  <text class="arch-mono" x="558" y="186">flick-vm · flick-vm-wasm</text>
  <text class="arch-sub" x="558" y="205">Engine &amp; Reference oracle</text>
  <text class="arch-sub" x="558" y="222">Shared stdlib &amp; CapabilitySet</text>
  <text class="arch-sub" x="558" y="239">wasm32 fuel-sliced step()</text>
  <rect class="arch-box-sandbox" x="546" y="272" width="260" height="82"/>
  <text class="arch-title" x="558" y="292">Cargo Feature Slices</text>
  <text class="arch-sub" x="558" y="311">ide · native-project · native-js</text>
  <text class="arch-sub" x="558" y="328">contracts · embedded-std · commands</text>
  <text class="arch-muted" x="558" y="344">Checked via just feature-check</text>
  <rect class="arch-box" x="14" y="374" width="126" height="54"/>
  <text class="arch-mono" x="24" y="395">diagnostics</text>
  <text class="arch-muted" x="24" y="413">spans, codes!</text>
  <rect class="arch-box" x="150" y="374" width="124" height="54"/>
  <text class="arch-mono" x="160" y="395">flick-syntax</text>
  <text class="arch-muted" x="160" y="413">CST &amp; AST</text>
  <rect class="arch-box" x="284" y="374" width="124" height="54"/>
  <text class="arch-mono" x="294" y="395">flick-pretty</text>
  <text class="arch-muted" x="294" y="413">Wadler layout</text>
  <rect class="arch-box" x="418" y="374" width="120" height="54"/>
  <text class="arch-mono" x="428" y="395">flick-ffi</text>
  <text class="arch-muted" x="428" y="413">.d.ts &amp; review</text>
  <rect class="arch-box" x="548" y="374" width="122" height="54"/>
  <text class="arch-mono" x="558" y="395">flick-ir</text>
  <text class="arch-muted" x="558" y="413">IR 0.20 + mem</text>
  <rect class="arch-box" x="680" y="374" width="126" height="54"/>
  <text class="arch-mono" x="690" y="395">flick-plugin</text>
  <text class="arch-muted" x="690" y="413">SDK + WIT 0.6</text>
</svg>
</div>
<figcaption><b>Workspace boundaries.</b> Modules inside <code>flick-core</code> may import only from their own layer or lower layers (<code>L6 -&gt; L0</code>). Emitters under <code>backends/*</code> compile to WebAssembly components against <code>flick-ir</code> and <code>flick-backend-support</code> without depending on <code>flick-core</code>.</figcaption>
</figure>

Cargo feature flags slice `flick-core` to fit each host (`ide`,
`native-project`, `native-js`, `contracts`, `embedded-std`, `commands`): for
example, `flick-wasm` compiles `--no-default-features --features embedded-std,ide`,
keeping the playground compiler under its raw-byte budget while omitting
filesystem I/O, Go/Node runners, contributed CLI commands and the `flick prove`
contract engine. `flick-core/build.rs` watches the implicit standard-library
sources only when `embedded-std` is active, so editing `packages/std` does not
recompile native `flick-core` during ordinary CLI work.

Tooling versions follow ownership boundaries rather than a central table.
`flick/src/toolchain.rs` retains only the compiler version, the runtime ABI
(`"0.2.0"`) and the compiler binary fingerprint. Host toolchain pins live inside
the backends that use them: `backends/js` owns the minimum Node.js (`24.18.0`)
and pinned `pnpm` (`12.16.1`) versions checked by `flick js:doctor`, while
`packages/effect-ts/package.json` owns the exact Effect pin (`FLICK-P015`,
skipped entirely on `rt`-only builds).

### Higher-order modules, primitive kernel and target representations

Flick compiles rich module-level abstraction and standard-library data structures
once in the frontend rather than re-implementing them inside every backend.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 820 356" role="img" aria-label="Static higher-order modules, the 70-primitive flick.kernel@0.1.0 boundary and target value representations across flick/js, flick/go and flick/vm">
  <path class="arch-rail arch-violet" d="M 264 68 L 284 68 M 536 68 L 556 68"/>
  <path class="arch-rail-thin arch-violet" d="M 277 63 L 283 68 L 277 73 M 549 63 L 555 68 L 549 73"/>
  <path class="arch-rail arch-cobalt" d="M 410 120 L 410 138 M 139 138 L 681 138 M 139 138 L 139 156 M 410 138 L 410 156 M 681 138 L 681 156"/>
  <path class="arch-rail-thin arch-cobalt" d="M 134 149 L 139 155 L 144 149 M 405 149 L 410 155 L 415 149 M 676 149 L 681 155 L 686 149"/>
  <rect class="arch-box" x="14" y="18" width="250" height="102"/>
  <rect class="arch-bar-violet" x="14" y="18" width="4" height="102"/>
  <text class="arch-title" x="26" y="38">Static Modules &amp; .iface v35</text>
  <text class="arch-sub" x="26" y="57">type module contracts &amp; functors</text>
  <text class="arch-sub" x="26" y="74">Generative &amp; packed result types</text>
  <text class="arch-mono" x="26" y="92">Offline ModuleTemplate in .iface</text>
  <text class="arch-muted" x="26" y="109">Formal/HigherModules.lean</text>
  <rect class="arch-box-hub" x="284" y="18" width="252" height="102"/>
  <rect class="arch-bar-cobalt" x="284" y="18" width="5" height="102"/>
  <text class="arch-title" x="297" y="38">Primitive Kernel (0.1.0)</text>
  <text class="arch-mono" x="297" y="57">70 kernel primitives (required)</text>
  <text class="arch-sub" x="297" y="74">2,428 flick pure-stdlib bindings</text>
  <text class="arch-sub" x="297" y="92">366 host · 135 adapter bindings</text>
  <text class="arch-muted" x="297" y="109">Handshake gate: FLICK-P013</text>
  <rect class="arch-box" x="556" y="18" width="250" height="102"/>
  <rect class="arch-bar-amber" x="556" y="18" width="4" height="102"/>
  <text class="arch-title" x="568" y="38">Foreign ABI &amp; LayoutEngine</text>
  <text class="arch-sub" x="568" y="57">@native &amp; @native when … types</text>
  <text class="arch-sub" x="568" y="74">@ts / @go &amp; value-abi tables</text>
  <text class="arch-mono" x="568" y="92">Niches, field pack &amp; SCC cuts</text>
  <text class="arch-muted" x="568" y="109">FLICK-F013 / FLICK-F014</text>
  <rect class="arch-box" x="14" y="156" width="250" height="122"/>
  <rect class="arch-bar-violet" x="14" y="156" width="4" height="122"/>
  <text class="arch-title" x="26" y="176">flick/js Target</text>
  <text class="arch-sub" x="26" y="195">Multi-stage ESM/CJS functions</text>
  <text class="arch-sub" x="26" y="212">rt (default): fibers, owners, atoms</text>
  <text class="arch-sub" x="26" y="229">effect opt-in: Effect 4.1.2 adapter</text>
  <text class="arch-mono" x="26" y="248">6 KB pure-rt · 80 KB counter-rt</text>
  <text class="arch-muted" x="26" y="266">Zero Effect imports in rt mode</text>
  <rect class="arch-box" x="284" y="156" width="252" height="122"/>
  <rect class="arch-bar-green" x="284" y="156" width="4" height="122"/>
  <text class="arch-title" x="296" y="176">flick/go Target</text>
  <text class="arch-sub" x="296" y="195">Closed records -&gt; R_… structs</text>
  <text class="arch-sub" x="296" y="212">&lt;=64 B ADTs -&gt; A_… · 0 B struct{}</text>
  <text class="arch-sub" x="296" y="229">Niche OptBool, OptRef, Opt[T]</text>
  <text class="arch-mono" x="296" y="248">Monomorphized + boxed fallback</text>
  <text class="arch-muted" x="296" y="266">Direct go:ffi over flickrt</text>
  <rect class="arch-box" x="556" y="156" width="250" height="122"/>
  <rect class="arch-bar-coral" x="556" y="156" width="4" height="122"/>
  <text class="arch-title" x="568" y="176">flick/vm Target</text>
  <text class="arch-sub" x="568" y="195">Perceus dup/drop (no tracing GC)</text>
  <text class="arch-sub" x="568" y="212">Inline ValueRep scalars &amp; tuples</text>
  <text class="arch-sub" x="568" y="229">In-place DropReuse / Reuse cells</text>
  <text class="arch-mono" x="568" y="248">Engine &amp; Reference oracle</text>
  <text class="arch-muted" x="568" y="266">LIFO C0-C6 scopes &amp; Arena</text>
  <rect class="arch-box" x="14" y="292" width="792" height="50"/>
  <rect class="arch-bar-cobalt" x="14" y="292" width="4" height="50"/>
  <text class="arch-title" x="28" y="312">Shared Pure-Flick Standard Library</text>
  <text class="arch-sub" x="28" y="331">HAMT HashMap/HashSet, EqHash, Unicode String.CaseData, numeric codecs and Fln parser compile once across JS, Go and VM</text>
  <circle class="arch-station" cx="410" cy="120" r="4.5"/>
</svg>
</div>
<figcaption><b>One standard library, specialized target layouts.</b> Parameterized modules instantiate statically, and 81% of <code>foreign</code> pairs in <code>packages/*/src</code> are classified as pure Flick over the 70-primitive <code>flick.kernel@0.1.0</code> contract before each target lowers values to its native representation.</figcaption>
</figure>

- **Parameterized and higher-order modules:** Module contracts (`type module`),
  parameterized modules, generative result types and packed existential modules
  elaborate statically before code generation (see [Module contracts and parameterized modules](../../reference/modules/#module-contracts-and-parameterized-modules)).
  `.iface` schema `34` records `ModuleTemplate` definitions and lexical
  `capture.scopes`, letting downstream packages instantiate parameterized modules
  offline from `.iface` metadata without re-parsing upstream `.fl` sources.
- **Primitive kernel (`flick.kernel@0.1.0`):** Every `(specifier, export)` pair
  referenced by `foreign` declarations across `packages/*/src` is classified in
  `flick-backend-support/src/kernel/manifest.txt` and guarded by a `cargo test`
  gate (see [Primitive kernel](../../reference/kernel/)). Of the 2,999 pairs,
  only **70** are `kernel` primitives that every backend implements (`366` are
  `host` capabilities and `135` are library-specific `adapter` bindings), while
  **2,428** are `flick` bindings implemented or expressible directly in Flick —
  including persistent HAMT `HashMap`/`HashSet`, `EqHash`, Unicode
  `String.CaseData` tables and the `Fln` lexer/parser.
- **Backend-declared foreign metadata and unboxed Go layouts:** Target
  descriptors advertise `foreign-adapters`, `type-form-attributes` (`@ts`, `@go`)
  and `value-abi` tables (`FLICK-F013`, `FLICK-F014`). Types carrying `@native`
  or `@native when …` lower to native host representations on matching targets
  and ordinary Flick constructors elsewhere. On `flick/go`, `LayoutEngine` and
  monomorphization emit closed records as typed `R_…` value structs, closed ADTs
  up to 64 bytes as value `A_…` structs, payload-free constructors as zero-size
  `struct{}` values and options as `OptBool`, `OptRef[T]` or `Opt[T]` without
  heap allocation, falling back to boxed representations only across dynamic or
  existential boundaries (see [Go target](../../reference/codegen/#go-target)).

### Sandboxed component boundaries and caching

Both compiler extensions (`flick:plugin@0.7.0`) and target code generators
(`flick:backend@0.1.0`) cross narrow WebAssembly Component Model worlds hosted
by Wasmtime (`flick/src/component.rs`). Neither guest receives ambient WASI
filesystem, network, clock, randomness or process authority, and CLI `SIGINT` /
`SIGTERM` signals cooperatively cancel in-flight component calls and external
tools before anything is published.

An imported function's error row can change while its lowered instructions
and calling convention stay identical. The module cache then rechecks the
caller against the new interface. The fields that govern reuse and an executable
example are in the [checker dependency map](https://github.com/bondiano/flick-lang/blob/main/docs/architecture/checker-dependencies.md).

The native compiler gives local bodies, closed code groups and backend actions distinct Rust types. The wire address records the algorithm, domain and schema version. [Identity domains and golden vectors](https://github.com/bondiano/flick-lang/blob/main/docs/architecture/semantic-code-identities.md)

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 820 342" role="img" aria-label="User-level and project-level caches feeding the validated BuildRequest, Wasmtime sandboxed backend guest with two-run determinism check, granted host tools and browser worker parity">
  <path class="arch-rail arch-amber" d="M 200 110 L 218 110"/>
  <path class="arch-rail arch-violet" d="M 400 110 L 418 110"/>
  <path class="arch-rail arch-coral" d="M 614 110 L 632 110"/>
  <path class="arch-rail-thin arch-amber" d="M 211 105 L 217 110 L 211 115"/>
  <path class="arch-rail-thin arch-violet" d="M 411 105 L 417 110 L 411 115"/>
  <path class="arch-rail-thin arch-coral" d="M 625 105 L 631 110 L 625 115"/>
  <path class="arch-rail-dash arch-amber" d="M 107 202 L 107 234 L 719 234 L 719 202"/>
  <path class="arch-rail-thin arch-amber" d="M 714 210 L 719 203 L 724 210"/>
  <rect class="arch-box" x="14" y="20" width="186" height="182"/>
  <rect class="arch-bar-amber" x="14" y="20" width="4" height="182"/>
  <text class="arch-title" x="26" y="40">1. Multi-Level Cache</text>
  <text class="arch-mono" x="26" y="61">~/.cache/flick/ (user)</text>
  <text class="arch-sub" x="26" y="78">packages/ &amp; modules/ (1024)</text>
  <text class="arch-sub" x="26" y="95">wasmtime/ &amp; descriptors/</text>
  <text class="arch-mono" x="26" y="121">.flick/cache/ (project)</text>
  <text class="arch-sub" x="26" y="138">128-bit labeled FNV key</text>
  <text class="arch-sub" x="26" y="155">Whole-build short-circuit</text>
  <text class="arch-muted" x="26" y="182">--timings miss reasons</text>
  <rect class="arch-box" x="218" y="20" width="182" height="182"/>
  <rect class="arch-bar-violet" x="218" y="20" width="4" height="182"/>
  <text class="arch-title" x="230" y="40">2. BuildRequest</text>
  <text class="arch-mono" x="230" y="61">CBOR Program 0.28.0</text>
  <text class="arch-sub" x="230" y="78">Pooled IrType &amp; lang roles</text>
  <text class="arch-sub" x="230" y="95">flick.kernel 0.1.0 ABI</text>
  <text class="arch-mono" x="230" y="121">Input Manifest</text>
  <text class="arch-sub" x="230" y="138">Content-addressed blobs</text>
  <text class="arch-sub" x="230" y="155">Host runs</text>
  <text class="arch-muted" x="230" y="182">flick_ir::validate</text>
  <rect class="arch-box-sandbox" x="418" y="20" width="196" height="182"/>
  <text class="arch-title" x="430" y="40">3. WASM Guest</text>
  <text class="arch-mono" x="430" y="61">flick:backend@0.1.0</text>
  <text class="arch-sub" x="430" y="78">SHA-256 vs flick.lock</text>
  <text class="arch-sub" x="430" y="95">Sole import: inputs.read</text>
  <text class="arch-sub" x="430" y="112">No fs, clock, net, proc</text>
  <text class="arch-mono" x="430" y="138">Determinism Gate</text>
  <text class="arch-sub" x="430" y="155">describe -&gt; check-target</text>
  <text class="arch-muted" x="430" y="182">2x generate (FLICK-P013)</text>
  <rect class="arch-box" x="632" y="20" width="174" height="182"/>
  <rect class="arch-bar-green" x="632" y="20" width="4" height="182"/>
  <text class="arch-title" x="644" y="40">4. Tools &amp; Commit</text>
  <text class="arch-mono" x="644" y="61">Granted [tools] DAG</text>
  <text class="arch-sub" x="644" y="78">Cleared env &amp; hash check</text>
  <text class="arch-sub" x="644" y="95">Isolated staging dir</text>
  <text class="arch-mono" x="644" y="121">Atomic Publish</text>
  <text class="arch-sub" x="644" y="138">Staging -&gt; out-dir</text>
  <text class="arch-sub" x="644" y="155">.flick/artifacts.json</text>
  <text class="arch-muted" x="644" y="182">.flick/run/&lt;pid&gt;-&lt;n&gt;/</text>
  <circle class="arch-station" cx="107" cy="202" r="4"/>
  <circle class="arch-station" cx="719" cy="202" r="4"/>
  <text class="arch-sub" x="128" y="252">Project .flick/cache/ hit: skips IR wire packing, Wasmtime guest and external tools</text>
  <rect class="arch-box" x="14" y="268" width="792" height="58"/>
  <rect class="arch-bar-cobalt" x="14" y="268" width="4" height="58"/>
  <text class="arch-title" x="28" y="289">Browser &amp; Host Parity (/play/)</text>
  <text class="arch-sub" x="28" y="309">flick-wasm prepare_emit -&gt; backend.worker.ts executes the same backends/js component.wasm -&gt; finish_emit</text>
</svg>
</div>
<figcaption><b>Pure component emission and persistent caches.</b> User-level caches store checked dependency packages (<code>PackageCache</code>), up to 1,024 recent project modules (<code>ModuleStore</code>) and compiled Wasmtime components, while <code>.flick/cache/</code> short-circuits whole builds. On a miss, the backend guest runs twice in fresh instances to prove exact byte determinism before caching.</figcaption>
</figure>

- **Plugin sandbox (`flick:plugin@0.7.0`):** External WASM plugins
  (`flick/src/plugins/wasm.rs`) execute with a 64 MiB memory cap and deterministic
  fuel budget unless `[plugins.<name>]` in `flick.toml` widens their grants
  (`read`, `env`, `fuel`, `memory`). In `metadata`, a plugin declares block
  `heads`, `derives`, watched module values/services/tags (`watch`), scoped
  `@attributes` (`@myplugin:attr`, `@derive:field`), `projections` schemas and
  diagnostic `own_codes`.
  Depending on its manifest hooks, a plugin can translate foreign files in `load`
  (`load = ["ext"]`), exchange ordered cross-module summaries in
  `collect`/`publish` (across up to eight nested expansion rounds, `FLICK-P036`),
  emit verified core-syntax arenas in `expand` and `derive`, report post-typing
  diagnostics in `check`, `check-calls` and `check-structure`, emit
  content-addressed `TargetFacts` projections in `project-facts`, rewrite CBOR IR
  before optimization in `transform` (`hooks = ["ir"]`), post-process build files
  in `emit` (`hooks = ["emit"]`), serve editor `complete`/`hover`/`highlight`/`format`
  requests and contribute `flick:command@0.1.0` subcommands.
- **Backend sandbox (`flick:backend@0.1.0`):** Official targets (`flick/js`,
  `flick/go`) and external third-party targets (`[build.backend]`, custom registries)
  ship as pinned `component.wasm` packages verified by SHA-256 against
  `flick.lock`. A backend guest imports only `inputs.read` over content-addressed
  build blobs. During emission (`flick-backend/src/driver.rs`), the host checks
  `describe` and `check-target`, then executes `generate` twice in independent
  Wasmtime instances; any byte discrepancy between the first run and the replay
  fails as `Failure::Unstable` (`FLICK-P013`) and disables caching. Native
  toolchain steps (`go build`, bundlers) are declared as a bounded `[tools]` DAG
  and run by the host inside an isolated staging directory with a cleared
  environment only when granted in `flick.toml`.

### Ownership IR, virtual machine and verification

While `flick/js` and `flick/go` emit garbage-collected target code over
`@flick-lang/runtime` and `flickrt`, Flick also lowers its typed IR into an
explicit ownership and memory IR (`flick-ir/src/memory/`) executed directly by
`flick-vm` and `flick-vm-wasm` without a tracing garbage collector.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 820 376" role="img" aria-label="Layout engine and Perceus lowering into ownership IR and .fvm images, executed by the flick-vm Engine and Reference over shared stdlib, alongside Lean 4 mechanization and differential test gates">
  <path class="arch-rail arch-violet" d="M 266 67 L 284 67"/>
  <path class="arch-rail arch-coral" d="M 536 67 L 554 67"/>
  <path class="arch-rail-thin arch-violet" d="M 277 62 L 283 67 L 277 72"/>
  <path class="arch-rail-thin arch-coral" d="M 547 62 L 553 67 L 547 72"/>
  <path class="arch-rail-thin arch-green" d="M 680 116 L 680 136"/>
  <rect class="arch-box" x="14" y="18" width="252" height="98"/>
  <rect class="arch-bar-violet" x="14" y="18" width="4" height="98"/>
  <text class="arch-title" x="26" y="38">Layout &amp; Specialization</text>
  <text class="arch-sub" x="26" y="57">LayoutEngine: niches &amp; packing</text>
  <text class="arch-sub" x="26" y="74">Two-phase SCC recursion cut</text>
  <text class="arch-mono" x="26" y="94">specialize + boxed fallback</text>
  <rect class="arch-box" x="284" y="18" width="252" height="98"/>
  <rect class="arch-bar-coral" x="284" y="18" width="4" height="98"/>
  <text class="arch-title" x="296" y="38">opt/perceus Lowering</text>
  <text class="arch-sub" x="296" y="57">Backward liveness -&gt; dup / drop</text>
  <text class="arch-sub" x="296" y="74">Frame FBIP: DropReuse / Reuse</text>
  <text class="arch-mono" x="296" y="94">Inline ValueRep &amp; CellLayout</text>
  <rect class="arch-box" x="554" y="18" width="252" height="98"/>
  <rect class="arch-bar-green" x="554" y="18" width="4" height="98"/>
  <text class="arch-title" x="566" y="38">memory IR &amp; .fvm (FLKM)</text>
  <text class="arch-sub" x="566" y="57">Arenas &amp; C0-C6 LIFO owners</text>
  <text class="arch-sub" x="566" y="74">Closed .iface + rev digests</text>
  <text class="arch-mono" x="566" y="94">verify_image &amp; verify_bytecode</text>
  <rect class="arch-box" x="14" y="136" width="252" height="116"/>
  <rect class="arch-bar-green" x="14" y="136" width="4" height="116"/>
  <text class="arch-title" x="26" y="156">Engine Register VM (Default)</text>
  <text class="arch-sub" x="26" y="175">Intra-block fusion &amp; tail reuse</text>
  <text class="arch-sub" x="26" y="192">Effects, fibers, layers, Cli</text>
  <text class="arch-sub" x="26" y="209">Unsupported op -&gt; FLICK-P012</text>
  <text class="arch-muted" x="26" y="232">Zero silent fallback to Reference</text>
  <rect class="arch-box" x="284" y="136" width="252" height="116"/>
  <rect class="arch-bar-cobalt" x="284" y="136" width="4" height="116"/>
  <text class="arch-title" x="296" y="156">Shared stdlib &amp; Sandbox</text>
  <text class="arch-mono" x="296" y="175">flick.kernel@0.1.0 + Host.*</text>
  <text class="arch-sub" x="296" y="192">CapabilitySet (fs, net, ffi, …)</text>
  <text class="arch-sub" x="296" y="209">Fuel, heap, wall-time &amp; stack</text>
  <text class="arch-muted" x="296" y="232">flick-vm-wasm step() slices</text>
  <rect class="arch-box" x="554" y="136" width="252" height="116"/>
  <rect class="arch-bar-violet" x="554" y="136" width="4" height="116"/>
  <text class="arch-title" x="566" y="156">Reference Oracle &amp; Hot Swap</text>
  <text class="arch-sub" x="566" y="175">Reference: counted heap &amp; repl</text>
  <text class="arch-sub" x="566" y="192">Asserts 0 leaked slots/handles</text>
  <text class="arch-sub" x="566" y="209">Scheme subsumption check</text>
  <text class="arch-muted" x="566" y="232">Atomic 2-version Ref migration</text>
  <rect class="arch-box" x="14" y="270" width="386" height="90"/>
  <rect class="arch-bar-cobalt" x="14" y="270" width="4" height="90"/>
  <text class="arch-title" x="26" y="290">Lean 4 Mechanization (formal/, zero sorry)</text>
  <text class="arch-sub" x="26" y="309">Certifies abstract calculi: λFlick types, regions &amp; modules,</text>
  <text class="arch-sub" x="26" y="326">λRT scopes/fibers/lazy, HotSwap, MemorySoundness</text>
  <text class="arch-muted" x="26" y="346">just lean · lake build --wfail</text>
  <rect class="arch-box" x="418" y="270" width="388" height="90"/>
  <rect class="arch-bar-green" x="418" y="270" width="4" height="90"/>
  <text class="arch-title" x="430" y="290">Executable Conformance &amp; Fuzzing</text>
  <text class="arch-sub" x="430" y="309">Tests Rust/JS/Go code: just model, just kernel,</text>
  <text class="arch-sub" x="430" y="326">just language (JS = Go = VM), parser &amp; verifier fuzzers</text>
  <text class="arch-muted" x="430" y="346">1M-input nightly mutation fuzzing of bytecode &amp; images</text>
</svg>
</div>
<figcaption><b>Deterministic ownership execution and verification boundary.</b> Lean 4 mechanizes the abstract calculi (typing, regions, higher-order modules, runtime scopes, hot-swap preservation and M1–M4 Perceus/FBIP soundness), while differential suites and mutation fuzzers test the production Rust compiler, JS/Go runtimes and VM tiers directly.</figcaption>
</figure>

- **Perceus, FBIP reuse and unboxed layouts:** `LayoutEngine` computes canonical
  field packing, option/result niche representations and recursive SCC pointer
  cuts once for both backends and the VM. `flick-core/src/opt/perceus` inserts
  exact reference-count `dup`/`drop` operations, pairs dying unique heap cells
  with same-`CellLayout` allocations (`DropReuse` / `Reuse` / `ReuseRecord` /
  `Update`) and projects scalar or small-aggregate `ValueRep` values inline
  without boxing.
- **Tiers, structural verification and live hot swap:** `flick-vm` packages closed
  module `.iface`s, memory IR and optional prepared metadata into self-framing
  `FLKM` (`.fvm`) images. Header `compiler_hash` and `memory_ir_hash` digests
  guard version compatibility, while `verify_image` and `verify_bytecode` form
  the actual security boundary for untrusted images. The Engine is the default
  register bytecode VM for `flick run` and `flick test --target vm`, optionally
  compiling hot loops and pure regions to native code (reporting `FLICK-P012` on
  any unsupported operation rather than silently falling back to Reference),
  while Reference, the executable specification whose rules match Lean one to
  one, serves as the reference-counted heap oracle (and default `flick repl`
  tier), asserting zero leaked heap slots and zero leaked
  host handles after every suite. Both tiers share `stdlib`, gated by
  `CapabilitySet` (`fs`, `net`, `process`, `env`, `clock`, `random`, `ffi`,
  `plugins`) and deterministic resource budgets (`fuel`, `heap_bytes`,
  `wall_time_ms`, `max_stack_depth`) that unwind with LIFO scope finalizers.
  Live `VmSession` hot swaps (`swap_definitions`, `swap_with_migration`) verify
  polymorphic scheme subsumption (`check_scheme_subsumes`) and execute typed
  `Old -> New` `Ref` migrations atomically, rolling back every cell on failure or
  fuel exhaustion. See [VM execution tiers](../../handbook/vm-tiers/) for the
  full tier pipeline, Lean-vs-differential map, performance charts, and runtime
  comparisons.
- **Explicit proof boundary:** Lean 4 (`formal/`, built with `lake build --wfail`
  and zero `sorry` axioms) mechanizes the core type, refinement, region and
  higher-order module calculi
  ([`docs/formal/core.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/core.md)),
  dictionary elaboration, $\lambda_{\text{RT}}$ concurrency and lazy-cell
  rewrites `O1`–`O4`
  ([`docs/formal/runtime.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/runtime.md)),
  safe-point hot swap (`Formal/HotSwap.lean`), VM tier translation and session
  guarantees
  ([`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md))
  and M1–M4 ownership, unboxed
  aggregate reuse and LIFO region-arena soundness
  ([`docs/formal/memory.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/memory.md)).
  Lean certifies the mathematical models, not the Rust/JS/Go source code; the
  implementations are held to those models by `flick-model`, three-way kernel
  vectors (`just kernel`), cross-target conformance (`just language`) and
  bytecode/parser fuzzers.

## Decisions the specification leaves to the implementation

| Question | Decision |
| - | - |
| Parser | Hand-written recursive descent with Pratt parsing for operators in `flick-syntax/src/syntax/`; a lossless CST (trivia kept) for `fmt` and the LSP, paired with `fln`/`fln-literals` (`flick/src/fln_files.rs`) and pure-Flick `std` `Fln` modules for `.fln` files |
| Incrementality & caching | Persistent multi-level caches instead of a heavyweight query framework: user-level caches under `$XDG_CACHE_HOME/flick` (`~/.cache/flick` or `%LOCALAPPDATA%\flick`) keep the checked built-in modules (`builtins-*`, which a release also brings in `seed/builtins/`), checked dependency packages (`packages/`), up to 1,024 recent project modules (`modules/` + `module-inputs/` via `ModuleStore`, with `--timings` miss reasons), compiled Wasmtime components (`wasmtime/`) and fetched packages (`pkg/`), while project-local `.flick/cache/` caches complete target builds by a 128-bit labeled FNV key over all inputs (see [Outputs and the cache](../../reference/cli/#outputs-and-the-cache) and [Timings](../../reference/cli/#timings)). Native builds check independent DAG levels in parallel; `flick lsp` uses incremental document sync and a debounced background worker |
| Spans | UTF-8 byte ranges throughout compiler tables and JSON diagnostics (see [Streams and exit codes](../../reference/cli/#streams-and-exit-codes)); the LSP and browser playground translate them to UTF-16 code units |
| Snapshot & differential tests | `insta` snapshots for diagnostics, IR and generated code, paired with differential execution across JS (`rt` and `effect`), Go (`flickrt`), `flick-vm` (the Engine and Reference) and `flick-model` (see [Testing](../testing/)) |
| Node host | Node.js `24.18.0` is the minimum supported version for the JS target, owned by `backends/js` and checked by `flick js:doctor` |
| Browser host | `@flick-lang/runtime`, `@flick-lang/effect-ts`, `flick-wasm` (`4,963,000` B raw WASM cap after `wasm-opt -Oz`) and `flick-vm-wasm` (`2,000,000` B gzipped WASM cap) load without Node.js. Node-specific operations load built-ins lazily when called and report an explicit Node-only error in browsers |
| pnpm | Pinned in JS project templates via `packageManager` (`pnpm@12.16.1`) inside `backends/js` and checked by `flick js:doctor`. Dependency commands disable Corepack auto-bootstrapping and manager-field rewrites before invoking pnpm so a refused `--frozen-lockfile` install never dirties `package.json` or `pnpm-lock.yaml` |
| Effect | Pinned to exact release `4.1.2`, commit `506eef143bcc1750ce58920aac1e45da7265d103`, owned by `packages/effect-ts/package.json` (see [A complex Cause](../../spec/05-errors-and-concurrency/#a-complex-cause-what-the-error-row-promises), [Compiler architecture](#compiler-architecture) and [Effect release](../../reference/runtime/#effect-release)) |
| Effect API coverage | Every export of `effect`, `effect/cli`, `effect/http` and `effect/http-api` is classified in `flick-effect-surface`; a `cargo test` coverage linter fails on any unclassified, stale or signature-changed export (see [Effect coverage](../../reference/runtime/#effect-coverage)) |
| Backends & targets | Flick's execution rules are the contract. `flick/js` defaults to Flick's own `rt` runtime (`[target.js] runtime = "effect"` or `--runtime effect` selects the Effect adapter); `flick/go` targets `runtime-go/flickrt` with unboxed closed-record structs, value ADTs and niche options (`OptBool`, `OptRef`, `Opt[T]`); external targets plug in via `[build.backend]`; `flick/vm` (`--target vm`) compiles `.fvm` images for `flick-vm` without external toolchains (see [Backends](../../reference/backends/) and [Portable IR](../../reference/codegen/#portable-ir)) |
| Fixed-width & arbitrary numbers | Portable IR preserves exact literal values (`Int`, `Float`, `BigInt` and fixed-width `Int8`…`Int64`, `UInt8`…`UInt64`, `Float32`) and dispatches arithmetic/conversions through the shared `flick.kernel@0.1.0` specification across JS, Go and VM (see [Primitive kernel](../../reference/kernel/)) |
| Effect Node platform | Server HTTP and `Terminal`/`FileSystem`/`Path` on the Effect runtime come from `@effect/platform-node`, pinned to `4.1.2` alongside Effect in `@flick-lang/effect-ts`; the default `rt`, Go and VM targets implement their own native host services |
| PostgreSQL driver | `pg` (`node-postgres`) on JS (optional peer of `@flick-lang/effect-ts`, bound in `Database.pg`) and native `database/sql` + PostgreSQL wire support on Go, sharing the same checked `sql { … }` queries |
| React | React 19 and `react-dom/client` are optional peers of `@flick-lang/runtime` and `@flick-lang/effect-ts`: shared VDOM nodes, forms, router and DOM bridge live in `@flick-lang/runtime`, while the Effect adapter adds its own fiber mounting policy |
| UI state | Flick's default runtime uses its own reactive atom registry in `runtime/src/rt/atoms/`; the Effect adapter uses `effect/reactivity` in `packages/effect-ts/src/atoms.ts`. Each mounted root or SSR request owns an isolated registry so hydration and concurrent requests never share state (see [User interfaces](../../reference/ui/)) |
| UI handlers | Event handlers run tasks with row `{Atom.Write}` and error type `Void`, keeping `Ui`, `Action` and `View` free of viral service and error rows; an action that needs services or typed errors provides and handles them inside its own task, while unrecovered defects reach the root supervisor |
| UI tracing & bundle budgets | Every UI action runs inside a named trace span and every `Atom.Write` logs its cause and compiler-injected `Module:line` at debug level. Tracing stays always-on (~4.4 KB gzip) inside tracked gzipped bundle budgets enforced by `tools/bundle-size/programs.mjs` (Effect: `pure` 13 KB, `counter` 118 KB, `atoms` 117 KB, `playground` 150 KB, `rpc` 56 KB, `email` 48 KB, `fullstack` 56 KB; Effect-free `rt`: `pure-rt` 6 KB, `rpc-rt` 8 KB, `email-rt` 12 KB, `counter-rt` 80 KB, `atoms-rt` 80 KB, `playground-rt` 150 KB; docs `codemirror` chunk 109 KB) |
| Entry points | Apps declare named executables in `entries` (`entry` is shorthand for `main`), emitting one `flick-<name>.js` runner (or per-entry Go binary / `.fvm` entry) alongside shared compiled modules. Re-exporting `main` is a valid entry that resolves to the defining module, whereas re-exporting `tests` does not duplicate test discovery. Browser pages are imported directly by bundlers (such as `@flick-lang/astro` or Vite) rather than wrapped in CLI entry runners |
| Development of pages | `flick dev` restarts server entries on source changes and drives Vite HMR for browser entries: `Runner.Browser`'s `hotDispose` snapshots labelled top-level atoms and form drafts before interrupting fibers and unmounting roots, and `hotCarry` seeds matching labels in the replacement module while re-running task atoms; for `.fvm` workloads, `flick-vm` also supports in-process safe-point `swap_definitions` with typed `Ref` migrations |
| Documentation bundles | Interactive playground and course widgets are written in Flick, compiled to ESM workers and checked against per-chunk lazy-loading and gzip budgets by `docs/scripts/chunks.mjs`. A standalone Starlight 404 page provides English and Russian recovery links without entering navigation or search |
| Run generation locks | `flick run` reserves `.flick/run/<pid>-<n>/` atomically before spawning a child lock; Unix probes owner/child liveness without sending signals and preserves malformed or unreadable locks conservatively |
| Foreign type inspection | `js:ffi` resolves `.d.ts` surfaces through TypeScript in `@flick-lang/dts-importer` (JSON over stdio); `go:ffi` resolves Go package exports and struct layouts through an embedded `go/types` inspector inside `backends/go` (see [FFI](../../reference/ffi/)) |
| npm packages & stdlib layout | Published npm packages live under `@flick-lang/*`: `runtime`, `effect-ts`, `dts-importer`, `astro` and `content-mapper`. The standard library is split into embedded `packages/core` (`Prelude`, `Eff`, `Schema`, `Failure`, and `Fiber`, `Scope`, `Layer`, `Exit`, which `scope`, `defer`, `errdefer` and `provide` lower to, …) plus nine implicit source packages in dependency order (`std`, `stream`, `process`, `ui`, `http`, `rpc`, `observability`, `cli`, `js`), fetched and pinned per `std-v<version>` tag in `flick.lock` (embedded into the compiler binary only when `embedded-std` is enabled) |
| Generated names | Simple space-separated instance heads emit `$i_<Class>_<Type>` (`$i_Show_Float`); compound heads (`Show (List a)`) append an 8-hex FNV suffix. Constructor tags retain their 48-bit identity hash (`Circle#d930eed2c811`) in both debug and release builds across packages (costing ~138 B gzip in the playground and <=24 B in other tracked apps) so `derive`, `show`, `equals` and serialized codecs never diverge by profile |
| Release checks | Tagged releases gate native binary builds, WASM component archives and package publication on the full reusable CI matrix |

## Resolutions of gaps in the specification

The specification fixes the core semantics while leaving several surface syntax
and library conventions to the implementation. Those choices are summarized here
and specified in full in the reference.

| Gap | Decision |
| - | - |
| Comments | `//` line comments, nested `/* … */` block comments and `///` doc comments consumed by `flick doc` and LSP hover; `//` is also valid inside `sql { … }` (see [Whitespace and comments](../../reference/syntax/#whitespace-and-comments)) |
| Strings | Escapes `\n \t \r \\ \" \0 \u{…}` (braced 1–6 hex digits, no UTF-16 surrogates, no digit immediately after `\0`); raw `r"…"`, `r#"…"#`, …; dedented multi-line `"""…"""`; typed interpolation `\{e}` via `Display` (see [String literals](../../reference/syntax/#string-literals)) |
| Operators | Fixed precedence table, no custom infix operators. Weakest to strongest: postfix `catch \| pat -> …` (`-1`, non-associative), `<\|` (`0`, right, non-mixing with `\|>`), `orelse` (`0½`, right, weaker than `\|>` so `x \|> find orelse d` is `(x \|> find) orelse d`), `\|>` (`1`, left), `\|\|` (`2`, right), `&&` (`3`, right), `== != < <= > >=` (`4`, non-associative), ranges `a..b`, `a..<b`, `a..` (`4½`, non-associative), `++` (`5`, right), `+ -` (`6`, left), `* / %` (`7`, left), `**` (`8`, right), prefix `-` / `not` / `await` / `ignore` / `echo` (`9`), composition `>>` (`9½`, left) and `<<` (`9½`, right, non-mixing), function application `f x y` including expression holes `_` (`10`, left), and postfix `?`, `.field`, optional `.?field`, `M.x` and shorthand field accessors `.a.b` / `.a.?b` (`11`, left). Bitwise operations are functions on `Int.*` and fixed-width integer modules (see [Operator table](../../reference/syntax/#operator-table)) |
| Bool and `if` | `Bool` has literals `true` and `false` (valid in patterns); `if c then a else b` is an expression where `else` may be omitted when the branch returns `Unit`, supporting `else if` chains and layout-indented blocks (see [Layout](../../reference/syntax/#layout) and [Expressions](../../reference/syntax/#expressions)) |
| Numeric literals | JS-compatible `NumericLiteral` grammar: decimal, scientific `1e-3`, `0x`/`0o`/`0b`, single interior `_` separators and `n` suffix for `BigInt`; legacy octal `010`, leading-zero `09`, leading `.5` and trailing `5.` are syntax errors so `.` remains unambiguous for field projection; fixed-width types use checked literals and `Int8`…`UInt64` / `Float32` conversions (see [Float literals](../../reference/syntax/#float-literals)) |
| `.fln` notation | First-class typed configuration and fixture format (`.fln` — Flick Literal Notation), checked and formatted by `flick check` / `flick fmt` / `flick lsp` (`flick/src/fln_files.rs` over `fln`) and parsed in user programs through the pure-Flick `Fln` modules in `packages/std` |
| Parameterized & higher-order modules | Structural module contracts (`type module`), parameterized modules, generative result types and packed existential modules elaborate statically, with `ModuleTemplate` serialized into `.iface` v35 for offline cross-package instantiation (see [Module contracts and parameterized modules](../../reference/modules/#module-contracts-and-parameterized-modules)) |
| Tests & companions | Declarative `suite "…" { … }` and `test "…" { … }` blocks (expanded by the built-in `test` plugin in `plugins/test`) with `expect … \|> to.equal …` matchers, lifecycle hooks, fixtures and `test.each`, alongside plain `tests : List Test.Test`, `Test.property` and `Gen.*` generators. A companion file `src/Foo.test.fl` sees private declarations of `src/Foo.fl` without widening its public `.iface` (see [Testing](../../reference/testing/) and [Stdlib tests](../../reference/stdlib/#tests)) |
| Host & platform API | Effectful host capabilities are explicit `Host.*` services (`Host.Console`, `Host.Clock`, `Host.Random`, `Host.Environment`, `Host.Arguments`, `Host.Process`, `Host.Live`, `Host.BrowserLive`) alongside `Platform` helpers, allowing deterministic virtualized testing and capability gating across JS, Go and VM (see [Modules](../../reference/stdlib/#modules)) |
| `AppError` | Prelude error type `type error AppError = AppError { message : String; details : Option String }` with `App.fail : String ->{; AppError} a`; entry runners print `error: <message>` cleanly and exit with status `1` (see [Entry runner](../../reference/runtime/#entry-runner)) |
| Proofs, refinements & contracts | `proof name params where goal = …` (`equal`, `holds`, `same_type`), `law` and `proof … where lawful C T = { … }` are checked in the terminating `PureTotalV1` kernel (`flick prove` for `proofs/`, open buffers in `flick lsp`) and erased before codegen; `refined type` obligations (`T.prove e`) are discharged from path facts during ordinary type checking; function `where require … ensure …` contracts are always type-checked and statically verified by `flick prove` (`PureTotalV2` + `omega` linear integer solver + `ContractCert` certificates), reporting concrete counterexample witnesses on failure (see [Proofs](../../reference/proofs/)) |
| Extensible attributes | Built-in (`@native`, `@native when …`, `@deprecated`) and plugin- or backend-declared namespaced attributes (`@ts`, `@go`, `@derive:…`) attach to declarations, constructors and record fields, validated against `PluginMetadata.attributes` and target descriptors |
| SQL table metadata | `sql table Name "table" { col : sql_type [not null \| null] [primary key] [unique] [default] [generated always \| generated by default] as T [via codec] }` generates both row type `Name` and typed metadata `Name$table : Sql.Table "table" { … }`, matching migration-derived schemas (see [Tables](../../reference/sql/#tables)) |
| FFI overrides | `js:ffi import` and `go:ffi import` write only `<Pkg>/Generated.fl`; user-maintained wrapper modules (`<Pkg>.fl`) hold idiomatic or `@native` bindings stamped with `reviewed "<pkg>@<ver> sha256:…"` and re-export the rest, verified in CI by `js:ffi check` / `go:ffi check` (see [Reviewed bindings and `ffi check`](../../reference/ffi/#reviewed-bindings-and-ffi-check)) |
| Shadowing and ambiguity | Local bindings shadow outer names silently. A top-level definition colliding with an explicit `import … exposing (name)` is `FLICK-R009`, while names from `exposing (..)` are shadowed silently. Two explicit imports of different entities under the same name fail immediately with `FLICK-R010`; `(..)` collisions report `FLICK-R010` only at use sites; re-exports of the same underlying entity never conflict, and import order never changes resolution (see [Shadowing and ambiguity](../../reference/modules/#shadowing-and-ambiguity)) |
| HTTP | Library combinators (`Http.*`, `HttpApi.*`) rather than dedicated grammar (see [The boundary of the language core](../../spec/05-errors-and-concurrency/#the-boundary-of-the-language-core)), with path, query, header and body codecs derived from `Schema a` (see [Typed HTTP APIs](../../reference/http-api/)) |
| CLI eDSL | `cli "name" { … }` (`plugins/cli`) with `description`, `flag`, `arg`, `subcommand` and `handle` elaborates into `Cli.*` combinators that run natively across the default `rt` runtime, the Effect adapter, Go (`flickrt`) and the `flick-vm` Engine (see [CLI eDSL](../../reference/cli-dsl/) and the [specification](../../spec/08-type-programming-and-edsl/#cli-edsl-flags-arguments-and-subcommands)) |
| Class methods | Methods use plain signatures `name : T` (`val` is rejected as `FLICK-S010`). Placing `let name … =` immediately below a signature inside the `class` block defines a default implementation; signatures without a body are abstract and required in every `instance` (`FLICK-C011`, see [Instances](../../reference/classes/#instances)) |
| Packages with Flick modules | Dependents compile Flick source packages directly (from a path, git tag or sha256-pinned tarball fetched by `flick install` into the package store and locked in `flick.lock`), never trusting prebuilt third-party `.iface` binaries; checked packages and workspace modules are reused locally through `PackageCache` and `ModuleStore` (see [Flick dependencies](../../reference/project/#flick-dependencies)) |
| Implicit `mut` blocks | Deferred: local state is used inside an explicit `mut { … }` block or a `->{mut s}` arrow, and a use outside both is `FLICK-E001`. A comparison corpus checked against the reference model (`tests/check/fail/regions/implicit/`) tried three insertion rules. Masking at every function boundary changes the types of local helpers accepted today, and the smallest enclosing block moves when one more use appears, so both are dropped. A block around the whole body of a function with a pure signature keeps public types and results, but later errors would point into a block the source does not show; it returns only as a safe fix on `FLICK-E001` that writes the block whenever the wrapped function checks cleanly ([#2197](https://github.com/bondiano/flick-lang/issues/2197)). No rule infers nested regions (see [Private mutable storage](../../reference/regions/#private-mutable-storage)) |

## Instances of user types

The [MTL example](https://github.com/bondiano/flick-lang/tree/main/examples/mtl)
defines `Functor`, `Applicative` and `Monad` instances in Flick for
[Identity](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/Mtl/Identity.fl),
[MaybeT](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/Mtl/MaybeT.fl),
[StateT](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/Mtl/StateT.fl),
[ReaderT](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/Mtl/ReaderT.fl),
[WriterT](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/Mtl/WriterT.fl)
and [ExceptT](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/Mtl/ExceptT.fl).
They use ordinary constructors, pattern matching and `do`; no transformer
primitive or foreign implementation is needed.

Under typing by use, three rules make these instances expressible:

- A generic bound `a^c` bounds the complete value, including its existing
  qualifications; it does not add `c` to an otherwise unknown capture set.
  A function or nominal wrapper may still need a hidden-capture qualifier.
- A later stage holds nothing implicitly: it needs live what its earlier
  parameters reach, which elision reads into the signature. Constructors
  retain their fields' captures, and patterns project the enclosing bound
  back to fields, including delayed computations. A pure callback may hold
  a region it never uses.
- Prelude callbacks are capture-polymorphic per invocation: for example,
  `flat_map` takes `(forall v. a^v -> (m b)^(c + v))^c`.
  `v` is independent of the computation's bound `d`: a `StateT` state or
  `ReaderT` environment can arrive only when the computation is run, and
  what the callback returns holds nothing of its input.

These are bounds, not erasure: concrete scoped regions and explicit stored
qualifications survive substitution, and mutable storage stays invariant.
See [Regions and captures](../../reference/regions/).

To use the layers, follow [App.Plan](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/App/Plan.fl):

```flick
# import Mtl.Identity exposing (Identity)
# import Mtl.MaybeT exposing (MaybeT)
# import Mtl.StateT exposing (StateT)
# import Mtl.ReaderT exposing (ReaderT)
# type alias Config = { budget : Float; overhead : Float }
# type alias PlanState = { remaining : Float; completed : List String }
#
type alias Planner a = MaybeT (StateT PlanState (ReaderT Config Identity)) a
```

Its `do` program imports `ask`, `get` and `put` from `Mtl.Classes`; inherited
capability instances cross the intervening layers automatically. The shared
`MonadTrans.lift` deliberately reaches an explicitly typed inner action.
Run the stack from outside in: `MaybeT.run`, `StateT.run` with initial state,
`ReaderT.run` with configuration, then `Identity.run`. Failure preserves the
state of completed steps; the default planner CLI remains unchanged.

`MonadState`, `MonadReader`, `MonadWriter` and `MonadError` put the monad first,
with an FD from it to the capability's payload. Coverage closes determining
head variables over the context's dependencies and instantiated superclasses.
Coherent selection still uses complete heads, never context search; structural
context restrictions and solver budgets remain mandatory. Each transformer
owns its instances, and the outermost repeated native capability wins.

`pass` stores a rank-1 `(w -> w)^c` modifier independently of the action bound;
putting a polymorphic `forall` inside its tuple would require impredicative
instantiation. Explicit local reshape annotations retain this stored qualifier.
Actual later-supplied state/environment captures still reach the result.
`catch_error` is handler-first and catches domain errors, not typed Eff errors,
defects or interruption. StateT outside ExceptT restarts the handler at entry
state; WriterT outside ExceptT cannot return a failed output pair. Reversing
those layers preserves the state or log before the domain error.

The MTL example includes all five MonadTrans instances, the 20 capability
paths, laws and an `App.Capabilities` workflow over Identity and a cold Eff base.
This is an enumerated set, not all Haskell transformers. No transformer
primitive, quantified MonadTrans superclass or Eff runtime adapter is needed.
