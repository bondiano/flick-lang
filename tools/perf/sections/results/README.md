# Sections: cost and change since the last compiler without them

This run answers two questions. First, what sections cost: the same compiler reads the same programs in section form and in explicit form, with each section written as the `fun` it stands for. Second, how the whole pipeline changed between the last compiler before sections and main, on the explicit form, which both compilers read. [Baseline `f718e14b4`](https://github.com/bondiano/flick-lang/commit/f718e14b41a39bf79b721a3d293eacc460278ebe), the parent of PR #1548 · [main `be40a277b`](https://github.com/bondiano/flick-lang/commit/be40a277b8688238dc87e6818fb2477d77ad9a64)

The main compiler was built from main plus the fix to the editor's expand action from the same PR. That fix changes only the code action, which no row measures. Both compilers were release builds. Their SHA-256 digests are `570cce2c…` for main and `71639100…` for the baseline, and the JSON records them in full. Each compiler read the standard library and backend components of its own checkout. Each had a private `XDG_CACHE_HOME` and a private `FLICK_WASMTIME_CACHE_DIR`, so other builds on the machine could not evict what it had cached. [Raw results](sections.json)

The run took place on 2026-12-18 from 19:47 to 20:15 UTC on a shared AMD Ryzen 9 9950X3D: 32 logical CPUs, 60 GiB of RAM, Linux 6.6.87.2 under WSL2, x86-64. The toolchain was Rust 1.100.1, Node 24.22.3, Go 1.27.4 and Git 2.54.0. Other agents used the machine throughout. The one-minute load average ranged from 5.3 to 11.6 across the five phases, and the JSON records it before and after each phase.

## Protocol

The corpus is six programs written around sections: two run cases, two check cases and two language tests. Main's own expand action, driven through `flick lsp`, wrote each of their 65 sections as a function, innermost first. A second sweep then confirmed that no section remained. The explicit copies type-check on both compilers. Main's `flick fmt` changed only the layout of three explicit copies and kept every `fun`.

- **Projects.** Each form is a generated project, passed with `--project`. The section form uses the default lint policy, `short-functions = "require"`. The explicit form sets it to `"off"`, since `require` rejects it. Two more main rows measure the lint itself: the section form under `"off"`, and the explicit form under `"warn"`, which reports 56 `FLICK-T097` warnings. The baseline runs both in an equivalent project and standalone, with its own standard library and backends.
- **Process rows** (`check`, `fmt --check`, cold `check`, runtime). All the commands of a table alternate in one `tools/bench/rusage` group, in rotated order, with one warm-up each. A row keeps the least user+sys CPU time of 15 runs. Stdout must match on every run.
- **Cold rows.** These remove the compiler's caches before every run. The `rm` is included in their CPU time. One extra cold run per row records the stages that `--timings` reports.
- **Language server rows.** `tools/lsp-bench --repeat 20` ran 5 times per source and configuration, in alternating order. A row keeps the least p50 and the least p95 of the five runs. The probe types a dot in a section in the section form, and in its `fun` in the explicit form.
- **Runtime rows.** These build the run cases in release for js (the `rt` runtime) and go, and check stdout against the case's `.stdout`. Each row also records output sizes.

Wasm and the VM are left out. The baseline has neither a Wasm backend nor a VM. Main's Wasm backend also rejects `codegen/sections.fl` with `FLICK-P012`, because the seed has no `Instances.fold_seq`. Measuring the VM would mean building a `flick-vm` runtime per checkout and adding a workload that `tools/bench` does not have.

## Sections cost nothing measurable

On the same compiler, the section form and the explicit form are level wherever the protocol can resolve a difference. Both lint policies are level too. The per-file differences go both ways, by up to 7 ms on files that take 30–50 ms. That is the noise floor of these rows, and every sum below is within 2%.

| Measurement, main | Section form | Explicit form | Change |
| --- | ---: | ---: | ---: |
| `check`, warm, sum of 6 files, ms CPU | 565.9 | 571.3 | −0.9% |
| `check`, warm, lint off / lint warn, ms CPU | 556.9 | 562.4 | |
| `fmt --check`, warm, sum, ms CPU | 742.4 | 749.3 | −0.9% |
| `fmt --check --layout-only`, sum, ms CPU | 26.0 | 26.1 | −0.4% |
| `check`, empty caches, ms CPU | 9,907.8 | 9,847.6 | +0.6% |
| `check`, empty caches, least wall ms | 6,092.9 | 5,941.2 | +2.6% |
| Checking Flick modules, empty caches, ms | 30.7 | 29.3 | |
| LSP hover after an edit, p50 ms, 5 smaller files | 23.3–54.0 | 23.7–56.5 | level |
| LSP hover after an edit, p50 ms, `Language/Lists.fl` | 298.1 | 305.3 | −2.4% |
| LSP first open, ms | 583–869 | 596–823 | level |
| LSP peak RSS, MiB | 333.0–334.0 | 331.8–336.0 | level |
| js run, `codegen/sections.fl` / `section_owners.fl`, ms CPU | 32.2 / 31.7 | 32.8 / 32.0 | level |
| go run, both cases, ms CPU | 1.2 / 1.2 | 1.2 / 1.2 | level |

The generated code is the same. The two forms produce js user modules that are identical except for parameter names: a section's parameter is `$section$N`, so the module is 56 and 14 bytes longer. Go binaries differ by 48 and 72 bytes.

## Change since the baseline, explicit form

| Measurement | Baseline | Main | Change |
| --- | ---: | ---: | ---: |
| `check`, warm, sum of 6 files in a project, ms CPU | 591.8 | 571.3 | −3.5% |
| `fmt --check`, sum, ms CPU (baseline: layout only) | 23.1 | 749.3 | 32× |
| `fmt --check --layout-only`, sum, ms CPU | 23.1 | 26.1 | +13% |
| `check`, empty caches, in a project, ms CPU | 5,819.3 | 9,847.6 | +69% |
| `check`, empty caches, in a project, least wall ms | 5,819.5 | 5,941.2 | +2.1% |
| `check`, empty caches, no project, ms CPU | 2,019.9 | 4,232.0 | +110% |
| `check`, empty caches, no project, least wall ms | 2,020.2 | 573.4 | 3.5× faster |
| LSP hover after an edit, p50 ms, 5 smaller files | 17.4–50.9 | 23.7–56.5 | +4.4…6.3 ms |
| LSP hover after an edit, p50 ms, `Language/Lists.fl` | 319.5 | 305.3 | −4.4% |
| LSP first open in a project, ms | 2,074–2,233 | 596–823 | 2.7–3.6× faster |
| LSP peak RSS in a project, MiB | 86.8–87.5 | 331.8–336.0 | 3.8× |
| js run, `sections` / `section_owners`, ms CPU | 72.4 / 72.6 | 32.8 / 32.0 | 2.2× less |
| js output, bytes | 67,076 / 53,757 | 98,608 / 97,168 | +47% / +81% |
| js user module, bytes | 2,528 / 825 | 1,575 / 704 | −38% / −15% |
| go run, ms CPU | 1.7 / 1.2 | 1.2 / 1.2 | |
| go binary, bytes | 7,267,859 / 2,452,844 | 2,599,747 / 2,589,115 | −64% / +5.6% |

- **`flick fmt`.** Typed `flick fmt` now type-checks each file to write the canonical function forms. That makes it 32 times the cost of the baseline's layout-only `fmt` on this corpus, about as much as a `check`. `--layout-only` keeps the old cost within 3 ms over six processes.
- **Cold check.** An earlier observation set 2.4 s for the baseline against 7.7 s for main. That gap holds in CPU time, but it compared a standalone file with a project. Like for like, main spends 4.0 s more CPU than the baseline in a project and 2.2 s more standalone. In wall time it is level in a project and 3.5 times faster standalone.
  - Where the time goes: main checks the built-in modules in parallel, which takes 536–549 ms of wall time against 2,020–2,224 ms. That buys wall time with CPU.
  - In a project, both compilers compile the backend components with an empty Wasmtime cache. Main's `backend component init (wasmtime load)` stage took 5.49–5.69 s. The baseline's whole project resolution took 4.08 s, and its timings have no finer stage. Main's js component is 5,918,874 bytes against 4,338,796.
  - Sections play no part: section and explicit forms are level on main.
  - An earlier run on a busier machine, not kept, shared one Wasmtime cache between runs. With warm compiled components, main's cold project check took 4.4 s CPU and 0.69 s wall, against 2.2 s for the baseline.
- **Language server.** Hover itself stays under 1 ms. Edits on the five smaller files cost 4.4–6.3 ms more, and completion and interface edits follow the same pattern. Main opens a project file 2.7–3.6 times sooner.
- **Language server memory.** Main's server peaks at 3.8 times the baseline's RSS in a project. Outside a project it peaks at 52–53 MiB, against 49–56 MiB for the baseline: three runs of `section_owners.fl`, not in the JSON. The growth therefore comes with project mode, where the server loads the backend components. This run does not attribute it further.

## Standard performance gate

`tools/perf` gains the row `fmt.corpus`: `flick fmt --check` over the check corpus, median of 5 runs. A formatting difference also counts as success, and the row has no budget yet. Measured on its own on this machine during the same session, it took 5,213 ms, against 2,389 ms for `check.corpus`.

## Reproduction

```sh
just perf-sections
```

The first run archives the baseline revision to `target/perf/sections/baseline` and builds it in release. Every later run rebuilds both compilers, which is incremental, and rewrites `sections.json`. The full protocol took 28 minutes on this machine.

- `just perf-sections <revision>` compares with another baseline.
- `just perf-sections <revision> --rounds 3 --lsp-rounds 1 --out FILE` gives a quick look without overwriting the results.
- `node tools/perf/sections/report.mjs [FILE]` prints every table from a results file.
- The harness is `tools/perf/sections/run.mjs`, with its phases in `phases.mjs` and the LSP-driven expansion in `expand.mjs`. It needs Go for `tools/bench/rusage` and the go rows, and Node for the js rows and the language-server client.
