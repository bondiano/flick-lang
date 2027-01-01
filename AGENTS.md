# Working on Flick

These instructions apply throughout the repository. Each top-level area
has its own `AGENTS.md` with its ownership, pitfalls and checks; a group
such as `plugins/` or `backends/` shares one. Read the nearest one before
editing there, and follow it where it is more specific.

## Start here

- Read [CONTRIBUTING.md](CONTRIBUTING.md) for setup and conventions.
- Use the [validation matrix](docs/agents/validation.md) to select checks.
- For compiler work, follow the [compiler workflow](docs/agents/compiler-workflow.md).
- Inspect the current branch and working tree before editing. Treat existing
  changes and other worktrees as someone else's work; do not overwrite or clean them.
- Local research notes are context, not proof of what is implemented. Verify
  relevant claims against this checkout. Do not publish private plans or notes.

## Repository map

| Area | Location |
| - | - |
| Sources, spans and diagnostics | `flick-diagnostics/src/` |
| Lexer and parser | `flick-syntax/src/syntax/` |
| Resolver, checker | `flick-core/src/{resolve,types}/` |
| FFI binding import and check | `flick-ffi/src/ffi/` |
| Lowering and shared IR | `flick-core/src/ir/`, `flick-ir/` |
| State machines read from the IR, their specs | `flick-spec/`, `flick-explore/`, `plugins/machine/` |
| Optimization and backends | `flick-core/src/{opt,codegen}/`, `backends/`, `flick-backend/` |
| Shared Wasmtime host | `flick-wasmtime-host/` |
| CLI, project execution, LSP | `flick/src/`, `flick-core/src/{project,ide}/` |
| Browser compiler | `flick-wasm/` |
| Standard library and plugins | `packages/`, `plugins/`, `flick-plugin/` |
| JS and Go runtimes, their traces | `runtime/`, `runtime-go/`, `flick-trace/` |
| Virtual machine and reference model | `vm/`, `flick-model/`, `formal/`, `docs/formal/` |
| VM scalar code verified with Aeneas | `flick-scalar/` |
| Experiments in Cubical Agda, no part of a build | `cubical/`, `docs/formal/cubical.md` |
| Fixtures and integration tests | `tests/`, `flick-core/tests/`, `flick/tests/` |
| Site and playground | `docs/src/`, `tools/astro-flick/` |
| Editor grammars | `editors/` |

## Preserve the contracts

- Reproduce a bug and add a regression test before fixing it. Assert the
  expected behavior, not just agreement between two implementations.
- Syntax changes must account for parsing, formatting, editor grammars,
  diagnostics/fixes, fixtures and English/Russian documentation.
- Changes to typing, effects, regions or execution semantics must account for
  the reference model and Lean. Update them when their contract changes;
  otherwise explain why they are unaffected. A model proof is not a proof of
  the Rust compiler or either runtime.
- Preserve diagnostic codes, spans and safe fixes unless their change is
  intentional. Review snapshot differences; do not bulk-accept them blindly.
- Do not weaken tests, add known gaps, loosen budgets or remove proof
  obligations merely to pass checks. Propose a contract change explicitly.
- Keep interactive documentation behavior in Flick; use TypeScript for
  browser/compiler interoperability and mounting.
- Do not commit, push, publish or merge unless requested.

## Commit messages

- Use Conventional Commits for every commit: `<type>[optional scope][!]: <summary>`.
  Examples: `fix(perf): restore load measurements`, `docs(agents): require conventional commits`.
- Choose the type that describes the change (`feat`, `fix`, `docs`, `refactor`,
  `perf`, `test`, `build`, `ci`, `chore` or `revert`); add a scope when useful.
- Write a concise English summary in the imperative, without a trailing period.
- Check the exact message before committing or pushing. Existing commits with
  nonconforming messages are not a precedent.

## Finish and hand off

Run the checks for every affected area, not just the edited files. Report
the change, affected guarantees, exact checks and outcomes, skipped checks
with reasons, and remaining risks. Do not call unrun checks passing.
When work is explicitly shared between agents, agree on file ownership and
contract changes first; a separate worktree does not prevent design conflicts.
