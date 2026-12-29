# Agent modes on the same edits

What does a coding agent spend on one change when Flick gives it a short guide,
an MCP server to ask, fixes that run by themselves, and effects and callers to
look up? Run it from the root of the repository:

```sh
just agent-bench
```

or with a compiler that is already built:

```sh
FLICK_STD_PATH="$PWD/packages/std" node tools/agent-bench/index.mjs target/debug/flick
```

**The model is a script.** No request leaves the computer and no key is needed.
The script decides what a model would do next, so the numbers show what the
tools make possible, not how often a real model gets there. Bytes are not
tokens, and nothing here says how good the code of a real model is.

## What is measured

Each run copies [`examples/agent-journal`](../../examples/agent-journal/README.md)
and takes a part of it out. The task, the first edit, the compiler and the tests
are the same in every mode:

| Task | First edit | What is wrong with it |
| - | - | - |
| `mechanical` | `emails` with `(\customer -> customer.email)` | the lint wants `.email`; a safe fix writes it |
| `effect` | `entry` writes to the journal | it reaches `preview`, which must stay pure, through `receipt` |
| `twice` | `submit` writes the entry two times | the types allow it, one test fails |

Each mode has all of the one before it:

| Mode | What the agent has |
| - | - |
| short guide | the section of `flick agent init`, reading, editing and a shell |
| read-only MCP | `flick mcp --stdio`: types, references, diagnostics |
| automatic fixes | `flick_fix` runs as a hook after each edit, and the agent reads what is left |
| effect context | `flick_context`, `flick_effects`, `flick_dependencies` and `flick_impact` |

The [script](index.mjs) is one for all modes. It reads a file before it edits
it: an edit that replaces a line the script was never shown stops the run. It
repairs only what the output of a tool names, and stops when nothing it was told
says what to do. Where the mode has no `flick_impact`, it learns of the callers
of `entry` one signature at a time, as the compiler reports them.

- *Right at first*: `flick check` and `flick test` pass after the first edit and
  its hook, before the next request to the model. *Right at the end*: the same
  after the last one.
- *Model turns* counts requests to the model. The shortest run takes four: read,
  edit, test, answer. *Repeated* is what comes on top.
- *Input* is what a request sends for the first time, *cached input* what the
  request before it sent too, as if a cache never missed. Both include the guide
  and the definitions of the tools of the mode. *Output* is what the script
  writes.

## Results

| Task | Mode | Right at first | Right at the end | Model turns | Repeated | Tool calls | Input, kB | Cached input, kB | Output, kB |
| - | - | - | - | -: | -: | -: | -: | -: | -: |
| mechanical | short guide | no | yes | 6 | 2 | 5 | 5.3 | 20.5 | 0.6 |
| mechanical | read-only MCP | no | yes | 6 | 2 | 7 | 12.0 | 50.0 | 0.7 |
| mechanical | automatic fixes | yes | yes | 4 | 0 | 3 | 10.2 | 27.8 | 0.3 |
| mechanical | effect context | yes | yes | 4 | 0 | 3 | 14.2 | 39.9 | 0.3 |
| effect | short guide | no | yes | 10 | 6 | 11 | 8.0 | 47.0 | 2.5 |
| effect | read-only MCP | no | yes | 10 | 6 | 14 | 15.1 | 102.5 | 2.5 |
| effect | automatic fixes | no | yes | 8 | 4 | 9 | 13.5 | 74.9 | 2.3 |
| effect | effect context | no | yes | 7 | 3 | 7 | 19.0 | 93.8 | 1.7 |
| twice | short guide | no | yes | 6 | 2 | 6 | 6.3 | 23.9 | 0.8 |
| twice | read-only MCP | no | yes | 6 | 2 | 8 | 12.2 | 51.9 | 0.9 |
| twice | automatic fixes | no | yes | 6 | 2 | 6 | 11.8 | 51.4 | 0.8 |
| twice | effect context | no | yes | 6 | 2 | 6 | 15.8 | 71.5 | 0.8 |

- The fix after the edit saves the two turns of `mechanical`, and the edit is
  right before the model is asked again. In `effect` the hook brings the
  diagnostics with the edit, which saves two more. No hook repairs the effect:
  that stays with the model in every mode.
- `flick_impact` names `receipt`, `preview` and `submit` in one answer. Without it
  the script widens the signature of `receipt` first and takes that back later.
  The saving grows with the number of signatures between the edit and the pure
  function. Here it is one.
- A read-only server saves no turn on these tasks, as `flick check` in a shell says
  the same. Its definitions cost input in every request.
- Every mode with the server takes more input than the guide alone: a project of
  four small files is cheaper to read than to ask about.
- `twice` takes six turns in every mode. A row says that `submit` may write, not
  how often. Only the test sees the second entry.

The [test](index.test.mjs) keeps the turns and the correctness of this table. Run
it with a compiler: `FLICK_BIN=target/debug/flick node --test tools/agent-bench/index.test.mjs`.
