# A project for a coding agent

A shop in four modules. `preview` shows the receipt of a cart and is pure.
`submit` returns the same receipt and may write to `Journal`. Both use
`receipt`, which uses `entry`:

```text
preview -> receipt -> entry
submit  -> Journal.append, entry
        -> receipt -> entry
```

Run it from the root of the repository:

```sh
cargo build -p flick
export FLICK_STD_PATH="$PWD/packages/std"
cd examples/agent-journal
../../target/debug/flick check
../../target/debug/flick test --target vm
```

## What an agent can ask

Set the tools up in a copy, as `init` writes files:

```sh
flick agent init --claude --dry-run   # shows what it would write
flick agent init --claude
```

Without `--claude` the command writes only the `AGENTS.md` section, and any MCP
client can start `flick mcp --stdio`. No tool needs a network or an editor. The
[reference](https://flick-lang.dev/reference/agents/) lists them and says how to
turn each off.

Three edits show what each tool is for.

1. Write `emails` with a lambda, `List.map (\customer -> customer.email) customers`.
   `flick agent fix src/Shop/Cart.fl` makes `.email` of it, and so does the hook
   after an edit, before the model is asked again.
2. Write to the journal in `entry` instead of `submit`, and add the effects to its
   signature. `flick check` stops at `receipt`, which is pure. No fix changes a
   signature. `flick_impact` about `Shop.Cart.entry` names `receipt`, `preview` and
   `submit` at once, so it is clear that `preview` would write too.
3. Call `Journal.append` twice in `submit`. The types allow it and no tool
   objects. The test "an order is written down once" fails.

[`tools/agent-bench`](../../tools/agent-bench/README.md) measures these edits.
