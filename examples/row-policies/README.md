# Policies over effect rows

A `type let` can compute the rows of a signature: the services an action
needs and the errors a task may still raise. This example names two such
policies and checks each result against the type written by hand next to
it:

- `NeedsAudit` asks whether an error row names `Timeout`, with
  `Errors.HasName`, and gives the service row `{Log}` when it does and
  `none` when it does not.
- `PublicJobs` goes through the fields of a record with `Row.MapTypes`. In
  each task, `Eff r e a`, it takes `Missing` out of the errors and keeps the
  services and the result; any other field stays as it is.

`public_jobs` builds a value of `PublicJobs Jobs`: its task recovers
`Missing` as `0`, and lets `Timeout` go out, as the type says. Returning the
original jobs instead is `FLICK-E002`, as that task may still fail with
`Missing`.

## Run it from the repository root

Use the checkout's [source setup](../../README.md#try-it-from-source), including
the pinned Rust toolchain, Node.js and pnpm:

```sh
pnpm install --frozen-lockfile
cargo build -p flick

./target/debug/flick run --project examples/row-policies
./target/debug/flick build --project examples/row-policies --target go
```

If `flick` is already on your `PATH`, replace `./target/debug/flick` with `flick`.
The program prints what [`expected.stdout`](expected.stdout) holds: the
fetch of each version of the jobs, where a timeout is `-1`, then the line
the audited action logged.

## When an answer waits

`NeedsAudit {; Missing | e}` waits while `e` is unknown, since `e` may still
hold `Timeout`. A mask answers it: `NeedsAudit {; -Timeout | e}` is `none`.
In the same way, `OnTaskErrors WithoutMissing t` waits while `t` may still
be an `Eff`; an effectful arrow, `Unit ->{Clock; Missing} Int`, is no
`Eff`, and stays as it is.
