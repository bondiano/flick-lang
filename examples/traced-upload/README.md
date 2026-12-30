# An uploader that records what it does

`Shop.Uploader` writes a file and publishes it with a rename. It does not know
what became of a rename that takes too long, so it looks before it tries again.
It has rules of its own for all this.

`Shop.Upload` gives the rules of an upload as a `machine` block. The uploader
does not call it. It records what it is asked, what it answers and which
commands it runs, and `flick spec trace` compares the record with the machine.

`Shop.Main` uploads one file in a temporary directory. The first rename hangs
until the second one is asked for, so its answer comes late.

Run these commands from this directory:

```sh
digest=$(flick inspect --emit machine Shop.Upload | jq -r .digest)
flick run --target vm -- "$digest" > run.trace
flick spec trace run.trace
```

The last one says:

```text
Shop.Upload as traced-upload 1 recorded it
  conforms  run.trace
  10 turns, 3 rejected; 4 commands, 4 sent; 1 late
```

`--target js` and `--target go` record the same run.

Now change a rule of the uploader, such as `memory.written + size > 4` in
`append`, record the run again, and the command shows the first step where the
two differ. [Specs of state machines](https://flick-lang.dev/reference/machine-spec/#comparing-a-recorded-run)
describes the record and the answers.
