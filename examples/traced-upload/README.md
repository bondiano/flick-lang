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

## Every run of a model

A record is one run. `Shop.Model` has the steps of the uploader and its disk
without effects, `Shop.Related` takes each of them beside the machine, and
`Shop.Rules` asks whether every step has a match:

```sh
flick spec verify UploaderFollows
flick spec verify UploadRules --backend proof
```

Without a name the first command fails, as it should: the other specs are of
uploaders with one fault, and of two disks that the uploader cannot work with.
One of them does a rename after the uploader looked for the file and did not
find it. The disk of `Shop.Main` never does that. A real one that hangs may, so
a program that retries a rename needs a way to refuse the old one.

[What was proved, tried and assumed](https://github.com/bondiano/flick-lang/blob/main/docs/formal/adapter-simulation.md)
tells how much of this is about `Shop.Uploader` itself.
