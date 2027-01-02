# An upload that is stored once

`Shop.Upload` gives the rules of an upload as a `machine` block. A machine by
itself does not know what arrives when: an answer can come late, twice or never.

`Shop.Client` puts the machine among the parts it works with, as one system: the
client, the one that stores the upload, and what is on its way between them.
Each thing that may happen is an action. The model is small: it starts with two
sealed bytes, the client tries at most three times, and an attempt in doubt
always turns out to be published. The client asks the service `Wire` for an
answer in `admit`, as a program does, and `input` gives it the answer that an
action brings.

`Shop.Rules` says what must hold in whatever order they happen, and that a client
in doubt learns what became of its upload. The spec `FaultyClient` has the first
rule for a client that does not look at which attempt an answer is of.
`SilentStore` has the second one without the promise that somebody looks.

Run this from the directory:

```sh
flick spec verify
```

The first client keeps both rules in all 26 states of this model. That says
nothing of a client that tries more often, or of a store that loses an upload.
For the other one, the command shows the five actions that leave two commits
open at once. Without the promise it shows a client that waits for ever. The
exit code is 1.

`spec-policy.toml` says what the rules of the first client need to pass, so CI can
ask for them alone:

```sh
flick spec verify UploadSafety --policy spec-policy.toml
```

[Specs of state machines](https://flick-lang.dev/reference/machine-spec/#a-machine-among-others)
describes systems and what a search of one shows.
