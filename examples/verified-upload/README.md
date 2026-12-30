# An upload that is stored once

`Shop.Upload` gives the rules of an upload as a `machine` block. A machine by
itself does not know what arrives when: an answer can come late, twice or never.

`Shop.Client` puts the machine among the parts it works with, as one system: the
client, the one that stores the upload, and what is on its way between them. Each
thing that may happen is an action. `Shop.Rules` says what must hold in whatever
order they happen. The spec `FaultyClient` has the same rule for a client that
does not look at which attempt an answer is of.

Run this from the directory:

```sh
flick spec verify
```

The first client keeps the rule in all of its 26 states. For the other one, the
command shows the five actions that leave two commits open at once, and its exit
code is 1.

[Specs of state machines](https://flick-lang.dev/reference/machine-spec/#a-machine-among-others)
describes systems and what a search of one shows.
