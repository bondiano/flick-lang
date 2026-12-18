---
title: "FLICK-T114"
---

When a named set supplies all the services and errors of a call, write
its name directly after the arrow. `->Reads` means `->{...Reads}`.

```flick fail T114
# type error Missing = Missing
# service Users =
#   get : Int ->{; Missing} String
type alias Reads = {Users; Missing}

load : Int ->{...Reads} String
let load = Users.get
```

`flick check --fix --only T114` changes the signature to
`load : Int ->Reads String`. Keep the braces for a single service
(`->{Users}`) or when adding to the set (`->{...Reads, Async}`).
