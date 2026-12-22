---
title: "FLICK-E001"
---

A runtime call runs where only pure code may run: in a function whose signature
has a pure arrow `->`, in a callback expected to be pure, or while a module is
initialized. An empty row `->{}` is the same pure arrow. Name what the call
needs in the row, such as a service, an error, or `Alloc`, `State` or `IO`, or
defer the call with `task { … }`.

For local state inside a function whose declared signature ends in a bare `->`,
`flick check --fix` and editor quick fixes offer a safe fix that wraps the
function's body in `mut { … }` whenever the wrapped function checks cleanly.

```flick
# type UserId = UserId String
# type User = User { name : String }
# type error NotFound = NotFound String
service Users =
  get : UserId ->{; NotFound} User

// was: load_user : UserId -> User
load_user : UserId ->{Users; NotFound} User
let load_user = Users.get
```
