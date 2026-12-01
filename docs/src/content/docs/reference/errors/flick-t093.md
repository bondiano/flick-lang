---
title: "FLICK-T093"
---

A kind signature `type F : K` gives the kind of one declaration of its own
module: a `type`, a `type alias` or a `type let` named `F`. The declaration
may stand before or after the signature, with other declarations between
them. A name has at most one kind signature. A signature without such a
declaration, a second one, one for a name another module declares, and one
for a `kind`, a class or a service are errors.

```flick fail T093
type Box : Type -> Type
```

Declare what the signature describes:

```flick
type Box : Type -> Type

type Box a = Box a
```
