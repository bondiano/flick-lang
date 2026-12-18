---
title: "FLICK-C014"
---

`@implicit` requires a class with two parameters and a single pure method
`a -> b`. Use two distinct concrete types with no instance context, or a
container rule of the form `C a b => C (F a) (F b)`. Here `F` is the same
nominal type constructor on both sides. Each premise removes one layer.

The compiler inserts one call only when the source and target are known,
ordinary checking fails and exactly one conversion applies. Only the outer
instance needs `@implicit`. To keep a conversion explicit, remove the
attribute and call the method directly.

```flick
class Convert a b =
  convert : a -> b

type Minutes = Minutes Int
type Seconds = Seconds Int

instance Convert Minutes Seconds =
  let convert (Minutes n) = Seconds (60 * n)

type Box a = Box a

@implicit
instance Convert a b => Convert (Box a) (Box b) =
  let convert (Box x) = Box (convert x)

duration : Box Seconds
let duration = Box (Minutes 2)
```
