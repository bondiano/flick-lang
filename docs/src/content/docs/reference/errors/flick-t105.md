---
title: "FLICK-T105"
---

An importer reduces an exposed `type let` from the module's interface
alone. So its kind, and what it reduces to, may name only what the module
exposes: a private `type let` it calls travels with it, but a private kind
or type would reach importers that cannot name or match it. It must also
reduce outside the module as it does inside, so it may not look through an
opaque alias of its module.

```flick fail T105
module App.Flags exposing (Keep)

kind Hidden = Marker

type Keep : Hidden
type let Keep = Marker
```

Expose what the function names, or keep the function private:

```flick
module App.Flags exposing (Hidden(..), Keep)

kind Hidden = Marker

type Keep : Hidden
type let Keep = Marker
```
