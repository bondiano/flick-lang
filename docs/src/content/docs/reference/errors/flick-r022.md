---
title: "FLICK-R022"
---

A qualifier names a module of a package the project declares, but the
module does not import it. Only the modules of `Std.Prelude` (`List`,
`String`, `Option`, `Result`, `Int`, `Float` and `Seq`) and the built-in
modules are reached without an `import`; any other module of a package is
imported first. The safe fix adds `import Monoids` after the module's last
import, so that `fold_map Monoids.Sum [1, 2, 3]` checks.
