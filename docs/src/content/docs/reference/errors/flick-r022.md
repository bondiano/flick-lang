---
title: "FLICK-R022"
---

A qualifier names a module of a package the project declares, but the
module does not import it. Only the modules `Std.Prelude` exposes (`List`,
`String`, `Option`, `Result`, `Int`, `Float` and `Seq`) and the language's own
modules (`Ref`, `Scope`, `Layer`, `Fiber`, `Exit`, …) are reached without an
`import`; any other module of a package, `Duration`, `HashMap`, `Host` or
`Json` of `std` among them, is imported first, also in a file checked without
a project. The safe fix adds `import Monoids` after the module's last
import, so that `fold_map Monoids.Sum [1, 2, 3]` checks.
