---
title: "FLICK-P047"
---

A plugin whose package says `hooks = ["ir"]` gave the build an IR that
does not hold together: a module named twice, a local used where nothing
binds it, a global of a module the build has not, a span of a file the build
did not read, or a program of another version of the IR. The build stops,
naming the plugin, rather than compile it.

The plugin is at fault: it must give back a `Program` of the version it got,
whose every local is bound where it is used.

As a warning: the plugin sent evidence with its program, and the evidence does
not hold, is about another program, or leaves out a part that changed. Nothing of
the result is used, and the build goes on with the program it had.

The same holds for the file `frozen` of `[plugins.<package>]`. It is old after an
edit of the project's code. `flick build --freeze` writes a new one. With
`frozen-required = true` the build stops.
