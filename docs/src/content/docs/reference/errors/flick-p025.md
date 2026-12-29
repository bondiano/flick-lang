---
title: "FLICK-P025"
---

`flick diff` reads the project as a git revision has it into a temporary
directory and compares the public API there with the working tree's. It needs
`git`, a revision that exists (the latest tag when none is named) and a project
that checks without errors in both. The libraries the revision takes by path
must be in the same repository: what other directories held then is unknown.

```text
flick diff v1.2.0
```
