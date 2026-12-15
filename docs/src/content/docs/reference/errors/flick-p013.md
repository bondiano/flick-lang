---
title: "FLICK-P013"
---

If the message says `generation: ran out of its fuel`, the WebAssembly
backend exhausted its instruction budget. For a large project, raise
`backend-fuel` under `[build]` in `flick.toml` or pass a positive integer
to `--backend-fuel`. The default is 10 billion units per call.

If `flick build` could not create the output directory or write a file,
the message names the path and the system error. Check permissions and
whether a file occupies the directory's path, or choose another directory.

```sh
flick build --out-dir build
```
