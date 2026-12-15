---
title: "FLICK-P050"
---

A backend or plugin asked the compiler to run a host tool such as `node`
or `go`. The step failed or was cancelled. The message names the step
and includes the end of the tool's output if it exited with an error.

Even after a successful exit, each declared output must be a regular file.
The host accepts up to 256 MiB per executable and 32 MiB per other file.
If a file exceeds its limit, the message reports both sizes in bytes.

The compiler runs each step in a directory of its own beside the output
directory, with only the step's declared inputs. Nothing is published
until every step succeeds, so the files of the last successful build stay
as they were. Fix what the tool's output reports, or report a failure on
generated input to the backend's authors.
