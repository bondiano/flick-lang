---
title: "FLICK-P073"
---

Together, the firmware, the program and the limits of its uses need more
memory than a region has, or the program needs more than the limit of one
use. The message names the region, what it needs, what it has and what takes
the most.

`flick build --memory-report` shows everything planned for each region:

```sh
flick build --target vm --memory-report
```

Lower a limit in `[target.<name>.limits]`, place a use in another region in
`[target.<name>.memory.uses]`, or choose a board with more memory.
