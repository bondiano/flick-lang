---
title: "FLICK-P072"
---

The tables `[target.<name>.memory]` and `[target.<name>.limits]` of
`flick.toml`, or the board file they name, describe memory that cannot exist:
two regions overlap, a use is placed in a region that is not there or cannot
be written, a size is too large, or a project asks for more than its board
allows. The message names the case.

```toml
[target.vm.memory.regions.sram]
size = "320KiB"
origin = 0x3FC88000

[target.vm.memory.uses]
heap = "sram"

[target.vm.limits]
heap = "128KiB"
```

A use is placed in one region and never moves to another by itself. When the
memory of a board is in its own file, `flick.toml` places uses and lowers
limits; the regions stay in that file.
