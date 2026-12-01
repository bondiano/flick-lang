---
title: "FLICK-T031"
source_hash: "2c1195f24269df49"
---

Предупреждение: `Seq.to_list` последовательности, которая никогда не заканчивается, такой как
`Seq.from`, `Seq.repeat`, `Seq.iterate` или `Seq.cycle`, и то, что `Seq.map` или
`Seq.filter` из них делает, никогда не возвращается. Сначала возьмите её часть с помощью
`Seq.take` или `Seq.take_while`.

```flick
first_squares : List Int
let first_squares = Seq.from 1 |> Seq.map (_1 * _1) |> Seq.take 5 |> Seq.to_list
```
