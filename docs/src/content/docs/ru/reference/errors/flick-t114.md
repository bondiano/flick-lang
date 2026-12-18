---
title: "FLICK-T114"
source_hash: "ddff192b9274f357"
---

Если именованный набор задаёт все сервисы и ошибки вызова, его имя можно
написать слитно со стрелкой. `->Reads` означает то же, что и `->{...Reads}`.

```flick fail T114
# type error Missing = Missing
# service Users =
#   get : Int ->{; Missing} String
type alias Reads = {Users; Missing}

load : Int ->{...Reads} String
let load = Users.get
```

Команда `flick check --fix --only T114` заменит сигнатуру на
`load : Int ->Reads String`. Для отдельного сервиса (`->{Users}`) и для
набора с дополнительными требованиями (`->{...Reads, Async}`) нужны скобки.
