---
title: "FLICK-T149"
source_hash: "e335f12c2cfc4b49"
---

Flick распознаёт саморекурсию и взаимную рекурсию функций верхнего уровня.
Команда `flick check --fix --only T149` убирает лишние пометки `rec`
и раскрывает лишние группы `rec { … }`.

```flick keep
factorial : Int -> Int
let rec factorial n = if n <= 1 then 1 else n * factorial (n - 1)
```

Та же функция после исправления:

```flick
factorial : Int -> Int
let factorial n = if n <= 1 then 1 else n * factorial (n - 1)
```

Оставьте `let rec`, если локальная функция должна вызывать себя, а во
внешней области уже есть такое имя. Исправление сохраняет эту пометку,
как и `type let rec`.
