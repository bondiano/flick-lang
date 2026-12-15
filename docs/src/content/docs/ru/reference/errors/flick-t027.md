---
title: "FLICK-T027"
source_hash: "2d7535abe1a555f8"
---

По умолчанию Flick запрещает `let assert`. При несовпадении возникает
дефект, которого нет в строке ошибок функции. Если образец подходит всегда,
используйте обычный `let`. В остальных случаях обработайте несовпадение
через `let … else` или `match`. Если выбрали исправление через `match`,
замените каждый `todo` результатом для соответствующей ветви.

Для проверки внутренних инвариантов можно разрешить `let assert` в блоках
проекта. Задайте `no-let-assert = false` в разделе `[lint]` файла `flick.toml`.

```flick
module App.Config exposing (port)

port : List Float -> Float
let port ports =
  match ports with
  | [first, ..._] -> first
  | [] -> 8080
```
