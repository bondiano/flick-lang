---
title: "FLICK-T141"
source_hash: "5d985ec7976ccd32"
---

Блок `provide`, тело которого — только другой блок `provide`, — ошибка с
безопасным исправлением, которое записывает их провайдеры одним списком:
`provide a { provide b { body } }` — это `provide a, b { body }`.
`[lint] provider-lists = "warn"` в `flick.toml` делает её предупреждением,
а `"off"` отключает; `flick fmt` тоже делает это исправление.

Список устанавливает провайдеры слева направо, каждый в области видимости
предыдущих, — это те же области, что дают вложенные блоки, поэтому
программа работает так же. Списки тоже объединяются, внешние провайдеры
первыми: `provide a, b { provide c { body } }` и
`provide a { provide b, c { body } }` — это `provide a, b, c { body }`, а
цепочка из трёх и более блоков — одно сообщение с одним исправлением.

Сообщается только о блоке, в котором нет ничего, кроме внутреннего блока:
другая инструкция или `let` рядом с ним либо другая форма между ними,
например скобки или `try`, оставляют блоки раздельными. Так же действует
комментарий между последним провайдером внешнего блока и внутренним
`provide` или между закрывающими скобками: в списке для него нет места, и
такой комментарий может объяснить, почему блоки остаются вложенными.
Комментарий внутри внутреннего блока остаётся на своём месте.

```flick fail T141
module App.Example exposing (run)

service Log =
  write : String ->{} Unit

service Clock =
  now : Unit ->{} Int

run : Log.Impl -> Clock.Impl -> Unit ->{} Int
let run log clock () =
  provide Log log {
    provide Clock clock { Clock.now () }
  }
```

Исправление записывает:

```flick
module App.Example exposing (run)

service Log =
  write : String ->{} Unit

service Clock =
  now : Unit ->{} Int

run : Log.Impl -> Clock.Impl -> Unit ->{} Int
let run log clock () =
  provide Log log, Clock clock { Clock.now () }
```
