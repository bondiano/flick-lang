---
title: "FLICK-T110"
source_hash: "ecee2d6db053cf12"
---

Обработчик `control` захватывает остаток тела `try` в виде `resume`, а
обработчик `abort` отбрасывает это продолжение. Когда через обрабатываемую
операцию живёт недублируемое значение (`!Dup`), повторный вызов `resume`
дублировал бы его; когда живёт линейное значение (`!Discard`), пропуск `resume`
или прерывание `abort` потеряли бы обязательство.

```flick fail T110
module App.ResumeOwnership exposing (..)

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

effect Step =
  control step : Unit ->{} Int

bad : Ticket ->{} Int
let bad t =
  try
    let n = Step.step ()
    n + use_ticket t
  with
  | Step.step () -> resume 1 + resume 2
```

Вызывайте `resume` ровно один раз, когда через операцию `control` проходят живые
линейные обязательства:

```flick
module App.ResumeOwnership exposing (..)

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

effect Step =
  control step : Unit ->{} Int

good : Ticket ->{} Int
let good t =
  try
    let n = Step.step ()
    n + use_ticket t
  with
  | Step.step () -> resume 1
```
