---
title: "FLICK-T111"
source_hash: "ab53d157630ff0c6"
---

Аннотация `erased` отмечает параметр чистой функции (`->`, не `->{…}`),
значение которого является свидетельством времени компиляции: пользовательским
ADT или GADT с единственным статически определённым конструктором без полей
полезной нагрузки и без ограничений классов типов. Поскольку параметр стирается
из исполняемых сигнатур, вызовов и одно-ветвевых `match` до оптимизации,
компилятор отклоняет неподходящие типы-свидетели, произвольные аргументы
вызовов, утечки во время исполнения (возврат, помещение в структуры данных или
передачу в обычный параметр) и ветвление по стираемым данным (несколько ветвей,
условия `when` или or-образцы).

```flick fail T111
module App.ErasedWitness exposing (..)

kind BatchShape = Empty | Present

type NonEmptyEvidence (s : BatchShape) =
  | PresentEvidence : NonEmptyEvidence Present

bad : erased (NonEmptyEvidence s) -> NonEmptyEvidence s
let bad ev = ev
```

Используйте `erased`-свидетель только для уточнения индексов в единственной
ветви `match` без `when` или пробрасывайте его в другой `erased`-параметр:

```flick
module App.ErasedWitness exposing (..)

kind BatchShape = Empty | Present

type Batch (s : BatchShape) a =
  | EmptyBatch : Batch Empty a
  | FilledBatch a (List a) : Batch Present a

type NonEmptyEvidence (s : BatchShape) =
  | PresentEvidence : NonEmptyEvidence Present

head_value : erased (NonEmptyEvidence s) -> Batch s a -> a
let head_value ev batch =
  match ev with
  | PresentEvidence ->
    match batch with
    | FilledBatch first _ -> first
```
