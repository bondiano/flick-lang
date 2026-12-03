---
title: "FLICK-C007"
source_hash: "1afaea55e6e531e4"
---

Разрешение экземпляра должно завершаться: каждая переменная типа в контексте экземпляра
должна появляться в сигнатуре, и каждое ограничение контекста должно быть меньше сигнатуры,
без повторения переменной чаще. `Eq a => Eq (List a)` корректно.

```flick
# type Wrap a = Wrap a
// not `instance Show (List a) => Show (Wrap a)`
instance Show a => Show (Wrap a) =
  show : Wrap a -> String
  let show = fun
    | Wrap x -> show x
```
