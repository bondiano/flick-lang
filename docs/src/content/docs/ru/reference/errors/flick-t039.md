---
title: "FLICK-T039"
source_hash: "15ad51c234f266e4"
---

У функции больше параметров, чем разрешает `[lint] max-params` в `flick.toml`.
По умолчанию лимит равен 4, поэтому предупреждение появляется с пятого
параметра. Функция обратного вызова считается одним параметром. Для `foreign`
компилятор считает аргументы, которые передаются внешней функции, и учитывает
явно заданное значение `arity`.

```flick fail T039
configure : String -> String -> String -> Int -> Bool ->{IO} Unit
foreign effect configure from "./server.js" "configure"
```

Объедините связанные параметры в запись, чтобы при вызове у каждого поля
было имя. Для внешней функции обновите и адаптер, чтобы он принимал запись.

```flick
type alias Server = {
  host : String
  user : String
  database : String
  port : Int
  tls : Bool
}

configure : Server ->{IO} Unit
foreign effect configure from "./server.js" "configure"
```

В разделе `[lint]` можно снизить лимит до трёх (`max-params = 3`) или поднять
до шести (`max-params = 6`). Лимит должен быть положительным целым числом.
Чтобы отключить предупреждение, укажите `allow = ["FLICK-T039"]`.
