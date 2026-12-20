---
title: "FLICK-E001"
source_hash: "102ff6fb6b41aa16"
---

Вызов во время выполнения происходит там, где может выполняться только чистый код: в функции, сигнатура которой содержит чистую стрелку `->`, в обратном вызове, который ожидается как чистый, или во время инициализации модуля. Пустая строка `->{}` — та же чистая стрелка. Укажите в строке эффектов то, что нужно вызову: сервис, ошибку или `Alloc`, `State` либо `IO`, — или отложите вызов с помощью `task { … }`.

```flick
# type UserId = UserId String
# type User = User { name : String }
# type error NotFound = NotFound String
service Users =
  get : UserId ->{; NotFound} User

// was: load_user : UserId -> User
load_user : UserId ->{Users; NotFound} User
let load_user = Users.get
```
