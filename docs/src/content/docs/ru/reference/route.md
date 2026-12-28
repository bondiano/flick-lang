---
title: "Маршруты"
source_hash: "972ef2ac4944ab60"
---

Используйте один тип URL для разбора запроса на сервере, создания ссылок и переходов в браузере.

```flick
module App.Pages exposing (..)

import Ui.Router as Router
import Ui.Node as N

type Page =
  | Home
  | User Int
  | Search { q : String; page : Option Int }
  deriving Eq, Show, Schema, Url

initial : Router.Model Page
let initial = Router.request Page.url "/user/42"

profile : N.Node (Router.Msg Page)
let profile = Router.link Page.url (User 7) [N.text "Profile"]
```

Функция `Router.request` возвращает канонический адрес и `Some (User 42)`. Неизвестный адрес даёт `None`. Поля `Search` соответствуют параметрам запроса.

Функция `Router.update Page.url` преобразует `Navigate`, `Replace`, `Back` и `Forward` в команды истории. Хост подтверждает смену адреса сообщением `Location`. Подключите браузер через `@flick-lang/runtime/browser/history`. Обычный щелчок по локальной ссылке меняет маршрут. Щелчок с клавишей-модификатором по-прежнему открывает вкладку.

Создайте отдельное хранилище для каждого посещения и закройте его по сигналу отмены. Функция `Ui.Router.Load.start` запрашивает данные один раз. Сериализуйте готовое состояние для гидратации. При смене адреса `visit` начинает новое поколение, а `finish` игнорирует запоздалые ответы.
