---
title: "Пользовательские интерфейсы"
source_hash: "184ae28a0941ade8"
---

У компонента есть начальная модель, тип сообщений, чистая функция обновления и представление. Добавьте пакет `ui` в зависимости проекта. Чтобы запустить счётчик, поместите на страницу элемент с идентификатором `app`.

```flick
module Main exposing (main)

import Ui.Browser as Browser
import Ui.Core as Core
import Ui.Node as N

type Msg = Increment

update : Int -> Msg -> Core.Next Int Never
let update count Increment = Core.stay (count + 1)

view : Int -> N.Node Msg
let view count = N.button [N.on_click Increment] [N.text (show count)]

main : Unit ->{IO, Async} Unit
let main () =
  Browser.mount "app" { name = "Counter"; init = 0; update; view }
```

Каждый щелчок отправляет `Increment`. Функция обновления возвращает новое число. Браузер меняет текст той же кнопки. Тип `Never` означает, что программа не создаёт команд.

## Команды и время жизни

Верните `Core.with_cmd model command`, когда хост должен выполнить действие. Ввод и вывод выполняет обработчик команды. Функция `Ui.Browser.mount_with` принимает идентификатор элемента, асинхронный обработчик команды, который возвращает сообщение, и программу. Отмена родительской задачи закрывает корень. Запоздалые события до него не доходят.

Для управляемых команд доступны `Exhaust`, `Latest`, `Queue n` и `Concurrent n`. Политика `Latest` отменяет предыдущий запуск, а `Exhaust` игнорирует новые запросы до завершения текущего. Указывайте положительные ограничения. Хранилище `Ui.Store` связывает общие данные и сервисы со временем жизни корня или дочернего компонента.

## Представления и отрисовка

Передайте стабильный идентификатор в `N.keyed`, чтобы сохранить фокус при перестановке списка. Функция `Ui.Html.render` возвращает экранированную разметку или ошибку проверки. Функция `Ui.Web.application` связывает программу со схемой модели, а `Ui.Web.Root.render` записывает отдельный снимок и разметку для каждого корня. Не включайте секреты в сериализуемую модель.

Внутри блока `ui` доступны функции разметки. Несколько выражений после локальных определений образуют соседние узлы.

```flick
module App.Title exposing (title)

import Ui exposing (Ui, plugin ui)

title : String -> Ui
let title name = ui {
  heading (text name)
  paragraph (text "Welcome")
}
```

См. [формы](../form/), [маршруты](../route/) и [контракт переносимого интерфейса](../../contributing/portable-ui-contract/).
