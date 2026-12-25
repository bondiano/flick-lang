---
title: "Серверные функции"
source_hash: "cbe0db7c2a530e4e"
---

Функция `server fn` выполняется на сервере. Клиент может вызвать её по имени
даже из браузера. Укажите пакет `void-rpc` в [зависимостях проекта](../project/#зависимости-flick).
По одному объявлению встроенный плагин `server` создаёт серверный маршрут,
код для вызова с клиента и кодеки. Импортируйте `Server`, чтобы обратиться
к сервису или обработчику.

```flick
module App.Shop exposing (Order, OutOfStock, place)

import Server
# import App.Db

type alias Order = { item : String; count : Float }
  deriving Schema

type error OutOfStock = OutOfStock String
  deriving Schema

/// count <= 3
place : Order ->{Server.Server, App.Db.Db; OutOfStock} String
server fn place order =
  if order.count > 3 then Fail.fail (OutOfStock order.item)
  else App.Db.save order
```

Сигнатура над `server fn` задаёт параметры функции, нужные серверу сервисы
и возможные ошибки. Эффекты указывают у последней стрелки. Например, функция
типа `String -> Float ->{Server.Server} String` принимает два аргумента.
Для клиента у функции `place` другая сигнатура.

```flick
# import Rpc
#
# type alias Order = { item : String; count : Float }
# type error OutOfStock = OutOfStock String
#
place : Order ->{Async; Rpc.ClientError, OutOfStock} String
# let place order = order.item
```

Клиентский вызов может приостановиться, поэтому ему нужен `Async`.
Сервисы `Server.Server` и `App.Db.Db` предоставляет сервер. На клиенте
вызов можно поместить в обработчик или в задачу `Atom.task (task { place order })`.
Ошибку `OutOfStock` клиент получит без изменений. Ошибка `Rpc.ClientError`
означает, что запрос не дошёл до сервера или клиент не смог декодировать ответ. Вызов идёт по пути
`Server.path` (`/_flick/fn`) на origin ближайшего `Server.with_origin`, а
без него в браузере — на origin страницы (см.
[Вне браузера](#вне-браузера)).

Секреты остаются на сервере так же: `Config.redacted` требует
`Server.Server`, поэтому клиентский вход, который прочёл бы пароль или ключ,
получает `FLICK-E009`, и ни имени секрета, ни его значения нет в бандле
страницы.

Пока `Server.handler` обслуживает функцию в процессе, её вызов в том же
процессе (так делает страница, отрендеренная на сервере) выполняется в
памяти: с сервисами обработчика, заголовками обслуживаемого запроса и
кодеками для всего, что передаётся, как по HTTP. Задача атома, запущенная
при рендере страницы, тоже попадает в трейс запроса.

## Вне браузера

У программы, которая не страница, например у клиента командной строки или
теста, своего origin нет. `Server.with_origin` задаёт его вызовам задачи,
а вне его такой вызов завершается ошибкой `Rpc.ClientError`. Вызов ничего
не читает из окружения, поэтому программа, которая берёт адрес сервера из
переменной, читает её сама и указывает `Host.Environment` в своей строке
эффектов:

```flick
# import Server
# import Rpc
# import Host
# import Platform
# type alias Order = { item : String; count : Float }
# type error OutOfStock = OutOfStock String
#
# place : Order ->{Async; Rpc.ClientError, OutOfStock} String
# let place order = order.item
#
main : Unit ->{Host.Environment, Host.Console, Async; AppError} Unit
let main () =
  let origin = Option.with_default "http://127.0.0.1:3000" (Platform.env "FLICK_SERVER_URL")
  let placed =
    try Server.with_origin origin (task { place { item = "tea"; count = 1 } }) with
    | OutOfStock item -> "out of stock: " ++ item
    | Rpc.ClientError message -> message
  Platform.stdout_line placed
```

В браузере `Server.with_origin` отправляет вызовы на другой origin, не
страницы, и тогда нужен CORS (см. [На Go-target](#на-go-target)). Вызов,
который выполняется в памяти, остаётся в памяти и внутри него.

## Обслуживание

`server place` — реализация, `Server.Function r`, где строка `r` содержит
`Server` и все сервисы, необходимые реализации функции. `Server.handler` обслуживает список таких
функций на одном маршруте; использование `server place` в коде клиентской точки входа
требует `Server`, поэтому компилятор его отклоняет.

```flick
# import Http.ServerRequest exposing (ServerRequest)
# import Http.ServerResponse exposing (ServerResponse)
# import Server
# import App.Db
# import App.Shop
#
serve : Unit ->{Scope s, Server.Server, App.Db.Db} (ServerRequest ->{Async} ServerResponse)^{s}
let serve () = Server.handler [server App.Shop.place]
```

Подключите обработчик к `Http.Router` как POST на `Server.path`:

```flick
# import Http.ServerRequest exposing (ServerRequest)
# import Http.ServerResponse exposing (ServerResponse)
# import Http.Router
# import Http.Method
# import Server
#
# route : (ServerRequest ->{} ServerResponse) -> Http.Router.Route none none
let route = Http.Router.route (Some Http.Method.POST) Server.path _
```

## Что идёт по сети

Параметр (или кортеж из нескольких), результат и каждая ошибка передаются
как JSON, поэтому у каждого
есть свидетель Schema: запись или кортеж таких типов, `List`, `Option`,
тип с `deriving Schema` (и алиас типа тоже). Тип без свидетеля —
`FLICK-D001` на функции; остальную форму плагин проверяет при объявлении
функции (`std/E010`): стрелки до последней чистые,
каждый параметр назван, без переменных типа, ошибки перечислены.

## Публичный endpoint

Каждый `server fn` — публичный endpoint: его может вызвать с любым
параметром любой, у кого есть сетевой доступ к серверу, а не только страницы
программы. `flick doc` помечает каждую такую функцию.

## Кто вызывает

Функция, у которой среди ошибок есть `Server.Unauthorized`, защищена: её
реализация — `Server.Guarded`, и `Server.handler` принимает её только
через `Server.authenticated`. Тот на каждом вызове проверяет заголовки и
передаёт функции сервис, который сделала проверка; если проверка падает с
`Server.Unauthorized`, вызов получает эту ошибку, а тело не выполняется.
Защищённая функция без `Server.authenticated` или `Server.authenticated`
над функцией без `Server.Unauthorized` в ошибках — это `FLICK-E011`.

```flick
# import Http.ServerRequest exposing (ServerRequest)
# import Http.ServerResponse exposing (ServerResponse)
# import Server
# import Http.Headers
#
service Session =
  user : Unit ->{} String

whoami : Unit ->{Server.Server, Session; Server.Unauthorized} String
server fn whoami () = Session.user ()

check : Http.Headers.Headers ->{; Server.Unauthorized} Session.Impl
let check headers =
  match Http.Headers.get "cookie" headers with
  | Some cookie -> { user = fun () -> cookie }
  | None -> Fail.fail Server.Unauthorized

# open_door : Unit ->{Server.Server} String
# server fn open_door () = "open"
#
# let example = task {
#   scope s {
# functions : (ServerRequest ->{Async} ServerResponse)^{s}
let functions =
  Server.handler (Server.authenticated Session check [server whoami] ++ [server open_door])
# ()
#   }
# }
```

Вызывающий обрабатывает `Server.Unauthorized` как любую объявленную
ошибку. У каждого вызова своя сессия, одновременные вызовы не видят чужих.
Вызов в памяти при рендере страницы несёт заголовки запроса страницы,
включая cookie. Передать защищённую функцию в `Server.handler` напрямую —
ошибка типов, как и функцию, которой нужен `Session`, но без
`Server.Unauthorized`, под `authenticated`: сессию тогда пришлось бы давать
тому, кто её обслуживает.

## На Go-target

Серверный вход, собранный с `[build] target = "go"` (или `--target go`), обслуживает `server fn` так
же, как собранный для js-target: `Server.handler` отвечает на те же
POST-запросы к `Server.path`, вызовы в его процессе идут в памяти, а
остальные его вызовы уходят на origin `Server.with_origin`. Поэтому Go-бэкенд
обслуживает фронтенд, собранный для js-target из тех же модулей:
соберите клиентский вход для js, а серверный — для go, каждый со своим
`flick.toml`.

Ни один из серверов не добавляет CORS-заголовков: страница с того же
origin, что и функции, вызывает их как есть, а фронтенду с другого origin
нужен CORS-middleware на роутере `Server.handler` — на любом target.

## Сборка приложения Void

[Пример Void](https://github.com/bondiano/flick-lang/tree/main/examples/void)
запускает сервер на Node.js через адаптер Effect (ярус B). Для него нужны
компилятор Flick, пакеты и JS-бэкенд одной ревизии. [Готовая точка входа](https://github.com/bondiano/flick-lang/blob/main/examples/void/todos/Server.fl)
запускает приложение из шаблона `fullstack` на Void без изменений API
и кода браузера. Встроенный шаблон по-прежнему работает самостоятельно.
Публиковать Void для запуска примера не нужно.

[Плагин](https://github.com/bondiano/flick-lang/blob/main/packages/void-app/src/Void/App.fl)
хранит имя и `Layer inputs errors outputs`. Вызывайте `Layer.merge` там,
где приложению известны оба поставщика. Тогда Flick укажет на повторный
сервис (`FLICK-E004`) в месте вызова. Обобщённая обёртка может скрыть
совпадение. Если один слой зависит от другого, `Layer.provide_merge`
передаст ему зависимости и сохранит сервисы обоих слоёв.
Зависимости задаются рядами сервисов. Чтение имени плагина не выделяет
ресурсов и не читает конфигурацию.

[App.Main](https://github.com/bondiano/flick-lang/blob/main/examples/void/src/App/Main.fl)
соединяет платформу Node со слоем `Greeting`. Для каждого авторизованного
запроса проверка создаёт отдельный `Session`. Демонстрационный токен
читается на сервере и скрыт при выводе. В своём приложении замените
проверку токена поиском сессии. Некорректный порт вызывает ошибку до открытия
сокета. Обработчик RPC и слушающий сокет принадлежат одной области ресурсов.
При её закрытии сервер прекращает принимать запросы до освобождения обработчика.

| API | Владелец и порядок миграции |
| - | - |
| `Layer`, области ресурсов, эффекты, `Schema`, кодеки, типизированные URL, HTTP-клиент и SQL | Сохраните импорты Flick. Приложение передаёт рабочие или тестовые реализации сервисов. |
| `server fn`, `server f`, `deriving HttpApi` | Пакеты Void содержат генераторы. Доверенный плагин регистрирует их, а компилятор проверяет достижимость из клиента (`FLICK-E009`) и доступ к защищённым функциям (`FLICK-E011`). |
| `@lang wire_codec`, `path_params`, `server`, `server_function`, `server_guarded` | Первые две роли принадлежат `void-http`, остальные три принадлежат `void-rpc`. Копирование ролей или привязок `flick:` в обычную зависимость приводит к `FLICK-R016`. |
| `Http.Router`, `Http.Server`, `HttpApi`, `Server`, `Rpc`, `Config` | Объявите `void-http` и `void-rpc`. Для запуска добавьте исходный пакет `void-app`. Используйте `Void.Node.serve` для RPC и HTTP на одном порту или `Void.Server.run` для готового обработчика. |
| `Runner.Browser`, `Runner.Cloudflare` | Объявите `void-browser` для браузера и `void-http` для Worker. Каждый запрос Worker получает свои привязки `Env`. |
| DOM, SSR, гидратация, клиентский роутер и формы | Хосты и состояние интерфейса принадлежат [flick-ui](https://github.com/bondiano/flick-ui). Существующие приложения на `ui` перейдут [одновременно](https://github.com/bondiano/flick-ui/issues/14). В снимок для браузера включайте только публичные данные модели. |

Из корня репозитория запустите `just fullstack-starter`. Команда проверяет
упакованный сервер и новый браузерный проект. Тест сервера загружает
тестовый пакет по тегу Git, удаляет исходный репозиторий и начальный набор
пакетов, устанавливает зависимости по lock-файлу без сети и собирает проект.
Он проверяет ошибку запуска, готовность, неизвестный маршрут, одновременные
вызовы с доступом и без него, а также однократное освобождение ресурсов.
Браузерный тест устанавливает локальные npm-архивы. Он запускает приложение
с обоими вариантами сервера через Vite и Chromium, проверяет горячее
обновление и отсутствие серверной реализации в загруженных скриптах
и в сборке для публикации. Проверка Worker вызывает `fetch` локально с
разными окружениями у одновременных запросов.

[Conduit](https://github.com/bondiano/flick-lang/tree/main/examples/conduit)
использует `Void.Server.run` с PostgreSQL. Приложение выполняет миграции,
собирает слои базы данных, подписи и файловой системы и передаёт серверу
маршруты API и статических файлов. Команда `just conduit-realworld` запускает
тесты Hurl и Playwright на Go и на Node.js с Effect. Она проверяет отмену
заблокированного запроса и освобождение соединений после остановки.
Переход на собственный рантайм Flick ведётся в [#488](https://github.com/bondiano/flick-lang/issues/488).
