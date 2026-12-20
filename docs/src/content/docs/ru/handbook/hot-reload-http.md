---
title: Горячая перезагрузка HTTP-сервера на ВМ
description: Подключение REPL к живому HTTP-серверу на ВМ, горячая замена обработчиков поверх keep-alive соединений, атомарная миграция состояния Ref и перезапуск из тёплого образа .fvm.
source_hash: "4abee2b649d38568"
---

ВМ Flick запускает нативные HTTP-серверы через `Http.Server.serve` и принимает
подключения аутентифицированного REPL в безопасных точках, не останавливая
трафик. В подключённой сессии можно заменять функции-обработчики на месте
поверх открытых соединений HTTP/1.1 keep-alive, атомарно мигрировать живые
ячейки состояния `Ref` чистыми функциями `Old -> New` и сохранять тёплые снимки
`.fvm`, которые затем запускаются напрямую на любом уровне исполнения ВМ.

В этой главе шаг за шагом разобран проект
[`examples/http-hot-reload`](https://github.com/bondiano/flick-lang/tree/main/examples/http-hot-reload).
Тест `flick/tests/cli/vm_http_hot_reload_guide/mod.rs` автоматически проверяет
каждую команду и каждый вывод ниже на реальном CLI `flick` и живых TCP-сокетах.

Для примеров ниже нужно уже уметь
[запускать проект Flick](../../start/getting-started/) и работать с
[REPL](../../reference/repl/). Об устройстве слушателя и рабочих потоков см.
раздел [HTTP-серверы на ВМ](../../reference/backends/#http-серверы-на-вм).

## Пример сервера

Модуль `examples/http-hot-reload/src/App/Main.fl` определяет небольшой JSON API
с записью `State`, чистыми вспомогательными функциями и функцией верхнего
уровня `handle`, которая передаётся напрямую в `Http.Server.serve`:

```flick
import Http.ServerRequest exposing (ServerRequest)
import Http.ServerResponse exposing (ServerResponse)
import Http.Method
import Host
import Platform
import Http.Server
import Effect
import Http.ServerError
import App

type alias State = { visits : Int }

initial_state : State
let initial_state = { visits = 0 }

json_ok : String -> ServerResponse
let json_ok body =
  Http.ServerResponse.text body {
    ...Http.ServerResponse.defaults
    contentType = Some "application/json"
  }

json_not_found : Unit -> ServerResponse
let json_not_found () =
  Http.ServerResponse.text "{\"error\":\"not found\"}" {
    ...Http.ServerResponse.defaults
    status = Some 404
    contentType = Some "application/json"
  }

render_stats : State -> String
let render_stats s = "{\"visits\":" ++ show s.visits ++ ",\"version\":\"v1\"}"

handle : ServerRequest ->{Prelude.State} ServerResponse
let handle request =
  match (Http.ServerRequest.method request, Http.ServerRequest.url request) with
  | (Http.Method.GET, "/stats") -> json_ok (render_stats initial_state)
  | _ -> json_not_found ()

main : Unit ->{Prelude.State, Host.Environment, Host.Console, Async; AppError} Unit
let main () =
  let port = Option.with_default 3000 (Option.bind String.to_number (Platform.env "PORT"))
  provide Http.Server.layer_services {
    try
      scope {
        let server =
          Http.Server.serve
            { host = "127.0.0.1"; port = port; gracefulShutdownTimeout = None }
            handle
        Platform.stdout_line
          ("listening on " ++ Http.Server.format_address (Http.Server.address server))
        Effect.never ()
      }
    with
    | Http.ServerError.ServeError _ -> App.fail ("cannot listen on port " ++ show port)
  }
```

Две особенности делают эту структуру готовой к живым обновлениям:

- Глобальная функция верхнего уровня `handle` передаётся напрямую в
  `Http.Server.serve`, поэтому при замене `handle` команда `:redef` может
  перепривязать активный слот колбэка слушателя.
- Инициализация модулей во Flick формально чиста (`FLICK-E001`), поэтому
  модули `.fl` хранят чистые начальные данные вроде `initial_state`, а живые
  изменяемые ячейки `Ref` создаются во время выполнения: внутри `main` либо
  через `let!` в живой сессии (для интерактивной инспекции, миграции и тёплых
  снимков `.fvm`).

## 1. Запустите сервер с `--attach`

Откройте Терминал 1 в `examples/http-hot-reload` и запустите сервер на ВМ с
включённым сокетом подключения REPL:

```sh
cd examples/http-hot-reload
flick run --target vm --attach
```

Передайте `PORT=0`, чтобы ОС выбрала свободный порт, или укажите явный путь к
сокету, например `--attach /tmp/http-hot-reload.sock`. Сервер печатает адрес
подключения в `stderr`, а HTTP-адрес — в `stdout`:

```text
[flick-attach] listening on unix:///run/user/1000/flick/attach-12345.sock
listening on http://127.0.0.1:3000
```

В Терминале 3 убедитесь, что обработчик v1 отвечает по HTTP/1.1:

```sh
curl -s http://127.0.0.1:3000/stats
```

```text
{"visits":0,"version":"v1"}
```

## 2. Подключите REPL и осмотрите живые определения

В Терминале 2 подключитесь к работающему серверу (или укажите
`--attach <путь-к-сокету>`, если запущено несколько процессов ВМ с attach):

```sh
flick repl --attach
```

Проверьте загруженные типы, значения и экспорты модуля, не прерывая работу
HTTP-слушателя:

```text
flick> :t initial_state
{ visits : Int }
flick> :t handle
ServerRequest ->{State} ServerResponse
flick> initial_state
{ visits = 0 } : { visits : Int }
flick> :browse
Modules (17): App, App.Main, Effect.Core, Exit, Failure, Host, Http.Etag, Http.Platform, Http.Server, Http.ServerRequest, Http.ServerResponse, Instances, Layer, Option, Platform, Scope, String
Globals in App.Main:
  handle : ServerRequest ->{State} ServerResponse
  initial_state : { visits : Int }
  json_not_found : Unit -> ServerResponse
  json_ok : String -> ServerResponse
  main : Unit ->{Console, Environment, Async; AppError} Unit
  render_stats : { visits : Int } -> String
```

Клиент REPL компилирует каждый запрос локально по интерфейсам, полученным от
процесса по протоколу `flick-attach/0.1`, и исполняет выражения в безопасных
точках ВМ.

## 3. Добавьте живое состояние `Ref` и замените `handle` поверх keep-alive

Оставаясь в той же сессии `flick repl --attach` в Терминале 2, выделите в куче
работающего сервера постоянную ячейку `Ref State` через `let!`, осмотрите её и
замените `App.Main.handle` на версию с маршрутами `GET /health`, `POST /visit`
и `GET /stats`. Ячейка — это `Ref` из `std`, а новый `handle` обращается к
`Http.Method`, поэтому сессия сначала импортирует оба модуля:

```text
flick> import Ref
flick> let! state = Ref.make initial_state
state = ref { visits = 0 } : Ref { visits : Int }
flick> :t state
Ref { visits : Int }
flick> Ref.get state
{ visits = 0 } : { visits : Int }
flick> format_v2 : State -> String
.. let format_v2 s = "{\"visits\":" ++ show s.visits ++ ",\"version\":\"v2\"}"
flick> import Http.Method
flick> :redef handle : Http.ServerRequest.ServerRequest ->{Prelude.State} Http.ServerResponse.ServerResponse
.. let handle request = match (Http.ServerRequest.method request, Http.ServerRequest.url request) with | (Http.Method.GET, "/health") -> json_ok "{\"status\":\"ok\"}" | (Http.Method.POST, "/visit") -> json_ok (format_v2 (Ref.update_and_get state ({ ..._1; visits = _1.visits + 1 }))) | (Http.Method.GET, "/stats") -> json_ok (format_v2 (Ref.get state)) | _ -> json_not_found ()
redefined handle : ServerRequest ->{State} ServerResponse (0 cells migrated; 0 dependents re-linked)
```

Функция `App.Main.handle` сохраняет точную сигнатуру
`ServerRequest ->{State} ServerResponse`, а замыкание обновления использует spread
записи `({ ..._1; visits = _1.visits + 1 })`, поэтому дополнительные поля,
появившиеся при последующей миграции, не теряются.

В Терминале 3 отправьте серию запросов по одному постоянному соединению
HTTP/1.1 keep-alive (один вызов `curl` переиспользует тот же TCP-сокет):

```sh
curl -s http://127.0.0.1:3000/stats \
  --next -s -X POST http://127.0.0.1:3000/visit \
  --next -s -X POST http://127.0.0.1:3000/visit \
  --next -s http://127.0.0.1:3000/health
```

```text
{"visits":0,"version":"v2"}
{"visits":1,"version":"v2"}
{"visits":2,"version":"v2"}
{"status":"ok"}
```

Открытое TCP-соединение не разрывается, а `Ref.get state` в Терминале 2 сразу
показывает живые изменения.

## 4. Атомарно мигрируйте тип записи `State`

Перед изменением `State` проверьте, как ВМ защищает живой трафик от ошибочных
обновлений:

1. **Несовместимая замена `:redef` отклоняется**, прежде чем что-либо изменится в процессе:

```text
flick> :redef handle : Int -> Int
.. let handle n = n + 1
refused `:redef` for `handle` (defined in `App.Main`):
  old type: ServerRequest ->{State} ServerResponse
  new type: Int -> Int
  reason: type mismatch between `Int -> Int` and `ServerRequest ->{State} ServerResponse` (Types(Con { module: "Http.ServerRequest", name: "ServerRequest" }, Con { module: "Prelude", name: "Int" }))
hint: enter a plain declaration without `:redef` to shadow `handle`, or supply a migration (`:redef ... with <Old -> New>` / `:migrate <cell> <fn>`).
```

2. **Сбойная миграция откатывается атомарно** без утечек кучи, оставляя `state`
   без изменений:

```text
flick> :redef type alias State = { visits : Int; label : String } with fun _ -> todo
migration failed and rolled back atomically (session unchanged): migration for `Repl.P2.state` failed (rolled back): Repl.Redef6:27: `todo` reached
```

Теперь обновите `State` чистой функцией миграции `Old -> New`, которая
сохраняет `visits` и добавляет поле `label = "warm"`, а затем обновите `handle`,
чтобы он отдавал `label` в JSON-ответах:

```text
flick> :redef type alias State = { visits : Int; label : String } with ({ visits = _.visits; label = "warm" })
redefined type State (1 cell migrated)
flick> Ref.get state
{ label = "warm", visits = 2 } : { label : String; visits : Int }
flick> format_v3 : State -> String
.. let format_v3 s = "{\"visits\":" ++ show s.visits ++ ",\"label\":\"" ++ s.label ++ "\",\"version\":\"v3\"}"
flick> :redef handle : Http.ServerRequest.ServerRequest ->{Prelude.State} Http.ServerResponse.ServerResponse
.. let handle request = match (Http.ServerRequest.method request, Http.ServerRequest.url request) with | (Http.Method.GET, "/health") -> json_ok "{\"status\":\"ok\"}" | (Http.Method.POST, "/visit") -> json_ok (format_v3 (Ref.update_and_get state ({ ..._1; visits = _1.visits + 1 }))) | (Http.Method.GET, "/stats") -> json_ok (format_v3 (Ref.get state)) | _ -> json_not_found ()
redefined handle : ServerRequest ->{State} ServerResponse (0 cells migrated; 0 dependents re-linked)
```

Чтобы мигрировать одну ячейку, используйте `:migrate <cell> <fn>`: команда
запускает тот же чистый атомарный конвейер для одной привязки. Новая форма
записи и функция миграции на обычном Flick выглядят так:

```flick
type alias OldState = { visits : Int }
type alias NewState = { visits : Int; label : String }

migrate_state : OldState -> NewState
let migrate_state s = { visits = s.visits; label = "warm" }
```

В Терминале 3 снова обратитесь к серверу по открытому соединению:

```sh
curl -s http://127.0.0.1:3000/stats \
  --next -s -X POST http://127.0.0.1:3000/visit
```

```text
{"visits":2,"label":"warm","version":"v3"}
{"visits":3,"label":"warm","version":"v3"}
```

Живой счётчик посещений (`2`) пережил смену раскладки записи без потерь и
корректно увеличился до `3`.

## 5. Сохраните тёплый образ `.fvm` и перезапустите сервер напрямую

В той же подключённой сессии REPL в Терминале 2 сохраните код работающей ВМ,
заменённый `handle` и мигрированную кучу `Ref State` в образ `.fvm`:

```text
flick> :image save server-state.fvm
saved VM image to server-state.fvm (150694 bytes, 26 modules, 81 initialized globals); skipped host resources (not serialized; reopen on restart): http://127.0.0.1:3000 (Http.Server.listener)
flick> :quit
```

Остановите работающий сервер в Терминале 1 через `Ctrl-C` (или `SIGTERM`). В
его журнал `stderr` попадают только события подключения и имена заменённых
символов, но никогда не записываются токены или значения времени выполнения:

```text
[flick-attach] listening on unix:///run/user/1000/flick/attach-12345.sock
[flick-attach] client connected (unix)
[flick-attach] hot swap committed: App.Main.handle
[flick-attach] hot swap committed: Repl.P2.state
[flick-attach] hot swap committed: App.Main.handle
[flick-attach] client disconnected (unix)
```

Перезапустите сервер напрямую из `server-state.fvm` через `flick run --target vm`
или автономный рантайм `flick-vm run`. Подойдёт уровень ВМ по умолчанию (Движок
с нативным кодом на нативных хостах), а также `--native off` или
`--vm-tier reference`: для тёплых образов переключаться на `--vm-tier reference`
не нужно. Команда `:image load` в подключённом REPL намеренно отключена, чтобы
при перезапуске процесс чисто переоткрывал ресурсы хоста:

```sh
flick run --target vm server-state.fvm
```

```text
listening on http://127.0.0.1:3000
```

Убедитесь, что вновь открытый TCP-слушатель сразу отдаёт мигрированное
состояние и заменённый обработчик v3:

```sh
curl -s http://127.0.0.1:3000/stats \
  --next -s -X POST http://127.0.0.1:3000/visit \
  --next -s http://127.0.0.1:3000/health
```

```text
{"visits":3,"label":"warm","version":"v3"}
{"visits":4,"label":"warm","version":"v3"}
{"status":"ok"}
```

## Как живые обновления сохраняют безопасность

### Выполняющиеся запросы, двухверсионные кадры и перепривязка keep-alive

- **Двухверсионный код и хранилище**: горячая замена фиксируется только в
  безопасной точке ВМ. Активные кадры стека, припаркованные файберы,
  приостановленные продолжения и замыкания, захваченные до замены, сохраняют
  прежний `CodeId` (`v_old`) и завершаются без сбоев. Последующие обращения к
  глобалу `App.Main.handle` переходят к `v_new`. При миграции `Ref` ВМ выделяет
  новую версионированную ячейку `Cell` для `New`, оставляя прежнюю ячейку
  нетронутой для любого выполняющегося кадра, который уже прочитал старый
  дескриптор `Ref`.
- **Десертификация рабочих потоков**: при старте ВМ может сертифицировать
  чистые обработчики для приватных рабочих ВМ. При фиксации любой замены
  `relink_http_handlers` вызывает `decertify()` для каждого живого слушателя,
  чтобы рабочие потоки передавали последующие запросы обратно на ВМ-владелец,
  где находятся обновлённый байткод и общее состояние `Ref`.
- **Перепривязка keep-alive**: поскольку `Http.Server.serve options handle`
  хранит замыкание обработчика в записи слушателя, `relink_http_handlers`
  обновляет этот слот при каждой замене `App.Main.handle`. Открытые
  TCP-соединения HTTP/1.1 keep-alive остаются живыми и выполняют новый
  обработчик на следующем же запросе.

### Почему ресурсы хоста не сериализуются в образы `.fvm`

Дескрипторы операционной системы (TCP-слушатели `Http.Server.listener`,
принятые клиентские сокеты, открытые файловые дескрипторы и дочерние процессы)
принадлежат таблице ядра живого процесса, поэтому их нельзя осмысленно
сохранить в переносимом файле образа.

- Команда `:image save` сохраняет все загруженные модули, заменённый
  байткод/IR, чистые глобалы, замыкания и живые ячейки `Ref`, при этом
  пропускает активные ресурсы хоста и явно перечисляет их в сводке.
- Тёплые образы `.fvm` запускаются напрямую на Эталоне и на Движке, с нативным
  кодом и без него. При таком запуске ВМ отключает статическое сворачивание
  замкнутых словарей для предзагруженных глобалов и удерживает тёплые
  HTTP-колбэки на ВМ-владельце, чтобы они всегда видели мигрированное состояние.
- При запуске `flick run --target vm server-state.fvm` ВМ восстанавливает
  сохранённую кучу и глобалы, затем входит в `App.Main.main`, который вызывает
  `Http.Server.serve` и открывает новый TCP-слушатель с восстановленным
  заменённым `handle` и мигрированными ячейками `Ref`.

### Безопасность, возможности и изоляция `--attach`

- **Выключено по умолчанию**: `flick run --target vm` никогда не открывает сокет
  подключения, если флаг `--attach` не указан явно — как в отладочном, так и в
  релизном профиле (а автономный `flick-vm run` и исполняемые файлы `--exe`
  вообще не содержат слушателя attach).
- **Аутентификация**:
  - Unix-сокеты (по умолчанию) создаются с правами `0600` в каталоге только для
    владельца и проверяют UID клиента через ядро при каждом подключении.
  - TCP-слушатели (`--attach 127.0.0.1:9000`) требуют явного адреса и
    генерируют 256-битный случайный токен в файле `0600`
    (`--attach-token-file <path>`), проверяемый за постоянное время до обработки
    любого запроса.
  - Одновременно разрешена только одна сессия attach; параллельные подключения
    отклоняются.
- **Возможности и ограниченное исполнение**: каждый запрос `eval` и `hotSwap`
  проходит проверку бюджетов глубины/размера CBOR, валидацию IR памяти, проверку
  возможностей песочницы (`net`, `env`, `fs`, `process`, `clock`, `random`,
  `ffi`, `plugins`, `graphics`, `window`, `input`) и верификацию регистрового байткода Движка до исполнения в
  безопасной точке ВМ. Этому примеру требуются `net` (для `Http.Server.serve`) и
  `env` (для `Platform.env "PORT"`); запрет любой из них при автономном запуске
  (например, `flick-vm run --deny net server-state.fvm`) отклоняет образ до
  открытия сокета. Вычисления attach выполняются с конечным лимитом `fuel`
  (`5 000 000` шагов по умолчанию), а нажатие `Ctrl-C` в подключённом REPL
  отправляет `interrupt` и отменяет только задачу attach, но не останавливает
  сам сервер.
- **Журналы без секретов**: журнал сервера фиксирует подключения, отказы и
  имена заменённых привязок и никогда не записывает токены аутентификации или
  значения времени выполнения.

Полную спецификацию уровней исполнения ВМ, формата образов `.fvm`, протокола
attach, песочницы и встраивания см. в [справочнике виртуальной машины](../../reference/vm/).
