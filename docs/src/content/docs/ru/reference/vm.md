---
title: "Виртуальная машина"
source_hash: "ed31e7de9ce3ce59"
---

Встроенный таргет `flick/vm` (`--target vm`) компилирует программы на Flick в IR владения с подсчётом ссылок (`flick-ir/src/memory/`) и исполняет их внутри процесса на `flick-vm` без Node.js и Go. Одна и та же среда выполнения ВМ обслуживает нативный CLI, автономные образы `.fvm`, самодостаточные исполняемые файлы Quickbin (`--exe`), интерактивные сессии REPL и `--attach` с горячей заменой, встраивание в приложения на Rust и C99, а также браузерные и Node.js-хосты на `wasm32` (`flick-vm-wasm`).

Интерактивные команды и отладчик описаны в [Справочнике REPL](../repl/), потоковая модель и таймауты HTTP-слушателя — в разделе [HTTP-серверы на ВМ](../backends/#http-серверы-на-вм), таблица ABI значений `flick.c-ffi@0.1.0` — в [VM-target (FFI)](../ffi/#vm-target), разработка плагинов ВМ — в [Плагинах VM](../plugins/#плагины-vm), а формальная спецификация уровней исполнения, сессий, горячей замены и образов — в [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md).

## Таргет, CLI и Cargo-фичи

Таргет ВМ выбирается через `--target vm`, `[build] target = "vm"` или `[build] environment = "vm/native"`.

### Команды CLI

| Команда | Поведение на `--target vm` |
| - | - |
| `flick run --target vm [--runtime <name>] [entry\|file.fl\|app.fvm] [--vm-tier <tier>] [--native on\|off] [--attach [addr]] [--attach-token-file <path>] [-- args…]` | Запускает вход проекта, отдельный файл `.fl` или образ `.fvm` внутри процесса. По умолчанию использует Движок, с нативным кодом в сборках с `native-regions` (иначе только интерпретацию). Флаг `--attach` открывает аутентифицированный слушатель `flick-attach/0.1` (выключен по умолчанию). При запуске исходников в `dev` связывает [плагины ВМ](#плагины-вм) из зависимостей. Флаги возможностей ограничивают права программы. |
| `flick test --target vm [--runtime <name>] [--vm-tier <tier>] [--native on\|off] [test flags]` | Исполняет тесты проекта (чистые, эффектные, с виртуальными часами и свойства на 100 выборок с фиксированным зерном) внутри процесса и проверяет отсутствие утечек слотов кучи и дескрипторов хоста после каждого набора. |
| `flick build --target vm [--runtime <name>] [--tier <tier>] [--native on\|off] [--exe] [sandbox flags]` | Записывает образы `.fvm` в `out-dir` (`--profile debug\|release`), а с флагом `--exe` упаковывает каждый вход приложения в самодостаточный исполняемый файл Quickbin `flick-<entry>` (`flick-<entry>.exe` на Windows). |
| `flick doctor --target vm` | Сообщает о доступности встроенной ВМ и уровне по умолчанию без проверки Node.js или Go. |
| `flick repl [--runtime <name>] [--vm-tier reference]` | Запускает интерактивную сессию на встроенной ВМ (на Эталоне, единственном уровне REPL) либо подключается к работающему процессу ВМ через `--attach [addr]`. |

`flick dev --target vm` и `flick inspect --emit output --target vm` не поддерживаются и завершаются с `FLICK-P012`.

### Закреплённые программы

`flick build --target vm --store <dir>` вдобавок закрепляет программу каждого входа в хранилище содержимого `<dir>` и печатает по строке `<entry> <root>` на вход. Корень из 72 шестнадцатеричных цифр называет манифест программы: снимок каждого загружаемого ею пакета, манифест каждого модуля в порядке инициализации и точку входа. Образ `.fvm` хранится рядом как результат сборки этого корня этой ВМ и этим профилем. Закрепить можно только проект с именем и версией в `[package]`; сборка с `--store` всегда компилирует, без кэша сборки.

`flick run --target vm --store <dir> --program <root>` запускает эту программу только из хранилища, что бы ни лежало в рабочей копии сейчас и даже после её удаления. Сначала проверяется всё замыкание корня: недостающий объект или объект другого вида — ошибка `FLICK-P012` с его адресом, и ничего не запускается. Для корня, закреплённого другой сборкой ВМ или другим профилем, образа под эту ВМ нет; соберите его снова с `--store`.

Сборка, прерванная падением процесса или отключением питания, оставляет промах, а не другую программу: следующая сборка с `--store` дописывает недостающее и удаляет промежуточные файлы, которые убитые сборки оставили больше часа назад.

Каждый объект при чтении сверяется со своим адресом. Запуск, нашедший повреждённый объект, переносит его в `cas/v1/quarantine` хранилища, где он неделю лежит для разбора, и завершается ошибкой `FLICK-P012` с местом объекта и причиной; следующая сборка с `--store` записывает его заново. В хранилище, куда процесс не может писать, повреждённый объект остаётся на месте, и каждый запуск завершается той же ошибкой.

Хранилище может также читать из удалённого. Задайте в `FLICK_STORE_REMOTE_POLICY` абсолютный путь к JSON-файлу оператора с полями `endpoint` (HTTPS или HTTP на 127.0.0.1), `namespace`, необязательным списком видов объектов `upload` (`interface`, `body`, `artifact`, `manifest`; по умолчанию пустым) и необязательным `token_env` — переменной с токеном Bearer. Сервер хранит объекты по адресам `<endpoint>/<namespace>/cas/v1/objects/…`, на тех же местах, что и локальное хранилище, поэтому чтение обслуживает любой сервер статических файлов поверх хранилища. Объект, которого нет локально, загружается, сверяется со своим адресом и только потом сохраняется локально; повреждённый, обрезанный или чужой ответ остаётся промахом, и `--timings` его перечисляет. Сборка с `--store` отправляет на сервер только виды из `upload`, предварительно спросив, есть ли они там. Без политики или с `--offline` ничего не отправляется. Сервер, не ответивший за пять секунд, в этом запуске больше не опрашивается, и сборка продолжается из локальных входов. Записи об образах остаются в локальном хранилище: узлу нужны эти записи, а объекты, которые они называют, он загрузит.

```json
{ "endpoint": "https://cache.example.com/flick", "namespace": "team",
  "upload": ["interface", "body", "artifact", "manifest"], "token_env": "FLICK_STORE_TOKEN" }
```

```sh
flick build --target vm --store ../pins      # main 01010f01…
flick run --target vm --store ../pins --program 01010f01…
```

Одна и та же правка всегда даёт один и тот же корень, а правка вне исходников (README) его сохраняет. Любая правка исходников, включая комментарии, изменённая зависимость или новая версия в `[package]` дают новый корень.

### Закреплённый код

Каждое значение, которое модуль точки входа определяет и экспортирует, тоже становится точкой входа программы, если у него есть замкнутый код: у него и у всего, что оно вызывает, есть канонические тела, и ничто из этого не доходит до примитивов хоста. Для каждого такого значения сборка печатает строку `<Module.value> <group>:<member>`: группа — 72 шестнадцатеричные цифры его рекурсивной группы кода, член — его номер в ней. `flick run --target vm --store <dir> --code <group>:<member> -- <args>` загружает этот код в новую ВМ только из хранилища, вызывает его с аргументами — литералами Flick (числа, `true`, `false`, строки, `()`, а также списки и кортежи из них) — и печатает результат тоже литералом.

Ничего не запускается, пока не разрешатся группа, программа, записанная вместе с её образом, и всё замыкание этой программы и пока образ не экспортирует значение с тем контрактом, который закрепляет программа. Недостающий объект, член-экземпляр, номер за концом группы или контракт другого образа — ошибка `FLICK-P071`. Недостающие объекты загружаются из удалённого хранилища, если оно задано; образу же доверяют только по собственной записи этого хранилища, сделанной этой ВМ и этим профилем, поэтому узел без записи не запустит код, пока не закрепит его сам. Правка значения или того, что оно вызывает, даёт новую ссылку, а старая продолжает запускать старый код. `--code` работает на уровне Reference; параметры возможностей `run` относятся только к значению, а не к `main` программы.

```sh
flick build --target vm --store ../pins      # Main.answer 01010501…:0
flick run --target vm --store ../pins --code 01010501…:0 -- 41
```

### Выбор рантайма

Флаг `--runtime` имеет приоритет над `runtime` в секции `[target.vm]` файла `flick.toml`. По умолчанию выбран `dev`. От рантайма зависит, какие сервисы и способы ускорения доступны. Профиль сборки, уровень исполнения и разрешения песочницы задаются отдельно.

| Рантайм | Фича Cargo | Сервисы |
| - | - | - |
| `server` | `dist-server` | HTTP-сервер с рабочими потоками. Дисплей не требуется. |
| `client` | `dist-client` | Графика, окна, ввод и исходящие сетевые запросы. Без HTTP-сервера. |
| `mobile` | `dist-mobile` | Встраиваемая ВМ для iOS и Android. Приложение рисует кадры и принимает касания. |
| `dev` | `dist-dev` | Сервисы сервера и клиента. В CLI доступны REPL, отладчик, горячая замена и подключение по явному запросу. |

Во всех четырёх сборках есть Эталон и Движок. В `server`, `client` и `dev` также доступны нативные регионы и C FFI. SQLite подключается отдельно. При отсутствии SQLite открытие базы возвращает `Unavailable`. Встроенная ВМ в CLI поддерживает пакетные плагины при запуске исходников в `dev`. Обычные отдельные сборки не включают `vm-plugins`, а образ не содержит компонентов пакета. Выбор рантайма не добавляет связывание плагинов в тесты, REPL или attach.

Исходящие запросы `Http.FetchClient` используют существующий мост к Node.js 24 и его файлы из репозитория. Для такого образа используйте `flick-vm run --tier reference app.fvm` без ограничений песочницы. Движок не переключается на Эталон при явном выборе уровня. Для автономного Quickbin нужна программа без зависимостей от моста. Чистым приложениям и нативному HTTP-серверу Node.js не нужен.

Встроенная ВМ ограничивает доступные сервисы выбранным набором и при загрузке образов, вычислении фраз REPL и горячей замене. Разрешение `net` не добавит клиенту HTTP-сервер. На сервере запрет `net` в песочнице по-прежнему действует. Ошибка открытия устройства возникает отдельно, когда сервис уже доступен.

Собирайте каждый вариант отдельной командой Cargo с одной фичей `dist-*`. Перед следующей сборкой скопируйте `flick-vm` в каталог нужного варианта. Смешанные наборы фич могут дать сборку `custom`. Команда `just vm-runtime-matrix` проверяет все четыре варианта на машине сборки. Флаг `--runtime-info` выводит JSON версии 1 с платформой, версией формата образов, ABI хоста, хешами совместимости, сервисами и режимами исполнения. Команда не запускает приложение и не проверяет наличие устройств или разрешений.

```sh
cargo build -p flick-vm --bin flick-vm --no-default-features --features dist-client
target/debug/flick-vm --runtime-info
flick run --target vm --runtime client
FLICK_VM_BIN="$PWD/target/debug/flick-vm" flick build --target vm --runtime client --exe
```

### Релизные архивы и установка

Каждый релиз компилятора публикует отдельные автономные архивы ВМ для всех поддерживаемых серверных и десктопных таргетов (`x86_64` и `aarch64` на Linux, macOS и Windows; `.tar.gz` в Unix, `.zip` в Windows), каждый с контрольной суммой `.sha256`, файлом `manifest.json` и (при нативной сборке на хосте) `runtime-info.json`:

| Архив | Вариант | Содержимое и назначение |
| - | - | - |
| `flick-<target>.{tar.gz,zip}` | `dev` + CLI | `flick`, совместимый соседний `flick-vm` (`dev`), `runtimes/dev/flick-vm[.exe]` и пакеты `seed/`. |
| `flick-vm-server-<target>.{tar.gz,zip}` | `server` | Серверный `flick-vm` без дисплея (`dist-server`: HTTP-сервер, нативный хост, FFI и нативные регионы; ноль крейтов `wgpu`/`winit` и оконных библиотек). |
| `flick-vm-client-<target>.{tar.gz,zip}` | `client` | Клиентский `flick-vm` (`dist-client`: графика, окна и ввод на `wgpu` + `winit`, нативный хост, FFI и нативные регионы; без HTTP-сервера). |
| `flick-vm-dev-<target>.{tar.gz,zip}` | `dev` | Полный `flick-vm` для разработки (`dist-dev`: сервисы сервера и клиента вместе). |
| `flick-vm-<target>.{tar.gz,zip}` | `dev` (совместимый псевдоним) | Побайтно идентичная копия `flick-vm-dev-<target>` для существующих установщиков и скриптов. |

Устанавливайте несколько вариантов рядом по пути `<каталог-установки>/runtimes/<имя>/flick-vm[.exe]`, чтобы команда `flick build --target vm --runtime server|client|dev --exe` сама находила нужный рантайм без переменной `FLICK_VM_BIN`:

- **GitHub Action (`bondiano/flick-lang`):** укажите `vm-runtimes: server,client` (архив CLI уже включает `runtimes/dev/`).
- **Установщик `install.sh`:** задайте `FLICK_VM_RUNTIMES=server,client` при обычной установке или `FLICK_VM_ONLY=server` (либо `client`/`dev`), чтобы поставить только автономную ВМ.
- **Локальная сборка и проверка архивов:** выполните `just vm-release-verify` (вызывает `tools/release/vm-archives.mjs` и `tools/release/vm-archives-verify.mjs`) — команда собирает все архивы локально без публикации, распаковывает их в чистый каталог и проверяет контрольные суммы, допуск и отказ сервисов, перенесённые Quickbin, граф обычных зависимостей и аудит `wasm32`. В отчёте проверки строго разделяются **записывающий хост** (`SimGpu`), **программный адаптер** (рендеринг вне экрана под `FLICK_TEST_GPU=1` с Lavapipe/WARP) и **реальный вывод на экран** (интерактивная графическая сессия ОС).

Ограничения таргетов: `mobile` (`dist-mobile`) поставляется как статическая библиотека `flick-vm-c`, а не автономный архив; браузерный `wasm32` использует `flick-vm-wasm`; SQLite остаётся опциональной сборкой из исходников (`--features sqlite`).

### Встраивание в приложения для iOS и Android

Игра [Starloom](https://github.com/bondiano/flick-lang/tree/main/examples/vm-mobile) целиком написана на Flick. Звёзды можно соединять одним движением или нажимать на них по очереди. Один модуль экспортирует `viewport`, `init`, `update` и `view`. ВМ хранит модель и вызывает `view`, чтобы получить список команд рисования из `Vm.Canvas`. Приложения для iOS и Android рисуют сохранённый кадр средствами платформы.

[Мобильный хост](https://github.com/bondiano/flick-lang/tree/main/vm/mobile) распознаёт жесты одного пальца и передаёт в `update` события из `Vm.Touch` в координатах игрового поля. Одиночное нажатие даёт `Tap x y`. При движении сначала приходит `DragStart x y` с координатами начального касания, затем `DragMove x y`. Жест завершается событием `DragEnd x y` или `DragCancel`. Координаты отпускания могут отличаться от последней точки движения. Чтобы не пропускать объекты при быстром жесте, проверяйте весь отрезок между соседними точками.

Команда `just vm-mobile test` из корня репозитория проверяет все четыре уровня и хост без мобильных SDK. Установите инструменты для обеих платформ и запустите `just vm-mobile both`. В `target/mobile/starloom/` появятся приложение для симулятора iOS и APK для Android на ARM64. Сборка проверит, что в обоих пакетах лежит один и тот же `main.fvm`. Для другой библиотеки на Flick укажите путь к проекту и имя приложения, например `just vm-mobile both vm/mobile/tests/probe Counter`.

Чтобы встроить Flick в своё приложение, один раз соберите образ и отдельно соберите библиотеку с C API для каждой нужной платформы. Сначала установите соответствующие таргеты Rust и настройте Xcode или Android NDK. Для физического iPhone укажите `aarch64-apple-ios`.

```sh
flick build --project examples/vm-mobile --target vm --runtime mobile --out-dir target/vm-mobile/image
cargo rustc --locked -p flick-vm-c --lib --features dist-mobile --target aarch64-apple-ios-sim --crate-type staticlib
cargo rustc --locked -p flick-vm-c --lib --features dist-mobile --target aarch64-linux-android --crate-type staticlib
```

Флаг `--runtime mobile` проверяет, достаточно ли образу сервисов мобильной ВМ. Движок интерпретирует байткод и отклоняет `--native on`. Эталон этот флаг игнорирует. Фича Cargo `dist-mobile` в крейте `flick-vm-c` включает `flick-vm/dist-mobile` с `record-shapes`. В сборку не входят нативный хост ОС, HTTP-сервер, мост к Node.js, плагины ВМ, динамический C FFI и JIT. API встраивания на C остаётся доступен. Окном и циклом обработки ввода управляет приложение, поэтому образы, которым нужны `Vm.Window`, `Vm.Graphics` или `Vm.Input`, не пройдут проверку сервисов.

### Параметры манифеста (`[target.vm]`)

Все флаги таргета ВМ задаются постоянно в секции `[target.vm]` файла `flick.toml` (флаги CLI переопределяют значения из манифеста; неизвестные или некорректные ключи и значения сообщают `FLICK-P058`):

```toml
schema-version = 1

[project]
kind = "app"
entry = "App.Main"

[build]
target = "vm"
environment = "vm/native"

[target.vm]
runtime = "dev"
tier = "engine"
native = true
exe = false
capabilities = "all"
allow-capability = []
deny-capability = []
# Optional Quickbin (`--exe`) resource caps:
# fuel = "100000"
# heap-bytes = "16777216"
# wall-time = "5s"
# max-stack-depth = "512"
```

| Ключ | Флаг CLI (`команда`) | Значения | По умолчанию |
| - | - | - | - |
| `runtime` | `--runtime` (`build`, `run`, `test`, `repl`) | `"server"`, `"client"`, `"mobile"`, `"dev"` | `"dev"` |
| `tier` | `--tier` (`build`, `run`, `test`), `--vm-tier` (`run`, `test`, `repl`) | `"reference"`, `"engine"` | `"engine"` (`"reference"` в `repl`) |
| `native` | `--native on\|off` (`build`, `run`, `test`) | логическое значение; только для Движка, Эталон его не учитывает | `false` в `mobile`, для остальных вариантов `true` с `native-regions` и `false` без неё |
| `exe` | `--exe` (`build`) | логическое значение | `false` |
| `capabilities` | `--capabilities` (`build`, `run`) | `"all"`, `"pure"`, `"untrusted"` | `"all"` |
| `allow-capability` | `--allow-capability` (`build`, `run`, повторяемый) | список из `fs`, `net`, `process`, `env`, `clock`, `random`, `ffi`, `plugins`, `graphics`, `window`, `input` | `[]` |
| `deny-capability` | `--deny-capability` (`build`, `run`, повторяемый) | список имён возможностей выше | `[]` |
| `fuel` | `--fuel` (`build`) | положительное целое строкой | без лимита |
| `heap-bytes` | `--heap-bytes` (`build`) | положительное целое строкой (байты) | без лимита |
| `wall-time` | `--wall-time` (`build`) | длительность строкой (`"500ms"`, `"5s"`, `"2m"` или мс) | без лимита |
| `max-stack-depth` | `--max-stack-depth` (`build`) | положительное целое строкой | без лимита |

### Ограничения окружения и `Vm.Host`

`flick/vm` публикует тег `vm` и встроенный хост `native` (`vm/native`, также оформленный в пакете [`packages/vm-host`](https://github.com/bondiano/flick-lang/tree/main/packages/vm-host)). Пакеты ограничиваются условием `[package] when = "vm"`, а отдельные модули — атрибутом `@when "vm"`. Модуль `Vm.Host` экспортирует нативные Rust-слои хоста (`live`, `console`, `clock`, `random`, `environment`, `arguments`, `process`, `file`, `file_system`):

```flick
@when "vm"
module App.VmMain exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line "ready"
```

### Нативные окна

Нативная ВМ поддерживает GPU-буферы, текстуры, шейдеры WGSL, группы привязок, конвейеры рендеринга, чистую запись команд проходов на Flick и нативные окна через [`Vm.Graphics`](../../api/vm.graphics/), [`Vm.Window`](../../api/vm.window/) и [`Vm.Input`](../../api/vm.input/) (`wgpu` 27 и `winit` 0.30). Полное руководство, матрица рантаймов и возможностей, правила времени жизни и запуск внеэкранных/Quickbin-сборок приведены в [Графике и окнах в ВМ](../vm-graphics/).

Запустите [пример с треугольником](https://github.com/bondiano/flick-lang/tree/main/examples/vm-triangle) или [пример с заливкой окна](https://github.com/bondiano/flick-lang/tree/main/examples/vm-window) в графическом сеансе (пробел меняет цвета, Escape или кнопка закрытия завершает работу):

```sh
flick run --project examples/vm-triangle --runtime client
```

Рантаймы `server` и `mobile` отклоняют графические программы до входа в `main` с `FLICK-P012`, таргеты JS/Go сообщают `FLICK-P064`, а хост WebAssembly не имеет нативных сервисов графики и окон. При встраивании в Rust вызовите `flick_vm::run_with_windows` в главном потоке.

### SQLite (`Vm.Sqlite`)

`Vm.Sqlite` из `packages/vm-host` даёт программе одно соединение с SQLite через сервис `Sqlite`. Ему нужен `flick` или `flick-vm`, собранный с Cargo-фичей `sqlite`: она компилирует SQLite из исходников и линкует его статически; официальные релизы её не включают. Без неё, на детерминированном хосте и на `wasm32` открытие базы завершается ошибкой с причиной `Unavailable` и сообщением, объясняющим почему. На таргетах JS и Go модуль ограничен `@when "vm"`, поэтому его использование даёт `FLICK-P064`.

- `memory`, `file path` и `layer config` открывают соединение, а конец их `provide` его закрывает. `config path` открывает базу на чтение и запись, создаёт недостающий файл и не задаёт таймаута; `":memory:"` — отдельная база в памяти.
- `query sql params` возвращает имена столбцов и строки одной инструкции, а `execute sql params` — сколько строк она вставила, изменила или удалила. Параметры позиционные (`?`, `?NNN`). Значения — `Null`, `Integer Int64`, `Real Float`, `Text String` и `Blob Bytes`, как их хранит SQLite. Инструкция подготавливается, выполняется и финализируется внутри вызова, так что ничего от неё не переживает вызов.
- `fetch query` и `apply query` выполняют проверенные запросы и инструкции `Sql.Query Sql.Sqlite r` в проекте с `[sql] dialect = "sqlite"`, декодируют каждую строку по выведенным типам результатов и сообщают о несоответствиях через `Sql.EncodeError` или `Sql.DecodeError` (см. [SQLite](../sql/#sqlite)).
- `transaction body` фиксируется, когда `body` завершается успешно, и откатывается, когда он падает или прерывается. Внутри другой транзакции это точка сохранения: её ошибка отменяет только её собственные записи. Инструкции, которые другие файберы выполняют на том же соединении, ждут конца транзакции.
- Ошибка — `SqliteError { reason, code, message }`: `reason` — это `Unavailable`, `AccessDenied`, `Interrupted`, `Busy`, `Constraint` или `Failed`, а `code` — расширенный код результата SQLite или `0`, если хост отказал до запуска SQLite.
- Файлу базы нужна возможность `fs`, и хост проверяет её до того, как SQLite что-либо откроет или создаст; базе в памяти не нужно ничего. Инструкция не может открыть другой файл: `ATTACH` файла, `VACUUM INTO`, прагмы `temp_store_directory` и `data_store_directory` и `load_extension` завершаются с `AccessDenied` раньше, чем SQLite коснётся файла. `ATTACH ':memory:'` и обычный `VACUUM` работают.
- Инструкции выполняются в потоке ВМ. Долгая инструкция останавливается, когда поднято прерывание хоста ВМ (`SIGINT` или `SIGTERM` под `flick run` и в Quickbin либо флаг встраивающего приложения) истёк `statement_timeout_ms` её `config` или исчерпан бюджет `wall_time` песочницы; после этого ВМ прерывает свой файбер или завершается, и открытая транзакция откатывается. `Fiber.interrupt` или `timeout` из другого файбера не останавливает уже выполняющуюся инструкцию и срабатывает, когда она вернётся. Соединение до 5 секунд ждёт блокировку, которую держит другое соединение, а затем завершается с `Busy`.

```flick
# import Bytes exposing (Bytes)
# type Value = Null | Integer Int64 | Real Float | Text String | Blob Bytes
# instance Show Value =
#   let show _ = "value"
# type alias Rows = { columns : List String; rows : List (List Value) }
# type alias Failure = { code : Int; message : String }
# type error SqliteError = SqliteError Failure
# service Sqlite =
#   run_query : String -> List Value ->{Async; SqliteError} Rows
#   run_execute : String -> List Value ->{Async; SqliteError} Int
# file : String -> Layer none {SqliteError} {Sqlite}
# let file _ = Layer.effect Sqlite (task { Fail.fail (SqliteError { code = 0; message = "" }) })
# query : String -> List Value ->{Async, Sqlite; SqliteError} Rows
# let query = Sqlite.run_query
# execute : String -> List Value ->{Async, Sqlite; SqliteError} Int
# let execute = Sqlite.run_execute
# transaction : (Eff {Sqlite | r} e a)^c ->{Async, Sqlite | r; SqliteError | e} a
# let transaction body = await body
#
@when "vm"
module App.Notes exposing (main)

import Host
import Platform

main : Unit ->{Host.Console, Async; AppError} Unit
let main () =
  try
    provide file "notes.db" {
      ignore (execute "CREATE TABLE IF NOT EXISTS notes (body TEXT)" [])
      transaction (task { ignore (execute "INSERT INTO notes VALUES (?)" [Text "hello"]) })
      Platform.stdout_line (show (query "SELECT count(*) FROM notes" []).rows)
    }
  with
  | SqliteError failure -> Platform.stdout_line failure.message
```

### Cargo-фичи

| Крейт и фича | По умолчанию | Возможность |
| - | - | - |
| `flick-vm`: `native-host` | да | Нативные сервисы ОС (`rustix`, файловая система, дочерние процессы, сокеты attach, нативные часы). Отключена на `wasm32`. |
| `flick-vm`: `record-shapes` | да | Таблицы форм структурных записей и кеши переходов форм. Включена в `flick-vm-wasm`. |
| `flick-vm`: `http` | да | Нативный слушатель и рабочие потоки `Http.Server` (включает `native-host`). Без неё `Http.Server.serve` отклоняется при проверке таргета (`FLICK-P012`). |
| `flick-vm`: `graphics` | да | GPU-устройство и очередь через `wgpu`. Включает `native-host`. |
| `flick-vm`: `window` | да | Нативные окна, показ кадров и ввод через `winit`. Включает `graphics`. |
| `flick-vm`: `sqlite` | нет | `Vm.Sqlite`: SQLite 3.54, скомпилированный из исходников через `rusqlite` и слинкованный статически (включает `native-host`; нужен компилятор C; около 2 МБ бинарника). Без неё открытие базы завершается с `Unavailable`. |
| `flick-vm`: `ffi` | да | Внутрипроцессный C FFI к разделяемым библиотекам на Linux, macOS и Windows (`libloading`, `libffi`, `flick.c-ffi@0.1.0`; включает `native-host`). Без неё или на `wasm32` привязки C FFI отклоняются при проверке таргета (`FLICK-P012`). |
| `flick-vm`: `wasm-region-emit` | через `native-regions` | Эмиттер core WebAssembly на чистом Rust (`wasm-encoder`) и подключаемый интерфейс `RegionBackend` для нативных циклов и чистых регионов Движка (без зависимостей от `wasmtime`/`wasmparser`). Включена в `flick-vm-wasm`. |
| `flick-vm`: `native-regions` | да | Нативный код Движка на нативных хостах через проверку `wasmparser` и компиляцию `wasmtime` + Cranelift (включает `wasm-region-emit`). |
| `flick-vm`: `vm-plugins` | нет (`flick` включает через `vm`) | Хост компонентов `flick:vm-plugin@0.1.0` (компонентная модель `wasmtime` нативно; JS-мост `jco` в `flick-vm-wasm`). |
| `flick`: `vm`, `http`, `graphics`, `window`, `ffi`, `native-regions`, `sqlite` | `vm`, `http`, `window` (по умолчанию) | Интеграция `--target vm` в CLI; `sqlite` включает фичу `sqlite` у `flick-vm` для `flick run --target vm`, а Quickbin берёт SQLite из того `flick-vm`, на который он упакован. Сборка `flick` с `--no-default-features` исключает ВМ и сообщает `FLICK-P013` при выборе `--target vm`. |

### Крейты рабочего пространства

`flick-vm` выступает фасадом, реэкспортирующим публичный API ВМ и пробрасывающим все перечисленные Cargo-фичи поверх шести внутренних крейтов рабочего пространства с ациклическими границами, проверяемыми Cargo:

| Крейт | Путь | Ответственность и граница безопасности |
| - | - | - |
| `flick-vm-core` | `vm/core/` | Общие значения, куча с подсчётом ссылок `Heap`, плоские NaN-boxed значения `FlatVal` (`<= 8` Б) и куча `FlatHeap` Движка (`vm/core/src/flat/`), интернированные теги/поля/формы, причины ошибок, формы записей, снимки кучи, состояние отладчика и типы возможностей/лимитов песочницы (`#![forbid(unsafe_code)]`, совместим с `wasm32`). |
| `flick-vm-stdlib` | `vm/stdlib/` | Уровнево-нейтральные хуки, чистые примитивы, движок CLI, кооперативные помощники рантайма, безопасные типы ABI для FFI и чистые/детерминированные швы хоста (`#![forbid(unsafe_code)]`, совместим с `wasm32`). |
| `flick-vm-kernel` | `vm/kernel/` | Общее семантическое ядро рантайма (файберы, группы, обработчики, продолжения, слои, области/арены, генераторы, координаторы, восстановление, раскрутка, ленивые ячейки, ресурсы, планировщик, очистка, отладчик, песочница и вызовы FFI/плагинов), параметризованное трейтами представлений уровней (`#![forbid(unsafe_code)]`, совместим с `wasm32`). |
| `flick-vm-reference` | `vm/reference/` | Интерпретатор Эталона по AST/CFG и трассировка правил Lean; зависит только от `flick-vm-core`, `flick-vm-stdlib` и `flick-vm-kernel` (`#![forbid(unsafe_code)]`, совместим с `wasm32`). |
| `flick-vm-engine` | `vm/engine/` | Компилятор регистрового байткода Движка, проходы подготовки, верификатор, регистровая машина и эмиттер/бэкенд Cranelift `native/`; зависит только от `flick-vm-core`, `flick-vm-stdlib` и `flick-vm-kernel` (`#![forbid(unsafe_code)]`, совместим с `wasm32` под `wasm-region-emit`). |
| `flick-vm-host` | `vm/host/` | Нативные сервисы ОС (`http`, `graphics`, `window`, `sqlite`, ФС/процессы/часы/окружение/случайные числа, Node `HostBridge`), HTTP-воркер ВМ и C FFI (исключён на `wasm32`; единственный Rust-крейт ВМ с разрешённым `unsafe`, изолированным в `vm/host/src/ffi/raw.rs`). |
| `flick-vm` | `vm/flick-vm/` | Публичный фасад, `VmSession`, кодек и верификатор образов `.fvm`, `--attach`, `embed`, `repl_host`, `plugins`, упаковка Quickbin и автономный бинарник `flick-vm` (`#![forbid(unsafe_code)]`). |

### Нативный и браузерный (`wasm32`) рантаймы

| Аспект | Нативный (`flick-vm` / `flick`) | Браузер и Node `wasm32` (`flick-vm-wasm`) |
| - | - | - |
| Нативный код | `wasmtime` + Cranelift (`native-regions`), компиляция при подготовке программы, валидация `wasmparser` | `wasm-region-emit` + `RegionBackend`, синхронные `WebAssembly.Module`/`Instance` хоста (`native: true` по умолчанию) |
| Порог компиляции и лимит стека нативного кода | Компилирует подходящие циклы и чистые регионы при подготовке | Отложенные пороги компиляции: `8` вызовов для чистого региона, диапазон `64` или `4` входа для цикла; бюджет стека кадров ограничен `512` (`MAX_BROWSER_STACK_BUDGET`) |
| Откат нативного кода | Переигрывание в интерпретаторе Движка с исходными входами без утечек | Идентичный прозрачный откат в интерпретатор Движка при провале гарда, ловушке, лимите арены 64 МиБ или бюджета стека |
| Лимит реального времени | `SystemWallClock` (`std::time::Instant`) | Монотонные часы JS `performance.now()` |
| Сервисы ОС (`http`, `graphics`, `window`, `ffi`, `fs`, `process`, `wasmtime`) | Доступны при включении соответствующих фич | Отсутствуют (сборка `wasm32` не тянет зависимостей ОС и Cranelift); хост передаёт JS-колбэки `HostCallbacks` (консоль, часы, случайные числа, окружение и `fetch` под `Capability::Net`) |

## Уровни исполнения

Схемы конвейера, граница между доказательствами в Lean и дифференциальными проверками, графики производительности, сравнение с другими средами выполнения и выбор флагов разобраны в главе [Уровни исполнения ВМ](../../handbook/vm-tiers/).

Эталон исполняется над кучей с подсчётом ссылок `reference::Heap`, а Движок работает над компактным плоским представлением `FlatVal` (`<= 8` Б) и `FlatHeap` (`vm/core/src/flat/`) через трейты представлений `vm/kernel` (с проверкой нуля живых объектов в `finish` без трассирующего GC), маршалируя значения в холодные `Heap`/`Value`/`Data` и обратно на границах FFI, плагинов, сервисов хоста, сессий и образов `.fvm`, и делегируя примитивы стандартной библиотеки и хоста общему слою `flick_vm::stdlib`. Формат образов `.fvm`, флаги CLI и внешний API встраивания остаются неизменными (`--vm-tier reference` сохраняет `reference::Heap` без изменений). Уровень выбирается через `--vm-tier reference|engine` (`--tier` в `build`, `tier` в `[target.vm]`); `--native on|off` (`native` в `[target.vm]`) решает, исполняет ли Движок ещё и нативный код. Каждое значение, бывшее до переименования, завершается ошибкой `FLICK-P058` с названием замены: `0` и `tier0` стали `reference`, `1` и `tier1` — `engine --native off`, `2` и `tier2` — `engine`.

| Уровень | Механизм | Гарантии и границы |
| - | - | - |
| **Эталон** (`vm/reference/src/`) | Пошаговый интерпретатор AST/CFG с подсчётом ссылок, напрямую исполняющий `flick_ir::memory::Program` (`dup`/`drop`/`reuse`, закрытие областей C0–C6, LIFO-финализаторы, кооперативные файберы) над `Heap`/`Value` | Исполняемая спецификация: его правила один к одному соответствуют машине памяти в Lean. Используется по умолчанию в `flick repl` и служит оракулом для дифференциальных тестов и сертификатов трасс Lean (`just model-certs`). |
| **Движок** (`vm/engine/src/`) | Плоская регистровая байткод-ВМ над непрерывным стеком 8-байтовых NaN-boxed регистров `FlatVal` (включая неупакованные нульарные конструкторы через `FlatVal::nominal`), кучей `FlatHeap` с компактными встроенными заголовками/слотами и интернированными таблицами `TagId`/`FieldId`/`ShapeId` (ноль строковых аллокаций при конструировании, сопоставлении и доступе к полям; проверка поколений только в debug-сборке), встроенными побитовыми/сдвиговыми инструкциями `IntBit` (`Int` и `Int64`, без кадра вызова и аллокаций в куче для побитовых операций `Int`), пакетным внутренним циклом (`run_fast_batch`), включая `MatchBranch`, `MatchFlag`, `SwitchTag` и `UnpackOwned`, и облегчёнными окнами `Frame`: базовая трансляция `prepare_base`, семнадцать проходов подготовки (пул замкнутых словарей `LoadPool`, специализация замыканий по захватам и словарям `ClosureSpec`, прямые многоаргументные вызовы и хвостовые вызовы на месте `CallDirect`/`TailCallDirect`, включая замыкания из пула, скаляризованная передача и возврат агрегатов в нескольких регистрах `ReturnMulti` (включая двухтеговый возврат сумм `Option`/`Result` через прямые вызовы `opt_tagged_return`), встраивание коротких чистых применений `GuardInlined` и проброс хвостовых вызовов, устранение owned projection `UnpackOwned` с перетегированием `Reuse`, регистровые скалярные целочисленные обработчики `OpClass::Tail` `PerformScalar`, слияние вызовов под `try` `TryCall` и мемоизация чистых `Unit`-веток `PerformUnitMemo`, внутрикадровое сплайсирование join-вызовов `join_calls` для неускользающих веток-помощников, слияние цепочек комбинаторов `Option` и `Result` `adt_fuse` (встраивание стандартных `Option.{map,filter,bind,with_default,is_some,is_none}` и `Result.map`, свёртка конструирования и сопоставления, повышение `Project`+`Drop` до `ProjectOwned`, встраивание колбэков с одним определением и свёртка константных булевых ветвлений), слияние `List.get` (включая `List.head` и `List.last`) и `String.{char_code_at, code_point_at, char_at, at}` с `match` по `Option` / `Option.with_default` в `ListGetBranch` / `StringCharCodeAtBranch` (без материализации одноэлементной строки при проверке наличия `Some _`), слияние шага итератора списка и сопоставления шаблона `SeqNextBranch` с откатом для генераторов, специализация рекурсивных воркеров по словарям из пула и свёртка пробросных заглушек `dict_spec`, распаковка сопоставлений конструкторов и слияние трёхпутевого `PrimitiveCompare` + `Ordering` в `CompareOrdBranch` для поиска `OrderedMap.get` без лишних аллокаций, слияние канонического поиска `HashMap.get` по примитивным ключам с немедленным потребителем `Option` в `HamtGetBranch` с откатом для пользовательских свидетельств, а также O(1) индексная диспетчеризация конструкторов по тегам `SwitchTag`) и внутриблочное слияние инструкций (включая операнды `Literal`/`ReadCell` в `IntBit`) | Никогда не откатывается скрыто на Эталон: любая достижимая неподдерживаемая операция завершает `engine::prepare` заранее с `FLICK-P012` и спаном исходника. Любой провал гарда оптимизации чисто откатывается к неспециализированному байткоду. С `--native off` Движок только интерпретирует этот байткод. |
| **Движок, нативный код** (`vm/engine/src/native/`) | Компилирует только проверенные `verify_bytecode` подходящие 32-битные целочисленные циклы байткода (включая побитовые операции и сдвиги `Int`, структурированные прямые ветвления `if`/`match` с обновлением изменяемых слотов, развёртка периода `2..=8`, точная `numeric-policy`) и подходящие чистые регионы — включая арифметику, отрицание, побитовые операции/сдвиги и сравнения для `Int` и `Int64` (`IntBit`), распакованные пути `i64`, встроенную распаковку/сравнения `OBJ_I64`/`OBJ_U64`, встроенные чтения с проверкой границ `ListGetBranch` над `$list` и `OBJ_LIST_SLICE`, встроенные чтения с проверкой границ `StringCharCodeAtBranch` для кодовых единиц UTF-16, кодовых точек (включая суррогатные пары) и одноэлементных строк (`char_code_at`, `code_point_at`, `char_at`, `at` с отрицательными индексами) над ASCII `OBJ_STRING` и `OBJ_UTF16` (без аллокации строки на проверках наличия, с откатом к хосту для не-ASCII UTF-8 без аллокаций), встроенный шаг итератора списка `SeqNextBranch` над `OBJ_LIST_ITER` (с проверкой гарда до сдвига), встроенное трёхпутевое ветвление `CompareOrdBranch` (быстрый путь для `Int` с откатом к `PrimitiveCompare`), O(1) `BrTable`-диспетчеризацию `SwitchTag` над конструкторами `TAG_NOMINAL` и `OBJ_TAGGED` и преобразования/побитовые операции фиксированной ширины (`ToInt8`..`ToUInt64`, `ToFloat32`, `ToFloat64`, `Int64Bit*`, `Int64Shift*`) по точной `numeric-policy` — в core WebAssembly с импортами только из `"flick_vm"`, линейной ареной до 64 МиБ (`NATIVE_REGION_ARENA_LIMIT`) и компактизацией циклов и хвостовой рекурсии по отметке | Включён по умолчанию в `flick run`, `flick test`, `flick build --target vm --exe`, `flick-vm run` (сборки с `native-regions`) и `flick-vm-wasm` (`native: true`). Нативно работает на `wasmtime` + Cranelift, в `wasm32` — на движке `WebAssembly` хоста. При провале гарда, ловушке, лимите арены, стека или топлива либо при активном планировщике чисто откатывается в интерпретатор Движка без утечек и переигрывает вызов с неизменёнными входами; входы регионов, которые повторяют откаты, превышают лимит граничных узлов (`HEAVY_BOUNDARY_NODES = 64`) или копируют больше граничных данных, чем окупает их работа, отключаются на остаток запуска. |

## Матрица гарантий

Для каждой гарантии ниже указан её точный статус подтверждения:

- **Доказано в Lean** — механизировано в [`formal/`](https://github.com/bondiano/flick-lang/blob/main/formal/README.md) (`just lean`, без `sorry`, только стандартные аксиомы Lean `propext`, `Classical.choice`, `Quot.sound`, зафиксировано в [`Formal/Axioms.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms.lean)). **Теорема Lean доказывает свойство формальной математической модели, но не реализацию компилятора на Rust (`flick-core`), виртуальной машины (`flick-vm` / `flick-vm-wasm`) или сред выполнения JS и Go.**
- **Доказано с Anneal** — сам код на Rust верифицирован [Anneal](https://github.com/google/anneal) (alpha, `just anneal`, необязательная CI-джоба `Anneal`) против спецификаций на Lean, которые импортируют `formal/`; квитанция перечисляет допущения Anneal (точный захват закреплённым компилятором, его экспериментальная семантика MIR, ядро Lean).
- **Дифференциально** — исполнение Rust-ВМ сверяется с Эталоном, `flick-model`, по-программными сертификатами Lean (`just model-certs`) или другими таргетами; не является доказательством реализации.
- **Протестировано** — подтверждено модульными, интеграционными, CLI-, браузерными E2E-, фаззинг- или бюджетными тестами производительности.

| Гарантия | Статус | Доказательство или тест |
| - | - | - |
| Детерминизм IR памяти Эталона, прогресс валидированных программ, LIFO-финализация C0–C6, дефект/отмена однократных продолжений, полнота правил операций и корректность проверки трасс | **Доказано в Lean** | [`docs/formal/memory.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/memory.md), [`formal/Formal/MemoryMachine.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/MemoryMachine.lean), [`formal/Formal/Axioms/Memory.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms/Memory.lean) |
| Базовая трансляция байткода Движка (`translate_correct`), семнадцать моделируемых проходов подготовки (`optimizeAll_sim`, `optimizeAll_translate_correct`) и уточнение плоской кучи `FlatHeap` (`flatBytecode_run_refines`) | **Доказано в Lean** | [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md), [`docs/formal/memory.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/memory.md), [`formal/Formal/Bytecode.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Bytecode.lean), [`formal/Formal/Bytecode/Opt/Pipeline.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Bytecode/Opt/Pipeline.lean), [`formal/Formal/FlatHeap.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/FlatHeap.lean), [`formal/Formal/Axioms/Bytecode.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms/Bytecode.lean), [`formal/Formal/Axioms/Memory.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms/Memory.lean) |
| Поглощение схем при горячей замене (`SchemeSubsumes`), сохранение типизации двухверсионных кадров, прогресс и атомарный откат миграций | **Доказано в Lean** | [`docs/formal/hot-swap.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/hot-swap.md), [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md), [`formal/Formal/HotSwap.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/HotSwap.lean), [`formal/Formal/Axioms.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms.lean) |
| `+`, `-`, `*`, `/`, `%` для `Int` (`wrap 32`, `safeDiv` и `safeRem` числовой политики) и NaN-упакованное слово значения (`flick-scalar`: теги, полезная нагрузка, упаковка номинальных значений), которым пользуются плоская куча и нативные регионы | **Доказано с Anneal** | [`docs/formal/anneal.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/anneal.md), [`flick-scalar/proof/Spec.lean`](https://github.com/bondiano/flick-lang/blob/main/flick-scalar/proof/Spec.lean), [`formal/Formal/NumericPolicy.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/NumericPolicy.lean) (`just anneal`) |
| Сертификация трасс Rust-Эталона в Lean и исчерпывающее соответствие операций IR правилам | **Дифференциально** | [`flick-model/tests/memory_certs.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/memory_certs.rs), [`vm/flick-vm/tests/lean_rules_coverage.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/lean_rules_coverage.rs) (`just model-certs`) |
| Движок против Эталона, сертификаты базовой трансляции, откаты гардов проходов подготовки и соответствие `flick-model` / ядру примитивов | **Дифференциально** | [`flick-model/tests/bytecode_certs.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/bytecode_certs.rs), [`vm/engine/src/lean_cert_tests.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/engine/src/lean_cert_tests.rs), [`flick-model/tests/model/memory_tier1_diff.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/memory_tier1_diff.rs), [`flick-model/tests/model/memory_tier1_diff_gen.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/memory_tier1_diff_gen.rs), [`vm/flick-vm/tests/engine_opt_benches.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_opt_benches.rs), [`vm/flick-vm/tests/engine_numeric.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_numeric.rs), [`vm/flick-vm/tests/engine_effects.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_effects.rs), [`vm/flick-vm/tests/list_sort_native.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/list_sort_native.rs), [`vm/flick-vm/tests/list_sort_effects.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/list_sort_effects.rs), [`vm/flick-vm/tests/list_ops_native.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/list_ops_native.rs), [`vm/flick-vm/tests/list_ops_effects.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/list_ops_effects.rs), [`vm/flick-vm/tests/list_get_fused.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/list_get_fused.rs), [`vm/flick-vm/tests/ordered_map_lookup.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/ordered_map_lookup.rs), [`vm/flick-vm/tests/tagged_sum_returns.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/tagged_sum_returns.rs), [`vm/flick-vm/tests/option_chain_fused.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/option_chain_fused.rs), [`vm/flick-vm/tests/result_map_fused.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/result_map_fused.rs), [`vm/flick-vm/tests/hamt_get_fused.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/hamt_get_fused.rs), [`vm/flick-vm/tests/engine_async_scopes.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_async_scopes.rs), [`vm/flick-vm/tests/engine_unwinding.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_unwinding.rs), [`vm/flick-vm/tests/engine_generators_layers.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_generators_layers.rs), [`vm/flick-vm/tests/engine_race_timeout.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_race_timeout.rs), [`vm/flick-vm/tests/kernel_primitives.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/kernel_primitives.rs) (`just language-vm`, `just vm-cases`, `just kernel`) |
| Нативные циклы и чистые регионы Cranelift Движка против Эталона и `flick-model` (включая границы `Int64` по `numeric-policy`, принудительные и естественные откаты, адаптивный backoff и отсутствие утечек кучи) | **Дифференциально** | [`vm/flick-vm/tests/native_loops.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/native_loops.rs), [`vm/flick-vm/tests/native_regions.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/native_regions.rs), [`vm/flick-vm/tests/native_region_backoff.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/native_region_backoff.rs), [`flick-model/tests/model/int64_native_diff.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/int64_native_diff.rs), [`flick/tests/cli/vm_native.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_native.rs) |
| Браузерные WebAssembly-регионы Движка против интерпретатора Движка и Эталона (откаты, инвалидация и очистка дескрипторов) | **Дифференциально** | [`vm/tools/wasm/index.mjs`](https://github.com/bondiano/flick-lang/blob/main/vm/tools/wasm/index.mjs), [`vm/tools/wasm/regions_checks.mjs`](https://github.com/bondiano/flick-lang/blob/main/vm/tools/wasm/regions_checks.mjs), [`docs/test/repl-wasm-parity.test.ts`](https://github.com/bondiano/flick-lang/blob/main/docs/test/repl-wasm-parity.test.ts), [`docs/e2e/repl-regions.spec.ts`](https://github.com/bondiano/flick-lang/blob/main/docs/e2e/repl-regions.spec.ts) (`just vm-wasm`) |
| Эквивалентность цикла сохранения и загрузки `.fvm` непрерывному исполнению на Эталоне (350 сгенерированных зёрен, разделяемые DAG, циклы `Ref`, ноль утечек) | **Дифференциально** | [`flick-model/tests/model/memory_image_roundtrip.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/memory_image_roundtrip.rs), [`vm/flick-vm/src/image/tests.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/src/image/tests.rs), [`vm/flick-vm/src/image/tests_modules.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/src/image/tests_modules.rs) |
| Соответствие рантайма горячей замены и миграций оракулу сессий `flick-model` | **Дифференциально** | [`flick-model/tests/model/hotswap_vm_diff/mod.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/hotswap_vm_diff/mod.rs), [`flick-model/tests/model/hotswap.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/hotswap.rs), [`flick-model/tests/model/hotswap_migrations.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/hotswap_migrations.rs) |
| `Vm.Sqlite`: параметры, базы в памяти и в файле, которые читает новый процесс `flick-vm` и Quickbin, транзакции, прерывание и таймауты, политика файлов, проверенные запросы (`fetch`/`apply`) и рантайм без фичи | **Протестировано** | [`vm/flick-vm/tests/sqlite.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/sqlite.rs) |
| HTTP-сервер, лимиты соединений и таймаутов, сертификация воркеров, плавное завершение и перепривязка keep-alive при горячей замене | **Протестировано** | [`vm/flick-vm/tests/http_server.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/http_server.rs), [`vm/flick-vm/tests/http_limits.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/http_limits.rs), [`flick/tests/cli/vm_http.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_http.rs), [`flick/tests/cli/vm_http_hot_reload_guide/mod.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_http_hot_reload_guide/mod.rs) |
| Исполнение тёплых образов `.fvm` на Эталоне и Движке, с нативным кодом и без него, и загрузка образов через CLI | **Протестировано** | [`vm/flick-vm/tests/warm_image_tiers.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/warm_image_tiers.rs), [`flick/tests/cli/vm_image.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_image.rs) |
| Инвалидация кэшей при горячей замене, двухверсионное исполнение, атомарный откат миграций и команды REPL `:redef` / `:migrate` | **Протестировано** | [`vm/flick-vm/tests/hot_swap.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/hot_swap.rs), [`vm/flick-vm/tests/hot_swap_migrations.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/hot_swap_migrations.rs), [`vm/flick-vm/tests/hot_swap_invalidation.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/hot_swap_invalidation.rs), [`vm/flick-vm/tests/hot_swap_handlers.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/hot_swap_handlers.rs), [`vm/flick-vm/tests/hot_swap_edge_cases.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/hot_swap_edge_cases.rs), [`flick/tests/cli/repl_redef.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/repl_redef.rs) |
| Протокол подключения (`flick-attach/0.1`), проверка UID / токена, лимит топлива attach, `saveImage` и изоляция `Ctrl-C` | **Протестировано** | [`vm/flick-vm/src/attach/tests_eval.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/src/attach/tests_eval.rs), [`flick/tests/cli/repl_attach.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/repl_attach.rs) |
| Возможности песочницы, лимиты ресурсов, ограничения верификаторов CBOR/образов/байткода и фаззер повреждённых входов | **Протестировано** | [`vm/flick-vm/tests/sandbox.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/sandbox.rs), [`vm/flick-vm/tests/sandbox_limits.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/sandbox_limits.rs), [`vm/flick-vm/tests/engine_sandbox.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_sandbox.rs), [`vm/flick-vm/tests/fuzz_vm.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/fuzz_vm.rs) |
| Автономный рантайм `flick-vm` и упаковка Quickbin (`--exe` / `FLKQ`) с проверкой политики | **Протестировано** | [`vm/flick-vm/src/quickbin_tests.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/src/quickbin_tests.rs), [`flick/tests/cli/vm_exe.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_exe.rs), [`flick/tests/cli/vm_exe/policy.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_exe/policy.rs) |
| Нативный C FFI (`flick.c-ffi@0.1.0`) на Linux, macOS и Windows, разрешение символов при загрузке, структуры/финализаторы `@c` и трамплины `FuncRef`, `Bytes` и структуры `@c` из простых данных через `pointer` на месте и счётчики копий Engine | **Протестировано** | [`vm/flick-vm/tests/c_ffi_sample.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/c_ffi_sample.rs) (`cdylib` на Rust, все три платформы в CI), [`vm/flick-vm/tests/c_ffi_copies.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/c_ffi_copies.rs), [`vm/flick-vm/tests/c_ffi.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/c_ffi.rs), [`vm/flick-vm/tests/c_ffi_callbacks.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/c_ffi_callbacks.rs), [`vm/flick-vm/tests/c_ffi_safety.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/c_ffi_safety.rs), [`flick/tests/cli/vm_c_ffi.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_c_ffi.rs) |
| API встраивания Rust и C99, хост-планировщик, защита `catch_unwind` и счётчики утечек дескрипторов | **Протестировано** | [`vm/flick-vm/tests/embed_rust.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/embed_rust.rs), [`vm/flick-vm/tests/embed_scheduler.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/embed_scheduler.rs), [`vm/c/tests/header_and_abi.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/c/tests/header_and_abi.rs) |
| Кооперативное пошаговое исполнение на `wasm32` и отсутствие зависимостей ОС | **Протестировано** | [`vm/flick-vm/tests/cooperative_step.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/cooperative_step.rs), [`vm/flick-vm/tests/wasm_deps.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/wasm_deps.rs) |
| Детерминизм плагинов ВМ, двукратная проверка проходов и горячие интринсики нативного кода | **Протестировано** | [`vm/flick-vm/tests/vm_plugins.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/vm_plugins.rs) (`just vm-wasm-plugins`) |
| Отладчик ВМ: точки останова, шаги и инспекция кадров на всех уровнях | **Протестировано** | [`vm/flick-vm/tests/debugger.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/debugger.rs) |
| Размер бинарника ВМ, пропускная способность диспетчеризации/HTTP и детерминированные бюджеты `--stats-json` | **Протестировано** | [`vm/flick-vm/tests/stats_json.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/stats_json.rs), [`tools/perf/budgets.json`](https://github.com/bondiano/flick-lang/blob/main/tools/perf/budgets.json), [`vm/bench/perf/vm-benches.mjs`](https://github.com/bondiano/flick-lang/blob/main/vm/bench/perf/vm-benches.mjs), [`tools/perf/index.test.mjs`](https://github.com/bondiano/flick-lang/blob/main/tools/perf/index.test.mjs), [`.github/workflows/perf.yml`](https://github.com/bondiano/flick-lang/blob/main/.github/workflows/perf.yml) |

## Образы (`.fvm`)

Образ `.fvm` — самоописываемый little-endian бинарный контейнер (`flick_vm::image`), хранящий скомпилированные модули, замкнутые интерфейсы и необязательный снимок живого состояния.

### Формат контейнера и хеши совместимости

Файл `.fvm` начинается с 80-байтового заголовка, за которым следует каталог до `16` непересекающихся CBOR-секций (`20` байт на запись каталога):

| Смещение | Поле | Значение / размер | Назначение |
| - | - | - | - |
| `0..4` | `IMAGE_MAGIC` | `b"FLKM"` (`4` байта) | Фиксированная сигнатура контейнера. |
| `4..8` | `IMAGE_FORMAT_VERSION` | `2` (`u32`, `4` байта) | Версия бинарной разметки контейнера. |
| `8..40` | `compiler_hash` | `32` байта (SHA-256) | Версия компилятора, `IFACE_VERSION` (`53`), `IMAGE_FORMAT_VERSION` и необязательная `FLICK_COMPILER_REV`. |
| `40..72` | `memory_ir_hash` | `32` байта (SHA-256) | Схема опкодов IR памяти, версия снимка кучи, теги схем HTTP/C-FFI и `IFACE_VERSION` (`53`). |
| `72..76` | `section_count` | `u32` (`4` байта, `<= 16`) | Число 20-байтовых записей каталога (`tag: u32`, `offset: u64`, `length: u64`), начиная с байта `80`. |
| `76..80` | `reserved` | `0` (`u32`, `4` байта) | Зарезервированное выравнивание; декодер отклоняет ненулевые значения. |

| Тег секции | Имя | Содержимое |
| - | - | - |
| `1` | `manifest` | Необязательный вход и корневой слой сервисов, упорядоченный список модулей, отпечатки внешних импортов и владение `CodeId`. |
| `2` | `interfaces` | Замкнутые записи `Interface`, отпечатки импортов и приватные `foreign_schemes` модулей (валидируемые как замкнутые интерфейсы для проверки приватных привязок `from "host"` во встраиваемых хостах). |
| `3` | `memory-ir` | Проверенная `flick_ir::memory::Program`. |
| `4` | `prepared` (опционально) | Метаданные подготовки Движка, привязанные по SHA-256 к точным байтам секции `memory-ir`. |
| `5` | `globals` | Инициализаторы глобалов и необязательные предвычисленные значения для тёплых снимков. |
| `6` | `heap-snapshot` | Снимок кучи с сохранением разделяемых DAG и циклов (замыкания, частичные применения, АТД, канонические и shape-записи, циклы `Ref` и ячейки `Lazy` с точными счётчиками ссылок). |
| `7` | `repl-meta` (опционально) | Метаданные фраз сессии для команд REPL `:image save\|load`. |
| `8` | `requirements` | По одной записи на каждый необходимый сервис. В записи есть достижимая привязка и её позиция в исходном коде, если она известна. |

Формат v2 общий для трёх рантаймов. Приложения v1 нужно пересобрать, снимки сессий v1 больше не загружаются. ВМ сверяет требования с проверенным кодом, достижимым из точки входа, включая инициализаторы. Для образа со снимком кучи ВМ также проверяет сервисы всех восстанавливаемых замыканий, задач и генераторов, даже если выбранная точка входа их не вызывает. Один лишь импорт не требует сервиса. При смене точки входа или связывании частей образа ВМ заново проверяет достижимый код до запуска `main` или изменения живой сессии.

`VmImage::decode` требует побитового совпадения и `compiler_hash`, и `memory_ir_hash` с текущей сборкой, возвращая `ImageError::CompilerHashMismatch` или `ImageError::MemoryIrHashMismatch` с обоими 64-символьными шестнадцатеричными хешами (бинарная миграция между версиями не выполняется). **Эти хеши служат только проверкой структурной и ABI-совместимости, а не криптографической аутентификацией и не границей безопасности.** Недоверенные байты `.fvm` проверяются бюджетами глубины/элементов CBOR, `verify_image` и `verify_bytecode`.

### Помодульная загрузка, RC-выгрузка, тёплые образы и ресурсы хоста

- **Помодульная линковка и `unload_module`:** `load_image_into_session` проверяет, что каждый внешний импорт уже загружен с идентичным отпечатком интерфейса, после чего монотонно переназначает таблицы `CodeId` и `ObjectId` (с атомарным откатом при ошибке). `unload_module` удаляет экспортированные имена и глобалы модуля, перечисляет загруженных зависимых, сохраняет код и объекты кучи, на которые ссылаются живые замыкания, через подсчёт ссылок и освобождает вышедшие из употребления ячейки, ленивые значения и мёртвые `CodeId` до нуля живых слотов после удаления последнего замыкания.
- **Исполнение тёплых `.fvm` на всех уровнях:** образы с предвычисленными глобалами и живыми объектами кучи (например, с мигрированными ячейками `Ref`, сохранёнными через `:image save`) запускаются напрямую на Эталоне и на Движке, с нативным кодом и без него. Подготовка Движка отключает сворачивание предвычисленных глобалов на этапе компиляции и оставляет тёплые HTTP-обработчики на ВМ-владельце, чтобы восстановленное состояние всегда наблюдалось.
- **Ресурсы хоста никогда не сериализуются:** живые ресурсы ОС — TCP-слушатели (`Http.Server.listener`), принятые клиентские сокеты, открытые файлы (`$vm_file`, `$vm_fs_file`), дочерние процессы (`$vm_process`), таймеры, нативные/внешние дескрипторы, а также временные файберы, продолжения, арены, переменные кадров и итераторы последовательностей — принадлежат таблице процессов ядра и не могут быть записаны в `.fvm`. Сохранение глобала, достижимого до такого ресурса, завершается с `ImageError::UnserializableHostResource { global, path, kind }`, указывая корневой глобал и точный путь по полям/индексам (а `:image save` в REPL и `--attach` пропускает активные ресурсы хоста, перечисляет их в сводке сохранения и переоткрывает их при запуске `main` после перезапуска).

## Горячая замена и миграции

Живые сессии `VmSession` (используемые командами REPL `:redef`, `:migrate`, `:reload`, `--watch` и `--attach`) обновляют определения и мигрируют состояние на месте без перезапуска процесса.

- **Правило поглощения схем (`σ_new ≤ σ_old`):** замена глобала `g : σ_old` на `v_new : σ_new` проверяется функцией `flick_core::types::hot_swap::check_scheme_subsumes`. Обобщение параметров типа, сужение строк эффектов или ошибок и расширение контравариантных квалификаторов захвата/регионов параметров допускаются; сужение полиморфизма, расширение строк эффектов и сужение контравариантных квалификаторов параметров отклоняются атомарно с полным списком транзитивно зависимых привязок.
- **Чистые типизированные миграции (`Old -> New`):** `:redef type ... with <fn>` и `:migrate <cell> <fn>` мигрируют как фразы REPL, так и глобалы `Ref` из загруженных модулей проекта с помощью замкнутой транзитивно чистой функции `Old -> New`. Дублирующиеся ячейки в пакете отклоняются; при любой ошибке, дефекте, запрещённом побочном эффекте или исчерпании топлива весь пакет откатывается атомарно без утечек кучи:

```flick
type alias OldState = { visits : Int }
type alias NewState = { visits : Int; label : String }

migrate_state : OldState -> NewState
let migrate_state s = { visits = s.visits; label = "warm" }
```

- **Безопасные точки и двухверсионное исполнение:** замена фиксируется только в безопасной точке ВМ после проверки нового байткода через `verify_bytecode`. Активные кадры стека, приостановленные продолжения, припаркованные файберы и существующие замыкания сохраняют свой `CodeId` (`v_old`), а домиграционные ячейки `Ref` остаются типизированными как `Old` для выполняющихся кадров; новые обращения к глобалам и мигрированным ячейкам видят `v_new` / `New`.
- **Десертификация HTTP-воркеров и перепривязка keep-alive:** при фиксации замены на сервере с `Http.Server.serve` функция `relink_http_handlers` десертифицирует рабочие ВМ, переводя последующие запросы на ВМ-владелец, и обновляет слот активного обработчика на слушателе. Открытые соединения HTTP/1.1 keep-alive не разрываются и обслуживают следующий запрос уже новым обработчиком.
- **Инвалидация кэшей Движка:** замены, откаты и выгрузка модулей сбрасывают затронутые кэши слитого байткода и пулы словарей Движка и уведомляют хуки `RegionInvalidator` (`NativeRegionCache` в нативных сборках и освобождение JS-дескрипторов в `flick-vm-wasm`), вытесняя все скомпилированные нативные регионы, транзитивно ссылающиеся на изменённую привязку.

Подробности работы в REPL см. в разделе [Проекты, живая перезагрузка, горячая замена, сохранение и профилирование](../repl/#проекты-живая-перезагрузка-горячая-замена-сохранение-и-профилирование), а рабочий сквозной пример HTTP-сервера — в [`examples/http-hot-reload`](https://github.com/bondiano/flick-lang/tree/main/examples/http-hot-reload) (пошаговый разбор приведён в руководстве [Горячая перезагрузка HTTP-сервера на ВМ](../../handbook/hot-reload-http/)).

## Протокол подключения и песочница

### Аутентифицированное подключение к процессу (`--attach`)

Подключение к работающему процессу ВМ **включается только явно и выключено по умолчанию** как в debug-, так и в release-сборках; автономный рантайм `flick-vm run` и бинарники Quickbin (`--exe`) вообще не содержат слушателя attach. Запустите процесс с `flick run --target vm --attach [addr]` и подключитесь через `flick repl --attach [addr]`:

- **Аутентификация:** по умолчанию `--attach` создаёт Unix-сокет с правами `0600` только для владельца в пользовательском runtime-каталоге и проверяет UID клиента на уровне ядра для каждого подключения. При передаче явного TCP-адреса (`127.0.0.1:<port>` или `tcp://host:port`) при запуске генерируется 256-битный случайный токен в файл с правами `0600` (`--attach-token-file <path>`), проверяемый за постоянное время до обработки любого запроса. Одновременно активна только одна attach-сессия; параллельные подключения отклоняются.
- **Протокол (`flick-attach/0.1`):** JSON-RPC-сообщения с фреймингом `Content-Length` и CBOR-данными в Base64 по семи методам: `describe`, `listGlobals`, `showValue`, `eval`, `hotSwap`, `saveImage` и `interrupt`.
- **Изоляция и логирование:** клиент REPL компилирует фразы локально по интерфейсам из `describe`; процесс проверяет бюджеты CBOR, возможности песочницы и `verify_bytecode` перед исполнением в безопасной точке ВМ с ограниченным бюджетом топлива (`DEFAULT_ATTACH_FUEL = 5_000_000` шагов). Нажатие `Ctrl-C` в подключённом REPL отправляет `interrupt`, отменяя только задачу attach и никогда сам хост-процесс. Серверные логи `[flick-attach]` фиксируют подключения, отказы и имена заменённых привязок, никогда не записывая токены или значения времени выполнения.

### Возможности песочницы, лимиты ресурсов и ограничения верификатора

Чистые вычисления и консольный вывод (`Host.Console`) разрешены всегда. Все одиннадцать внешних возможностей хоста запрещены в `CapabilitySet::default_untrusted()` / `CapabilitySet::pure()`, пока не выданы явно:

| Возможность | Покрываемые поверхности хоста |
| - | - |
| `fs` | `File`, `FileSystem`, `Host.File`, `Host.FileSystem` |
| `net` | `Http.Server`, `Http.Client`, `Rpc.Server`, TCP/UDP/WebSocket, браузерный `host_fetch` |
| `process` | `Host.Process`, `ChildProcess` |
| `env` | `Host.Environment`, `Host.Arguments` |
| `clock` | `Host.Clock` |
| `random` | `Host.Random` |
| `ffi` | Нативный C FFI (`from "<lib>" "<sym>"`) и мостовые внешние вызовы (не требуется для встраиваемых колбэков `from "host"`) |
| `plugins` | Загрузка и вызов плагинов ВМ `flick:vm-plugin@0.1.0` (`from "plugin:<id>"`) |
| `graphics` | Открытие GPU-устройства, запрос его параметров, доступ к очереди и заливка кадра |
| `window` | Открытие и закрытие окон, получение и завершение кадров. Для открытия окна и работы с кадрами также нужна возможность `graphics`. |
| `input` | Чтение событий клавиатуры, указателя и окна |

Четыре лимита ресурсов, принадлежащих хосту, ограничивают недоверенное исполнение (показаны значения `ResourceLimits::sandbox_defaults()` и имена CLI):

| Лимит (`flick.toml` / CLI) | Поле Rust (`ResourceLimits`) | Значение по умолчанию (`untrusted`) | Типизированный `LimitKind` |
| - | - | - | - |
| `fuel` | `fuel` | `1_000_000` шагов | `LimitKind::Fuel` (`"fuel"`) |
| `heap-bytes` | `heap_bytes` | `16 МиБ` (`16_777_216` байт) | `LimitKind::HeapMemory` (`"heap_memory"`) |
| `wall-time` | `wall_time_ms` | `5_000 мс` | `LimitKind::WallTime` (`"wall_time"`) |
| `max-stack-depth` | `max_stack_depth` | `512` кадров | `LimitKind::StackDepth` (`"stack_depth"`) |

Недоверенные образы `.fvm` и байткод Движка проходят структурную верификацию до загрузки и исполнения с фиксированными верхними пределами:

| Ограничение верификатора | Константа | Предел |
| - | - | - |
| Максимальный размер контейнера `.fvm` | `MAX_IMAGE_BYTES` | `64 МиБ` (`67_108_864` байт) |
| Максимальное число секций контейнера | `MAX_SECTIONS` | `16` |
| Максимальная глубина вложенности CBOR | `MAX_CBOR_DEPTH` | `96` |
| Максимальное число элементов CBOR в секции | `MAX_CBOR_ITEMS` | `2_000_000` |
| Максимальная линейная арена нативного кода | `NATIVE_REGION_ARENA_LIMIT` | `64 МиБ` (`67_108_864` байт) |
| Максимум аргументов хвостового вызова / синтезированных функций Движка | `MAX_TAIL_ARGS` / `MAX_SYNTH_FUNCTIONS` | `8` / `1_024` |

`verify_bytecode` проверяет все таблицы функций, границы слотов/регистров, цели переходов, терминаторы, индексы констант/глобалов/циклов, арности вызовов и инварианты кадров обработчиков до исполнения Движком и до компиляции в нативный код.

Нарушения возвращают типизированные результаты без паник: `SandboxError::CapabilityDenied { capability, binding, span }`, `SandboxError::ImageVerification(ImageVerifyError)`, `SandboxError::BytecodeVerification(BytecodeVerifyError)`, `EvalOutcome::CapabilityDenied`, `EvalOutcome::LimitExceeded { kind: LimitKind, .. }` и во встраивании `CallOutcome::CapabilityDenied` / `CallOutcome::LimitExceeded(LimitKind)`. Достижение любого лимита ресурсов чисто раскручивает открытые области с LIFO-финализаторами без утечек кучи, оставляя сессию работоспособной.

## Автономный рантайм, Quickbin и счётчики производительности

### Автономный бинарник `flick-vm` и `--stats-json`

Релизные дистрибутивы поставляют `flick-vm` рядом с `flick` без компилятора, парсера, чекера и компонентов бэкендов:

```sh
flick-vm run [--vm-tier <reference|engine>] [--native <on|off>] [--entry <Module>] [--deny <cap>] [--stats-json <PATH|->] <app.fvm> [-- <args>...]
```

- Исполняет проверенные образы `.fvm` (холодные и тёплые) с теми же `Platform.args ()`, окружением, потоковым вводом-выводом и кодами выхода, что `flick run --target vm`, отклоняя несовпадающие хеши с выводом обоих 64-символьных хешей в stderr.
- `--stats-json <PATH|->` записывает детерминированные счётчики `RunStats` в JSON-файл или stderr (`-`): `tier` (`"reference"` или `"engine"`), `native` (исполнял ли Движок нативный код), `instructions_dispatched`, `allocations`, `frees`, `dups`, `drops`, `reuses`, `frames`, `native_calls`, `region_calls`, `loop_bailouts`, `region_bailouts` и `guard_fallbacks`.
- Отслеживаемые бюджеты производительности и детерминированных счётчиков с нулевым допуском хранятся в [`tools/perf/budgets.json`](https://github.com/bondiano/flick-lang/blob/main/tools/perf/budgets.json) (`vm.runtime.binary`, `vm.dispatch`, `vm.plugin.call` — микросекунды вызова плагина ВМ из программы на Движке, где пример байтов меняет 1 КиБ на месте, — `load.json.vm.*` и `vm.bench.{numeric,validation,mtl}` вместе с их `.dispatches`, `.allocations`, `.frames` и `.native_calls`) и проверяются в CI через [`.github/workflows/perf.yml`](https://github.com/bondiano/flick-lang/blob/main/.github/workflows/perf.yml) (`just perf`).
- Корпус [flick-bench](https://github.com/bondiano/flick-bench), закреплённый в [`tools/perf/bench-pin.json`](https://github.com/bondiano/flick-lang/blob/main/tools/perf/bench-pin.json), добавляет `bench.vm.ns_per_instr` (наносекунды на интерпретируемую инструкцию по наклону между шкалами `small` и `small2`), `bench.{vm.interp,vm.native,go,js}.ratio` (средние геометрические отношения процессорного времени Flick к рукописному Rust) и детерминированный `bench.vm.dispatches`. Корпус также измеряет Go, JavaScript, Java, OCaml, Erlang, Python и Lua на раннерах GitHub и публикует результаты на [bondiano.github.io/flick-bench](https://bondiano.github.io/flick-bench/).
- `just profile-vm <image.fvm> [tier] [native]` (по умолчанию `engine off`) собирает `flick-vm` в Cargo-профиле `profiling` (символы, указатели кадров) и записывает профиль CPU образа через `perf`.

### Исполняемые файлы Quickbin (`--exe` / `FLKQ`)

Для `--exe` компилятор сначала проверяет непустой путь из `FLICK_VM_BIN`. Если он не задан, компилятор ищет `runtimes/<runtime>/flick-vm` относительно каталога `flick`, затем соседний `flick-vm`. В Windows имя файла — `flick-vm.exe`. Поиск работает без сети и не использует `PATH`. Выбранный бинарник должен точно соответствовать запрошенному рантайму даже для чистого приложения. Без настройки требуется `dev`.

`flick build --target vm --exe` добавляет к выбранному бинарнику три области и создаёт отдельный исполняемый файл `flick-<entry>` (`flick-<entry>.exe` в Windows) для каждого входа приложения.

1. Сериализованный в CBOR заголовок `QuickbinMeta` (не более `64 КиБ`): уровень исполнения и выбор нативного кода, набор возможностей и лимиты ресурсов.
2. Байты скомпилированного образа `FLKM` `.fvm`.
3. Фиксированный 136-байтовый little-endian трейлер `FLKQ` (`QUICKBIN_FORMAT_VERSION = 1`): смещения и длины секций, `payload_sha256` от `meta || image`, `compiler_hash` и `memory_ir_hash`.

Перед упаковкой компилятор проверяет встроенные сведения о рантайме, платформу, ABI, хеши совместимости и требуемые сервисы. В ключ кеша входят выбранный рантайм и SHA-256 бинарника. Замена файла по тому же пути меняет ключ, если изменились байты. Запуск Quickbin напрямую исполняет встроенный образ, передаёт `argv[1..]` в `Platform.args ()` и применяет встроенную политику песочницы без слушателя attach.

## Встраивание ВМ

**Обещание стабильности:** стабильность API и ABI встраивания Rust (`flick_vm::embed`), C99 (`flick-vm-c` / `flick_vm.h`) и WASM (`flick-vm-wasm`) гарантируется **только в рамках текущей версии Flick**. При обновлении Flick пересобирайте хост-приложение и образы `.fvm` вместе.

### Колбэки хоста (`from "host"` и `from "host:<ns>"`)

Встраиваемые модули Flick объявляют обратные вызовы хоста через `from "host"` или `from "host:<namespace>"`:

```flick
module Game.Rules exposing (apply_turn)

turn_bonus : () ->{IO} Int
foreign turn_bonus from "host" "turn_bonus"

apply_turn : { score : Int; points : Int } ->{IO} Int
let apply_turn turn = turn.score + turn.points + turn_bonus ()
```

Колбэки хоста не требуют `Capability::Ffi`, обмениваются произвольными замкнутыми данными Flick (`Unit`, `Bool`, `Int`, `Int64`, `Float`, `String`, `Bytes`, `List`, `Tuple`, `Record`, `Variant`), сверяют замкнутые сигнатуры с секцией `interfaces` и приватными `foreign_schemes` образа при загрузке или регистрации (`SignatureMismatch`), отклоняют привязки со словарями классов типов и сообщают об отсутствующих колбэках ошибкой `UnboundHostFunction`.

### Rust API встраивания (`flick_vm::embed`)

Доступен на не-`wasm32` платформах под `#[forbid(unsafe_code)]` (см. [`examples/embed-rust`](https://github.com/bondiano/flick-lang/tree/main/examples/embed-rust)):

- **Основные типы:** `EmbeddedVm`, `ExportedFunction`, `EmbedValue`, `HostCallContext`, `HostTaskId`, `HostCallOutcome` (`Ready`, `TypedError`, `Suspend`, `Fault`), `CallHandle`, `CallOutcome` (`Returned`, `TypedError`, `LimitExceeded`, `CapabilityDenied`, `Fault`), `EmbedStepOutcome` (`Yielded`, `Idle`, `Completed`) и `EmbedError`.
- **Синхронное и неблокирующее исполнение:** создание через `EmbeddedVm::new(SandboxConfig)` или `with_host_mode`, регистрация колбэков через `register_host_fn(from, name, signature, callback)`, загрузка образов через `load_image` / `load_image_bytes` / `load_image_file`, поиск экспортов через `lookup_export(module, name)`, синхронный вызов через `call` либо кооперативное исполнение без блокировки потоков хоста через `start_call`, `step(fuel)`, `run_until_idle`, `pending_host_tasks`, `wake_host_task`, `fail_host_task`, `abandon_call` и `shutdown`.
- **Ограниченная работа освобождения на кадр:** `set_drop_budget(Some(n))` (`None` сохраняет немедленное освобождение) ограничивает число узлов, освобождаемых за один `drop`, складывая оставшееся освобождение простой памяти в LIFO-очередь без пауз кадра. Между кадрами хост разбирает очередь через `drain_drops(budget)` и проверяет остаток через `pending_drop_count()`. Живые продолжения и внешние дескрипторы всегда освобождаются немедленно, сохраняя порядок финализаторов LIFO (C0–C6); перед срабатыванием лимита памяти кучи очередь разбирается по требованию, а `shutdown()` полностью очищает её перед проверкой на отсутствие утечек.

```rust
use flick_vm::embed::{CallOutcome, EmbedStepOutcome, EmbedValue, EmbeddedVm, HostCallOutcome};
use flick_vm::sandbox::SandboxConfig;

let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
vm.register_host_fn("host", "turn_bonus", "() ->{IO} Int", |_ctx, _args| {
    Ok(HostCallOutcome::Ready(EmbedValue::Int(1)))
})?;
vm.load_image_file("dist/Game.Rules.fvm")?;

let apply_turn = vm.lookup_export("Game.Rules", "apply_turn")?;
let turn = EmbedValue::record([("score", EmbedValue::Int(0)), ("points", EmbedValue::Int(2))]);
if let CallOutcome::Returned(EmbedValue::Int(score)) = vm.call(&apply_turn, &[turn])? {
    assert_eq!(score, 3);
}

// Cooperative non-blocking loop:
let _handle = vm.start_call(&apply_turn, &[EmbedValue::record([("score", EmbedValue::Int(3)), ("points", EmbedValue::Int(4))])])?;
loop {
    match vm.step(100)? {
        EmbedStepOutcome::Yielded { .. } => continue,
        EmbedStepOutcome::Idle { pending_host_tasks, .. } => {
            for id in pending_host_tasks {
                vm.wake_host_task(id, &EmbedValue::Int(1))?;
            }
        }
        EmbedStepOutcome::Completed(outcome) => break outcome,
    }
}
vm.shutdown()?;
```

### C99 ABI встраивания (`flick-vm-c`)

Крейт `flick-vm-c` собирается как `cdylib`, `staticlib` и `rlib` с заголовочным файлом [`vm/c/include/flick_vm.h`](https://github.com/bondiano/flick-lang/blob/main/vm/c/include/flick_vm.h) (см. [`examples/embed-c`](https://github.com/bondiano/flick-lang/tree/main/examples/embed-c)):

- **Непрозрачные дескрипторы:** `flick_vm_t`, `flick_config_t`, `flick_fn_t` и `flick_val_t` (каждый освобождается парной функцией `*_free`). Мутаторы контейнеров заимствуют и копируют значения; внутри `flick_host_fn_t` элементы `argv` заимствованы, а запись в `*out_result` передаёт владение дескриптором ВМ.
- **Коды состояния (`flick_status_t`, 14 кодов):** `FLICK_OK` (`0`), `FLICK_ERR_INVALID_ARG` (`1`), `FLICK_ERR_IMAGE` (`2`), `FLICK_ERR_MISSING_EXPORT` (`3`), `FLICK_ERR_SIGNATURE_MISMATCH` (`4`), `FLICK_ERR_TYPE_MISMATCH` (`5`), `FLICK_ERR_CAPABILITY_DENIED` (`6`), `FLICK_ERR_LIMIT_FUEL` (`7`), `FLICK_ERR_LIMIT_HEAP` (`8`), `FLICK_ERR_LIMIT_WALL_TIME` (`9`), `FLICK_ERR_LIMIT_STACK` (`10`), `FLICK_ERR_TYPED_ERROR` (`11`), `FLICK_ERR_IDLE` (`12`) и `FLICK_ERR_INTERNAL` (`13`).
- **Битовые маски возможностей:** `FLICK_CAP_PURE` (`0`), `FLICK_CAP_FS`, `FLICK_CAP_NET`, `FLICK_CAP_PROCESS`, `FLICK_CAP_ENV`, `FLICK_CAP_CLOCK`, `FLICK_CAP_RANDOM`, `FLICK_CAP_FFI`, `FLICK_CAP_PLUGINS` и `FLICK_CAP_ALL` (`0xFF`).
- **Неблокирующее пошаговое исполнение и колбэки:** `flick_vm_start_call`, `flick_vm_step`, `flick_vm_run_until_idle`, `flick_vm_wake_task`, `flick_vm_fail_task` и `flick_vm_abandon_call` заполняют `flick_step_result_t` (`FLICK_STEP_YIELDED`, `FLICK_STEP_IDLE`, `FLICK_STEP_COMPLETED`). Колбэк `flick_host_fn_t` возвращает `FLICK_HOST_READY`, `FLICK_HOST_SUSPEND`, `FLICK_HOST_TYPED_ERROR` или `FLICK_HOST_FAULT`.
- **Ограниченное освобождение памяти:** `flick_vm_set_drop_budget(vm, budget)` (`0` возвращает немедленное освобождение), `flick_vm_pending_drops(vm)` и `flick_vm_drain_drops(vm, budget, &out_drained)` позволяют C-хостам распределять крупные каскады освобождения между кадрами.
- **Безопасность FFI и контроль утечек:** каждая точка входа `extern "C"` оборачивает выполнение в `catch_unwind`, чтобы раскрутка Rust никогда не пересекала границу C ABI (`FLICK_ERR_INTERNAL` или `NULL`). Функции `flick_vm_global_live_handles()` и `flick_vm_live_handles(vm)` отслеживают каждый живой дескриптор для проверки отсутствия утечек.

```c
#include "flick_vm.h"

flick_config_t *cfg = flick_config_new();
flick_config_set_capabilities(cfg, FLICK_CAP_PURE);
flick_vm_t *vm = flick_vm_new(cfg);
flick_config_free(cfg);

flick_vm_load_image_file(vm, "dist/Game.Score.fvm");
flick_fn_t *fn = NULL;
flick_vm_lookup_export(vm, "Game.Score", "apply_turn", &fn);
/* ... call fn, free values and fn ... */
flick_fn_free(fn);
flick_vm_shutdown(vm);
flick_vm_free(vm);
/* flick_vm_global_live_handles() == 0 */
```

### Браузерный и Node.js WASM API (`flick-vm-wasm`)

`flick-vm-wasm` предоставляет `VmSession` и `ReplVmSession` через `wasm-bindgen` (`#[forbid(unsafe_code)]`, `flick-vm` с фичами `record-shapes` и `wasm-region-emit`):

- **Конфигурация и регионы:** `new VmSession(configJson)` по умолчанию использует пресет песочницы `untrusted` и `native: true`. Нативный код Движка (браузерные WebAssembly-регионы) переключается через `set_native_enabled(bool)` / `native_enabled()`, счётчики и состояние кэша читаются через `region_stats()` и функцию модуля `active_region_handles()`, а горячая замена живых определений выполняется через `swap_definitions_from_image(bytes, targetsJson)`.
- **Образы, колбэки хоста и шаги:** `load_image(bytes)`, `save_image(entryModule?, entryName?)`, `unload_module(module)`, `set_host_callbacks(callbacks)`, `host_fetch(requestJson)` (требует `"net"`), `start_eval(module, name, mainProtocol)`, `step(fuel)`, `abandon()`, `run_loaded_test_suite(...)` и `shutdown()`.

```ts
import init, { VmSession, active_region_handles } from "./flick_vm_wasm.js";

await init();
const session = new VmSession(JSON.stringify({ preset: "untrusted", native: true, fuel: 500_000 }));
session.load_image(fvmBytes);
session.start_eval("App.Main", "main", true);
while (true) {
  const step = JSON.parse(session.step(10_000));
  if (step.status !== "yielded") break;
}
const stats = JSON.parse(session.region_stats());
session.shutdown();
// active_region_handles() === 0
```

## Плагины ВМ

Плагины ВМ расширяют `--target vm` пользовательскими интринсиками, хост-функциями и проходами подготовки Движка, реализуя мир WebAssembly Component Model `flick:vm-plugin/vm-plugin@0.1.0` ([`flick-plugin/wit/vm/vm-plugin.wit`](https://github.com/bondiano/flick-lang/blob/main/flick-plugin/wit/vm/vm-plugin.wit)):

- **ABI значений (`flick.vm-plugin@0.1.0`):** передаёт по копии `Unit`, `Bool`, знаковые и беззнаковые целые 8–64 бит, `Float32`, `Float` и `String`, а `Bytes` — буферами в памяти плагина, которые Движок одалживает или передаёт вызову без копирования; запись-параметр со скалярными полями передаётся своими полями в порядке меток; списки, кортежи, варианты, замыкания и прочие записи отклоняются при загрузке плагина. Код на Flick связывает интринсики через `foreign pure … from "plugin:<id>" "<name>"`, а хост-функции — через `foreign … from "plugin:<id>" "<name>"`.
- **Проходы с двукратной проверкой детерминизма:** каждый проход подготовки получает и возвращает CBOR-кодировку `engine::Prepared`. ВМ запускает каждый проход дважды на одинаковом входе, отклоняет недетерминированный результат при любом расхождении байтов и проверяет выход верификатором `verify_bytecode`.
- **Горячие интринсики:** интринсик над `Int` и записями из `Int` (каждая запись — своими полями в порядке меток) может поставляться как чистый core WebAssembly-модуль (только типы, функции и экспорты), встраиваемый в нативные регионы Движка с бюджетом на вызов и откатом в интерпретатор Движка при его исчерпании.
- **Песочница и хосты:** загрузка и вызов любого плагина ВМ требуют `Capability::Plugins`; каждый компонент исполняется в изолированном экземпляре с лимитом памяти `64 МиБ` и бюджетом топлива на вызов. Встраивающие хосты подключают плагины через `flick_vm::plugins` (нативная фича `vm-plugins`) либо через `run_image_with_plugins` в `flick-vm-wasm` (фича `vm-plugins`, Эталон и интерпретатор Движка). Подробнее о разработке и закреплении компонентов см. [Плагины VM](../plugins/#плагины-vm).
- **Пакеты:** библиотека поставляет плагин через `[package] vm-plugin = "<dir>"` — каталог с `component.wasm` и `vm-plugin.json`. При запуске исходников `flick run --target vm --runtime dev` сверяет плагин каждой зависимости с закреплением, экспортируемым миром и импортами, связывает его до запуска `main` и отклоняет проваленную проверку с `FLICK-P035`, называя пакет (см. [Пакет, который его поставляет](../plugins/#пакет-который-его-поставляет)).
