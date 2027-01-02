---
title: "Бэкенды"
source_hash: "9f375d9faee649c4"
---

Генерация кода в Flick выполняется через WebAssembly-компоненты, реализующие контракт `flick:backend@0.1.0`, а не через жёстко встроенный в CLI код таргетов. Команды `flick build`, `flick run`, `flick dev`, `flick test`, `flick pack` и `flick inspect` выбирают, проверяют и запускают компонент бэкенда проекта до записи или запуска любых артефактов.

Полная схема `flick.toml` описана в разделе [Проект](../project/), встроенный таргет ВМ, образы `.fvm`, горячая замена, песочница и встраивание — в разделе [Виртуальная машина](../vm/), подробности вывода JS и Go — в [Генерации кода](../codegen/), а команды и шаблоны, поставляемые бэкендами, — в [Командах расширений](../commands/).

## Выбор таргета и окружения

Без явного закрепления компонента Flick выбирает официальный бэкенд по `[build] target` (или флагу CLI `--target <name>`):

| Бэкенд | Короткое имя | Окружение по умолчанию | Примечания |
| - | - | - | - |
| `flick/js` | `js` (по умолчанию) | `js/node` | Официальный бэкенд JavaScript и TypeScript; также поддерживает `js/browser`, `js/bun` и `js/cloudflare`. |
| `flick/go` | `go` | `go/native` | Официальный бэкенд Go; генерирует модуль Go для каждого входа или набора тестов и запускает `go build` при разрешении `[tools] "flick/go" = ["go"]`. |
| `flick/wasm` | `wasm` | `wasm/wasi` | Компоненты WASI и WIT, а также модули для Node.js и браузера с загрузчиком JavaScript. |
| `flick/vm` | `vm` | `vm/native` | Встроенная внутрипроцессная [Виртуальная машина](../vm/) на Rust (`flick build --target vm`, `flick run --target vm` и `flick test --target vm`), собирающая и исполняющая образы `.fvm` с нативными Rust-сервисами хоста (`Console`, `Clock`, `Random`, `Environment`, `Arguments`, `File`, `FileSystem`, `Process` и [HTTP-сервер](#http-серверы-на-вм) из `std` под фичей `http`), внутрипроцессным [нативным C FFI](../ffi/#vm-target) (`flick.c-ffi@0.1.0` под фичей `ffi` в Linux, macOS и Windows), [нативными окнами и вводом](../vm/#нативные-окна) в `client` и `dev`, а также среда выполнения `wasm32-unknown-unknown` (`flick-vm-wasm`) для браузеров и Node.js; на нативной платформе не требует Node или Go. |
| `flick/lua` | `lua` | — | Выделенный репозиторий [`bondiano/flick-lua`](https://github.com/bondiano/flick-lua); выбирается через `[build.backend]` (или `FLICK_BACKENDS_PATH`) с явным окружением (`lua/love`, `lua/wow-retail`, `lua/wow-forever` или собственным пакетом `[host]`). |

`[build] environment` задаёт пару `<backend>/<host>`, например `"js/node"`, `"js/browser"`, `"js/bun"`, `"js/cloudflare"`, `"go/native"` или хост из пакета-библиотеки с разделом `[host]`:

```toml
schema-version = 1

[project]
kind = "app"
entry = "App.Main"

[build]
target = "js"
environment = "js/node"

[target.js]
runtime = "rt"
```

Если `[build] target` не указан, но задан `[build] environment`, таргет определяется по префиксу бэкенда в `environment`. Специфичные для бэкенда опции задаются в `[target.<name>]` и через флаги CLI согласно дескриптору `describe` выбранного бэкенда (дескриптор кэшируется по SHA-256 компонента, поэтому `--help` никогда не обращается к сети). Неизвестный таргет даёт `FLICK-P059`, неизвестный или неверный ключ в `[target.<name>]` — `FLICK-P058`, а неподдерживаемое окружение или хост — `FLICK-P065`.

### Явное закрепление компонента (`[build.backend]`)

Чтобы использовать собственный, сторонний или предварительный компонент бэкенда, закрепите его точный идентификатор, версию, хеш SHA-256 и путь в `[build.backend]`:

```toml
[build]
environment = "js/node"

[build.backend]
id = "example/backend"
version = "1.0.0"
sha256 = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
component = "backends/example.wasm"
```

- `id` и `version`: точные идентификатор и семантическая версия бэкенда (диапазоны версий запрещены). Они должны совпадать с дескриптором, который возвращает компонент.
- `sha256`: 64 строчные шестнадцатеричные цифры, точно совпадающие с байтами файла `.wasm`.
- `component`: путь к файлу WebAssembly-компонента относительно корня проекта (для локальной разработки допускается и абсолютный путь). Хост читает и проверяет файл сам; гостевой компонент не получает доступа к файловой системе.

Отсутствующие или неизвестные поля, некорректный хеш или несовпадение идентификатора компонента останавливают сборку до генерации (`FLICK-P013`).

## Реестр, lock-файл и работа без сети

Официальные бэкенды (`flick/js`, `flick/go` и `flick/wasm`) выполняются как отдельно закреплённые компоненты. В репозитории пакеты компонентов лежат в `backends/<имя>/package/`.

1. При `flick new`, `flick install` или первой сборке без закрепления компилятор читает индекс бэкендов и выбирает самый новый выпуск нужного бэкенда, чьи диапазоны `backend_api` и `ir` принимают текущий компилятор.
2. Он загружает `component.wasm`, проверяет его хеш SHA-256, сохраняет в `<store>/backends/<sha256>.wasm` (где `<store>` — `FLICK_STORE` или `flick/pkg` в каталоге кэша пользователя) и закрепляет в `flick.lock`:

```toml
[[backend]]
id = "flick/js"
version = "0.5.0"
sha256 = "<64 lowercase hex digits>"
url = "https://github.com/bondiano/flick-lang/releases/download/backend-js-v0.5.0/component.wasm"
```

3. Последующие запуски `build`, `run`, `dev`, `test` и `inspect` берут закреплённый хеш из `flick.lock` и загружают `<store>/backends/<sha256>.wasm` без обращений к сети.

| Флаг или переменная окружения | Поведение |
| - | - |
| `--offline` | Берёт официальные бэкенды только из `flick.lock` и `<store>/backends/<sha256>.wasm`. Отсутствующая запись в lock-файле либо отсутствующий или повреждённый файл в хранилище дают `FLICK-P056`. |
| `flick install --locked` | Проверяет, что каждая нужная запись `[[backend]]` уже закреплена в `flick.lock` и находится в хранилище; завершается ошибкой (`FLICK-P034`), а не обновляет lock-файл. |
| `flick update` | Обновляет закрепления `[[backend]]` в `flick.lock` до самого нового совместимого выпуска из индекса и загружает их в хранилище. |
| `FLICK_BACKENDS_PATH` | Каталог с локальными `<name>/package/{component.wasm,backend.json}` (используется вместо индекса релизов при локальной разработке). |
| `FLICK_BACKENDS_INDEX` | Подменяет индекс бэкендов другим URL или локальным JSON-файлом (имеет приоритет над checkout и `FLICK_BACKENDS_PATH`). |

Отсутствующий бэкенд, несовместимый диапазон API/IR или несовпадение SHA-256 завершаются ошибкой `FLICK-P056` до генерации кода. Компилятор никогда не подставляет другой бэкенд.

## Что собирает бэкенд WebAssembly

| Окружение | Результат сборки | Как использовать |
| - | - | - |
| `wasm/wasi` | Компонент `<entry>.wasm` с экспортом `wasi:cli/run@0.2.0` | Запустить команду в Wasmtime. |
| `wasm/component` | `component.wasm` с типизированным интерфейсом WIT | Передать компонент хосту, который реализует импорты выбранного мира. |
| `wasm/node` | `program.wasm`, `program.mjs`, скрипт запуска для каждой точки входа | Запустить скрипт в Node.js. |
| `wasm/browser` | `program.wasm` и `program.mjs` | В браузере вызвать экспортированную из `program.mjs` функцию `instantiate` с URL или байтами модуля и объектом импортов. |

Для библиотеки, которую вызывает другое приложение, задайте мир WIT в манифесте. Путь к файлу или каталогу WIT отсчитывается от корня проекта.

```toml
[build]
environment = "wasm/component"

[target.wasm]
wit = "counter.wit"
world = "counter"
```

Если мир объявляет `export increment: func(value: s32) -> s32`, пометьте функцию Flick типа `Int -> Int` атрибутом `@export "increment"`. Команда `flick check` проверяет типы экспортов и используемых импортов. Команда `flick build` записывает компонент в `dist/component.wasm`. Для встроенных миров `plugin` и `backend` достаточно поля `world`. Внешние функции из интерфейса WIT объявляются через `foreign` с именем модуля `wit:<интерфейс>`.

На границе компонента Canonical ABI преобразует записи, варианты, `option`, `result`, списки и строки в обе стороны. Строки передаются в UTF-16. Проверка отвергает непарные суррогаты, а пустая строка и пустой список допустимы. Хост читает результат синхронного вызова до `post-return`, после которого компонент освобождает временную память вызова. Для рекурсивных структур используйте таблицы и идентификаторы, как в снимке IR компилятора.

Поддерживаются целые числа `Int` и `UInt` шириной 8, 16, 32 и 64 бита, `Float32` и `Float64`, проверяемые и циклические преобразования целых чисел. Генератор компилирует записи с известными полями, кортежи, алгебраические типы и сопоставление с образцом, строки, списки, байты, замыкания с захватом, частичное применение и хвостовые вызовы.

Wasm-бэкенд поддерживает `storage.local` для регионов `mut`, локальных записей с обычными и изменяемыми полями и `Local.Array`. При выходе за границы массива `get` и `set` вызывают ошибку `Local.Array.IndexError`. Её можно синхронно обработать через `try`. При ошибке записи массив остаётся без изменений. Бэкенд отклоняет атомарные операции и передачу владения до записи артефакта. Встроенный код, который программа не выполняет, не требует поддержки операций с памятью. Функция встроенного модуля учитывается, только если её использует код, который программа выполняет. Остальные значения верхнего уровня модуля и его экземпляры учитываются, как только программа использует модуль.

Проверка охватывает код, достижимый из точек входа и экспортов. Диагностика `FLICK-P012` указывает на операции за пределами текущего профиля. К ним относятся арифметика `BigInt`, степень и остаток для чисел с плавающей точкой, `Show` для строк и чисел с плавающей точкой, открытые записи, словари классов типов с неизвестным конкретным типом, потоковые генераторы, приостановка и обработчики эффектов, а также произвольные вызовы FFI. Плагины используют синхронные WIT-импорты. [Плагины на Flick](../plugins/#как-написать-плагин-на-flick)

### Байты на границе модуля

У модуля и его хоста общая только память модуля. Компонент копирует `Bytes` на обеих сторонах при каждой передаче. Хост core-модуля, собранного `flick/native`, читает их там, где они лежат:

| | От модуля к хосту | От хоста к модулю |
| - | - | - |
| Core-модуль (`native/wasm32-node`, `native/wasm32-browser`) | Без копий | Одна копия, её делает хост |
| Компонент, тип `list<u8>` | Две копии: адаптер заполняет буфер, хост его читает | Две копии: хост заполняет буфер, адаптер создаёт значение |

Core-модуль — это `module.wasm` и его загрузчик `program.mjs`. Загрузчик экспортирует функцию `bytesOf`, которая проверяет каждое обращение:

```js
import { bytesOf, instantiate } from "./dist/program.mjs";

// foreign write from "wit:host" "write"
const write = (at) => bytes.borrow(at, (view) => file.writeSync(view.bytes));
const guest = await instantiate(wasm, { "wit:host": { write } });
const bytes = bytesOf(guest);

const input = bytes.copy(data);
const result = bytes.own(guest["App.encode"](bytes.give(input)));
console.log(result.bytes.length);
result.release();
```

Каждый вызов передаёт значения вместе с владением. Аргумент импорта и результат экспорта принадлежат хосту, и он должен их освободить. Аргумент экспорта и результат импорта принадлежат модулю.

| Функция | Для чего | Кто владеет байтами после вызова |
| - | - | - |
| `own(address)` | Результат экспорта или аргумент импорта, который хост оставляет себе | Хост, до вызова `release` |
| `borrow(address, use)` | Аргумент импорта, который хост только читает | Никто: байты освобождаются, когда `use` возвращает управление или бросает исключение; промис из `use` доступ не продлевает |
| `copy(source)` | `Uint8Array` хоста или объект доступа любого модуля | Хост, до вызова `release` |
| `give(view)` | Аргумент экспорта или результат импорта | Модуль, а доступ хоста заканчивается |
| `lend(view)` | То же, если байты ещё нужны хосту | Оба: объект доступа остаётся рабочим |

- У объекта доступа есть поля `memory`, `offset`, `length` и `bytes` — массив `Uint8Array` ровно на этот диапазон. Когда доступ закончился, любое обращение к объекту даёт `TypeError`. Адрес, по которому нет живых `Bytes`, и длина, выходящая за конец памяти, дают `RangeError`.
- Храните объект доступа, а не массив. Когда память растёт, её прежние массивы становятся пустыми, а следующее чтение `view.bytes` даёт новый. Массив, который используют после `release`, покажет то, что модуль успел туда записать, и проверить это нельзя.
- Массив предназначен только для чтения: те же байты могут быть у других значений модуля.
- Вызывайте `own` или `borrow` один раз для каждого адреса, полученного от вызова: каждый из них завершает одно владение, а второй завершил бы чужое.
- `lend` и `give` не принимают объект доступа другого модуля, а `give` и `release` не принимают объект внутри `borrow`. После отказа объект остаётся рабочим.
- Если функция хоста бросает исключение, одолженный ей доступ заканчивается. Память, которую удерживал прерванный вызов, не освобождается, поэтому продолжайте с новым экземпляром модуля. То же верно после ловушки (trap): ею заканчивается и вызов, которому хост не дал больше памяти.
- Модуль без импортов экспортирует то, что нужно `bytesOf`, только при сборке с `--wasm-cabi`.

Всё это относится только к `Bytes`, которые сами являются аргументом или результатом. Любое другое значение с объектом в куче передаётся как адрес, устройство данных по которому не описано. Это, например, запись, список или `Option` с `Bytes` внутри, а также изменяемый буфер. Хост может вернуть такой адрес модулю или закончить владение через `flick_release`, но не может прочитать данные.

Модуль не может одолжить хосту часть изменяемого хранилища: импорт, который принимает `Range` или `Writer`, даёт `FLICK-P012`, и файлы не записываются. `wasm/node` и `wasm/browser` не принимают и аргумент с `owned`, а в их загрузчике функции `bytesOf` нет.

## Матрица согласования возможностей хранилища

Каждый компонент бэкенда объявляет проверенные возможности изменяемого хранилища в `describe` и повторно проверяет достижимую программу в `check-target` и `generate`. Неподдерживаемые операции отклоняются с `FLICK-P012` до публикации вывода; компонент никогда не принимает явное требование атомарности или zero-copy, подменяя его блокирующей или копирующей реализацией.

| Бэкенд / профиль | Проверенные нативные возможности | Чистые параллельные комбинаторы | Отклоняется (`FLICK-P012`) |
| - | - | - | - |
| `flick/native` (`linux-x86_64`, `linux-aarch64`) | `storage.local`, `storage.confined`, `storage.exclusive`, `storage.borrow`, `storage.atomic`, `storage.publication`, `storage.publication.rc`, `memory.no-alloc` | Нативный пул потоков с work-stealing (и режим `Sequential` / `Workers 1`) | Необъявленные возможности и неподдерживаемое приватное хранилище |
| `flick/native` (`wasm32*`) | `storage.local`, `storage.confined`, `storage.exclusive`, `storage.borrow`, `memory.no-alloc`, `memory.linear` | Допустимый последовательный вариант, совпадающий с оракулом | `storage.atomic`, `storage.publication`, `storage.publication.rc` |
| `flick/wasm` | `storage.local`, `memory.no-alloc` | Допустимый последовательный вариант, совпадающий с оракулом | `storage.atomic`, `storage.transfer`, `storage.publication` |
| `flick/js`, `flick/go` | Представления целевой среды (`storage.local` там, где поддерживается средой); у `flick/js` ещё `storage.reuse` | Допустимый последовательный вариант, совпадающий с оракулом | Необъявленные/неподдерживаемые низкоуровневые возможности хранилища |
| Внешний Lua (`bondiano/flick-lua`) и сторонние компоненты | Согласуются строго по закреплённым возможностям `describe` / `check-target` каждого компонента (внешние перспективные профили) | Допустимый последовательный вариант для чистых комбинаторов | Любая достижимая возможность хранилища, отсутствующая в `describe` / `check-target` |

Изменение возможностей меняет дескриптор бэкенда и SHA-256 компонента, сбрасывая кэшированные артефакты. Недостижимый встроенный код не требует возможностей хранилища, а старые программы без операций хранилища остаются валидными для компонентов с пустым списком возможностей.

## Режимы среды выполнения JavaScript

Для `flick/js` режим среды выполнения JavaScript не зависит от идентификатора компонента:

- `[target.js] runtime = "rt"` (по умолчанию): компиляция под собственное ядро Flick `@flick-lang/runtime` без зависимости от Effect.
- `[target.js] runtime = "effect"`: компиляция через адаптер `@flick-lang/effect-ts`, когда проект использует API, требующие адаптера Effect.

Переопределить среду выполнения для одного запуска можно флагом `--runtime`:

```sh
flick build --runtime rt
flick test --runtime effect
flick run --runtime rt
```

Библиотеки, от которых зависит проект, компилируются с действующим `runtime` этого проекта. Достижимые обращения к привязкам, доступным только через адаптер Effect, при `runtime = "rt"` и отсутствии `@flick-lang/effect-ts` отклоняются на этапе предварительной проверки (`FLICK-P064`) в месте использования, а не во время выполнения.

## Инвалидация кэша, watch/dev/test и изоляция отказов

Ключ кэша генерации учитывает полный `BuildRequest` и состояние хоста:

- Идентификатор, версию и SHA-256 байтов компонента бэкенда (`[build.backend]` или `[[backend]]`).
- Выбранный таргет, `[build] environment`, активные теги, `[build] profile` (`debug` или `release`) и все разрешённые опции `[target.<name>]` и CLI (включая `runtime`).
- Пониженный IR, исходные файлы, внешние (`foreign`) входы, проекции и объявленные зависимости.
- Закреплённые исполняемые файлы инструментов и сред запуска хоста (версия и SHA-256 Node или Go) и разрешённые графы зависимостей среды выполнения.

Изменение любого из этих входов корректно инвалидирует кэш сборки, поколение `flick dev` / `--watch` и тестовое поколение `.flick/test/`:

- **Проверка детерминизма:** для помещения результата в кэш требуются два одинаковых независимых прогона гостевого компонента; недетерминированный результат отклоняется.
- **Никакого скрытого отката:** ошибка загрузки компонента, несовместимость рукопожатия, отказ предварительной проверки (`FLICK-P012`), транспортная ошибка (`FLICK-P013`) либо неразрешённый или упавший инструмент хоста (`FLICK-P051`/`FLICK-P050`) никогда не откатываются молча на нативную генерацию и не переиспользуют устаревший кэш от другого бэкенда или конфигурации.
- **Атомарная публикация:** сгенерированные артефакты, выходы инструментов хоста, удаление устаревших файлов и манифест вывода подготавливаются рядом с выходным каталогом и фиксируются одной транзакцией, поэтому при сбое предыдущий опубликованный вывод остаётся нетронутым.

## Разработка стороннего пакета бэкенда

Любой язык, компилируемый в WebAssembly Component Model, может реализовать бэкенд Flick по миру `flick:backend@0.1.0` (`flick-backend/wit/backend.wit`):

```wit
package flick:backend@0.1.0;

world backend {
    import inputs;
    export describe: func() -> descriptor;
    export check-target: func(request: build-request) -> result<target-support, list<diagnostic>>;
    export generate: func(request: build-request) -> result<build-result, list<diagnostic>>;
    export package-files: func() -> list<string>;
    export packages: func(
        files: list<project-file>,
        dependencies: list<dependency>,
        options: list<option-value>,
    ) -> packages;
    export flick:command/command@0.1.0;
}
```

### Основные гарантии контракта

- **Изолированный чистый гость:** данные даёт единственный импорт — `inputs.read`. Через `spans` гость может сообщить, чем он занят, для `--timings`; время он в ответ не получает. Операции WASI для файловой системы, часов, случайных чисел, сети и процессов запрещены и завершаются ловушкой при вызове. Каждый байт, который читает гость, поступает из контентно-адресуемого манифеста запроса.
- **Явное рукопожатие и предварительная проверка:** `describe` объявляет точные полуоткрытые диапазоны `[minimum, maximum_exclusive)` для `backend-api`, `ir`, `language` и `runtime-abis`, поддерживаемые окружения, профили, режимы, опции, `launch-runtimes`, `host-tools`, метаданные FFI и необязательный `value-abi`. Неподдерживаемые конструкции IR отклоняются с позициями в исходнике в `check-target` (`FLICK-P012`). Предварительная проверка решает судьбу генерации: хост может вызывать `generate` одновременно с ней, и при отказе всё, что вернул `generate`, отбрасывается.
- **Разрешения на инструменты хоста (`[tools]`):** бэкенд никогда не запускает процессы сам. Вместо этого `BuildResult.steps` описывает DAG записей `toolchain-step`, ссылающихся на закреплённые инструменты хоста (`node`, `go`, `pnpm`). Проект должен явно разрешить каждый такой инструмент в `[tools]`:

```toml
[tools]
"example/backend" = ["go"]
```

  Неразрешённый инструмент останавливает сборку с `FLICK-P051` до запуска любых шагов. Хост вычисляет хеш исполняемого файла в `PATH`, перепроверяет его перед каждым шагом, запускает каждый шаг в свежем изолированном каталоге рядом с выводом с очищенным окружением и забирает обратно только объявленные обычные файлы (`FLICK-P050`).
- **Закрепления запуска:** `BuildResult.launches` связывает точки запуска и тестов с идентификатором артефакта, опционально указывая закреплённый `launch.runtime` (например `node`) или `none` для прямого запуска нативного исполняемого файла. Среды запуска из `descriptor.launch-runtimes` не требуют записи в `[tools]`, но их версия, SHA-256 и закрепления зависимостей среды выполнения перепроверяются перед каждым запуском.
- **Опциональные сессии REPL (`flick:backend/session@0.1.0`):** компонент может дополнительно экспортировать мир `repl-session` (`capability`, `open`, `emit-phrase`), сохраняя версию пакета `0.1.0`. Хост динамически проверяет наличие этого экспорта, верифицирует детерминизм `emit-phrase` и управляет возвращённым процессом-исполнителем по версионированному фреймированному CBOR-протоколу поверх stdio (`hello`/`ready`, `load`/`loaded`, `eval`/`result`, `interrupt`/`interrupted`, `ping`/`pong`, `shutdown`). Официальный компонент `flick/js` реализует `session-capability.live` в постоянном процессе Node.js (`--enable-source-maps`) на среде выполнения `rt` (`@flick-lang/runtime/rt/repl_session`), компонент `flick/lua` реализует `session-capability.live` в постоянном процессе Lua 5.1 (`lua51`) или LuaJIT 2.1 (`luajit`) с инкрементальными чанками, постоянной таблицей сессии, картами исходного кода `<repl:N>` и отказом для хост-зависимых привязок WoW/LÖVE, а официальный компонент `flick/go` реализует `session-capability.replay`, инкрементально пересобирая программу сессии с кэшем `GOCACHE` и пофразным кэшем генерации, встраивая сериализуемые значения `let!` литералами Go (чтобы прежние эффекты не повторялись молча), печатая уведомление или отклоняя повтор несериализуемых `let!` по настройке `:set replay-effects <warn|refuse>`, сообщая время сборки и выполнения раздельно и оборачивая сбои тулчейна Go в единую диагностику `FLICK-P012`. В `flick repl` команда `:compare [--backends vm,js,go,lua] [--pure] <expr>` вычисляет выражение на `vm` и всех выбранных или доступных бэкендах `live`/`replay` (передавая сериализуемые `let!` литералами, отклоняя зависимости от несериализуемых `let!`, подсвечивая расхождения по правилам числовой политики и возвращая ненулевой код выхода в режиме `--eval` при несовпадении). Компоненты без этого экспорта возвращают `session-capability.none` и корректно отклоняются командой `:backend <name>` в `flick repl`, а `flick build` продолжает работать без изменений.

## Матрица поддержки и версий

Контракт переносимой поставки бэкендов версионирует свои поверхности независимо (контракты `0.x` не становятся `1.0` молча):

| Поверхность | Текущая версия | Правило совместимости |
| - | - | - |
| WIT ABI бэкенда (`flick:backend`) | `0.1.0` | Проверяется по диапазону `descriptor.backend-api` во время рукопожатия. |
| Переносимый IR (`flick-ir`) | `0.28.0` | Проверяется по диапазону `descriptor.ir`; метаданные памяти и UI версионируются независимо от версии WIT-пакета. |
| Команды расширений (`flick:command`) | `0.1.0` | Общий интерфейс бэкендов и плагинов; план проверяется целиком до запуска любых шагов. |
| Примитивное ядро (`flick.kernel`) | `0.1.0` | Проверяется через `TargetRequest.runtime-abis`; подтверждается набором `just kernel` по таргетам. |

| Потребитель или адаптер | Роль | Путь поставки | Режимы генерации | Окружения |
| - | - | - | - | - |
| `flick/js@0.5.0` | Официальный JS/TS-компонент | Wasmtime-хост CLI (по умолчанию) и изолированный браузерный воркер (`backend.worker.ts`) | `whole-program` (`per-module` для `inspect`) | `js/node`, `js/browser`, `js/bun`, `js/cloudflare` |
| `flick/go@0.5.0` | Официальный Go-компонент | Wasmtime-хост CLI (по умолчанию для `--target go`) | `whole-program` | `go/native` (`[tools] "flick/go" = ["go"]`) |
| `flick/wasm@0.5.0` | Генератор WebAssembly | Компонент в Wasmtime CLI | `whole-program` | `wasm/wasi`, `wasm/component`, `wasm/node`, `wasm/browser` |
| `flick/lua@0.1.0` | Внешний Lua-компонент ([`bondiano/flick-lua`](https://github.com/bondiano/flick-lua)) | Явное закрепление `[build.backend]` или `FLICK_BACKENDS_PATH` | `whole-program` | `lua/love`, `lua/wow-retail`, `lua/wow-forever`, собственный `[host]` |
| Сторонний компонент (`[build.backend]`) | Внешний бэкенд | Wasmtime-хост CLI (`inputs.read` и `spans`, закреплённый SHA-256) | `per-module` и/или `whole-program` по `describe` | Любая пара `<backend>/<host>` из `describe` |
| Нативный Rust `flick_backend::Backend` | Адаптер разработки и parity | Только внутрипроцессные тесты Rust (никогда не используется как скрытый откат в релизе) | Совпадает с контрактом компонента | Наборы разработки и проверки эквивалентности |
| `flick-vm-wasm` | Среда выполнения ВМ для браузеров и Node.js | `wasm-bindgen` (`wasm32-unknown-unknown`) поверх `flick-vm` (`--no-default-features --features record-shapes,wasm-region-emit`) | Исполняет проверенные образы `.fvm` на Движке, с нативным кодом в браузерных WebAssembly-регионах | Хосты браузера и Node.js с JS-колбэками |

## Репозиторий Lua-бэкенда (`bondiano/flick-lua`)

Поскольку Lua-таргеты тесно привязаны к конкретным хостовым рантаймам, песочницам, C/FFI-интерфейсам и форматам упаковки — таким как **World of Warcraft**, **LÖVE 2D**, **OpenResty / Nginx (`ngx_lua`)**, **Roblox / Luau** и встраиваемые игровые движки — WebAssembly-компонент `flick/lua` и проверенные хост-пакеты разрабатываются в отдельном открытом репозитории [`bondiano/flick-lua`](https://github.com/bondiano/flick-lua):

- **ABI значений (`flick.lua-ffi@0.1.0`):** `Unit` представлен как `true` (никогда не `nil`), `Option`/`Result` используют `nil`-безопасные тегированные значения, кортежи множественного возврата и `returns <multi|nil_err|ok_err>` сохраняют арность и завершающие `nil`/`false` через `select("#", ...)`, адаптеры `this` и `variadic` моделируют методы с двоеточием и переменное число аргументов Lua, номинальные дескрипторы сохраняют идентичность и метатаблицы внешних таблиц и `userdata` без копирования, колбэки используют адаптеры со слабым кэшем (`K.wrap_cb`), `@export "name"` регистрирует некаррированные обёртки хоста в `ns.exports.<name>`, а структурные записи и АТД отклоняются на границе FFI (`FLICK-F013`/`FLICK-P012`), если не преобразуются через явные кодеки.
- **Среда выполнения и доказанно-синхронная оптимизация:** холодные задачи (`task`/`await`), сервисы и мемоизация `Layer`, лексические финализаторы `scope` в порядке LIFO, `Ref`, примитивы `Cause`/`Exit`/`Effect`, общие ленивые ячейки R9 (`lazy`), синхронные вызовы `foreign` с `catch` и обработчики эффектов `tail`/`abort`/`control` работают на переносимом Lua 5.1. Транзитивный анализ `SyncAnalysis` компилирует доказанно-синхронные обработчики в `K.rt_handle_sync` с пулом кадров контекста и нулевым выделением корутин, обработчики `control` используют одноразовые корутины с раскруткой финализаторов при отказе от `resume`, а `K.sched.step(dt, budget)` продвигает кооперативные файберы из колбэков кадра или таймера хоста без `yield` через запрещённые C-границы. Неподдерживаемые приостанавливающие привязки и `ForeignMode::Async` явно диагностируются с кодом `FLICK-P012`.
- **Покрытие стандартной библиотеки (`String`, `List`, `Seq`, `HashMap`, `HashSet`):** все не зависящие от локали функции `String` (включая `to_upper`, `to_lower`, `normalize`, `lines_with_separators`, `strip_margin` и все преобразования регистра идентификаторов поверх `String.CaseData` и `String.NormalizeData`), все функции `List.{Core,Slice,Search,Transform}`, экземпляры `Instances` и ленивые функции `HashMap`/`HashSet` (`from_seq`/`to_seq`/`to_seq_held`) выполняют переносимые тела на Flick под Lua, сохраняя быстрые пути `@native` на JS и Go (и на VM, где есть адаптеры) и опираясь на 12-файловое переносимое ядро примитивов Lua 5.1 (`_flick/lua-kernel/*.lua`) в профилях `debug` и `release` на Lua 5.1.5 и LuaJIT 2.1 (с включённым JIT и `-joff`). `String.to_locale_upper`, `to_locale_lower` и `locale_compare` остаются привязками `host` и отклоняются с кодом `FLICK-P012`, поскольку встраиваемые хосты Lua не содержат данных ICU или системной локали.
- **Релизные оптимизации, скаляризация по анализу побега и модель стоимости ВМ Lua:** в профиле `--profile release` `flick/lua` подключает общий переносимый оптимизатор Flick с проверенными для Lua примитивами `ReviewedPrimitives`, прямые некаррированные рабочие функции (`__w`), статические прямые методы экземпляров (`__dm_*`), строгие цикловые проекции `@lang` `List.map`/`List.filter` со слиянием, уважающим барьеры метатаблиц, плоские циклы хвостовой саморекурсии, 12-причинную скаляризацию по анализу побега с сохранением позиций в исходнике (`__mr`) и защиту лимитов регистров и локалов ВМ Lua (`ProfileBudget`, `CostEngine`) с распрямлением выражений, переиспользованием слотов по лексической живучести, защищённым выносом подблоков и разбиением на несколько чанков.
- **Хост-пакет World of Warcraft (`packages/wow`):** на `lua/wow-retail` (интерфейс `120105`) и `lua/wow-forever` (интерфейс `16001`) `flick/lua` генерирует `<AddonName>.toc`, `SavedVariables`, ассеты `.xml`, чанки пространства имён аддона (`local addonName, ns = ...`), синхронные обёртки `@export` и `_flick/sourcemap.lua`. Пакет `packages/wow` предоставляет привязки с проверкой ветки клиента (`Wow.Events`, `Wow.Timer`, `Wow.Batch`, `Wow.Pool`, `Wow.Perf`, `Wow.Slash`, `Wow.Security`, `Wow.SavedVars`) и проверки секретных значений Blizzard Midnight `@lua "secret"` на этапе компиляции.
- **Хост-пакет LÖVE 11.5 (`packages/love`) и экспорт `.love`:** связывает модули графики, изображений, ввода, аудио, файловой системы, таймера, окна, событий и физики Box2D (неубегающие заимствования `Contact (s : Region)`), LIFO-пулы `Owned`/`Shared` (`Pool`), `Love.Cache` (`ResourceCache` с защищённой от алиасинга инвалидацией и опциональным `FrameGuard` для диагностики загрузки в горячих колбэках), `Love.Buffer` (`DenseBuffer` AoS и `Soa2D` SoA с нулевыми аллокациями на сущность), опциональный модуль `@when "lua && love && ffi"` `Love.FfiBuffer` (`PackedSoa2D` поверх `love.data.newByteData` + `:getFFIPointer()`), `Love.Batch` (`QuadAtlas`, явную инвалидацию постоянных `SpriteBatchBuffer`/`MeshBuffer`, проходы с сохранением порядка по умолчанию и опциональную группировку по слоям/атласам), а также детерминированную сборку архивов `.love` (`format = "love"`).

### Установка и закрепление `flick/lua`

Загрузите `component.wasm` и `backend.json` со страницы [релизов `bondiano/flick-lua`](https://github.com/bondiano/flick-lua/releases) и закрепите `[build.backend]` в `flick.toml`:

```sh
mkdir -p backends
curl -fsSL https://github.com/bondiano/flick-lua/releases/download/v0.1.0/component.wasm \
  -o backends/lua-component.wasm
curl -fsSL https://github.com/bondiano/flick-lua/releases/download/v0.1.0/backend.json
```

```toml
schema-version = 1

[project]
kind = "app"
entry = "App.Main"

[tools]
"flick/lua" = ["luajit", "lua"]

[build]
environment = "lua/love"

[build.backend]
id = "flick/lua"
version = "0.1.0"
sha256 = "df5f328a67f0a5198f6f6ae007c0aaeeda218cfc7b5d60e6990f9228d5ec8087"
component = "backends/lua-component.wasm"

[target.lua]
dialect = "luajit"
```

При локальной разработке с клонированным `bondiano/flick-lua` задайте `FLICK_BACKENDS_PATH=/path/to/flick-lua/backends`, чтобы `--target lua` и `flick repl --target lua` напрямую находили `backends/lua/package/component.wasm`.

### Пример: игра на LÖVE 2D (`packages/love`)

Подключите пакет `love` из `bondiano/flick-lua` через `git` + `subdir` и включите детерминированную упаковку в `.love`:

```toml
schema-version = 1

[project]
kind = "app"
entry = "Game.Main"

[dependencies]
love = { git = "https://github.com/bondiano/flick-lua", tag = "v0.1.0", subdir = "packages/love" }

[tools]
"flick/lua" = ["luajit"]

[build]
environment = "lua/love"

[build.backend]
id = "flick/lua"
version = "0.1.0"
sha256 = "df5f328a67f0a5198f6f6ae007c0aaeeda218cfc7b5d60e6990f9228d5ec8087"
component = "backends/lua-component.wasm"

[target.lua]
dialect = "luajit"
format = "love"
archive = "space-swarm.love"
identity = "space_swarm"
title = "Space Swarm"
width = "800"
height = "600"
assets = ["assets"]
```

```flick
module Game.Sim exposing (ArenaBounds, arena, init_swarm, tick_swarm)

import Love.Buffer as Buffer exposing (BufferError, Soa2D)

type alias ArenaBounds = { min_x : Float; max_x : Float; min_y : Float; max_y : Float }

arena : ArenaBounds
let arena = { min_x = 0.0; max_x = 800.0; min_y = 0.0; max_y = 600.0 }

init_swarm : Unit ->{} Result BufferError Soa2D
let init_swarm () =
  match Buffer.new_soa2d 512 with
  | Err e -> Err e
  | Ok soa ->
    let _ = Buffer.soa_push soa { id = 1; x = 120.0; y = 200.0; vx = 90.0; vy = 60.0; flags = 1 }
    Ok soa

tick_swarm : Soa2D -> Float ->{} Result BufferError (Int, Float)
let tick_swarm soa dt = Buffer.soa_step_bounded soa dt arena
```

Соберите архив `.love` командой `flick build --profile release` (`dist/space-swarm.love`) и запустите модульные тесты на LuaJIT командой `flick test`.

### Пример: аддон World of Warcraft (`packages/wow`)

Подключите пакет `wow` через `git` + `subdir` и настройте метаданные `.toc` в разделе `[target.lua]`:

```toml
schema-version = 1

[project]
kind = "app"
entry = "RaidPulse.Main"

[dependencies]
wow = { git = "https://github.com/bondiano/flick-lua", tag = "v0.1.0", subdir = "packages/wow" }

[build]
environment = "lua/wow-retail"

[build.backend]
id = "flick/lua"
version = "0.1.0"
sha256 = "df5f328a67f0a5198f6f6ae007c0aaeeda218cfc7b5d60e6990f9228d5ec8087"
component = "backends/lua-component.wasm"

[target.lua]
addon-name = "RaidPulse"
addon-title = "RaidPulse"
addon-version = "0.1.0"
saved-variables = ["RaidPulseDB"]
```

```flick
module RaidPulse.Main exposing (install_player_watch)

import Ref
import Wow.Events as Events exposing (Bus)

install_player_watch : s -> Bus -> Ref Int ->{} Unit
let install_player_watch addon_scope bus aura_updates =
  Events.subscribe_unit_scoped addon_scope bus "UNIT_AURA" "player" (fun _unit ->
    Ref.update aura_updates (+ 1)
  )
```

Команда `flick build --profile release` записывает `dist/RaidPulse.toc` и упорядоченные Lua-чанки, готовые к копированию в `World of Warcraft/_retail_/Interface/AddOns/RaidPulse/`.

### Пример: встраиваемые Lua-хосты (OpenResty / Nginx, Roblox / Luau)

Для хостов за пределами LÖVE и WoW — например, **OpenResty / Nginx (`ngx_lua`)** на LuaJIT 2.1 или **Roblox / Luau** и встраиваемых C/C++-серверов игр — объявите небольшой пакет с разделом `[host]` (или напрямую опишите глобальные функции хоста) через `flick.lua-ffi` и `@export`:

```toml
# packages/openresty/flick.toml
schema-version = 1

[package]
name = "openresty"
version = "0.1.0"
flick = ">=0.5, <0.6"
when = "lua && luajit"

[package.abi]
"flick.lua-ffi" = "^0.1.0"

[project]
kind = "lib"

[host]
name = "openresty"
backend = "flick/lua"
tags = ["nginx"]
```

В OpenResty (`nginx.conf`) загрузите чанки из `dist/chunks.txt` в общую таблицу модулей `ns` внутри `init_by_lua_block` и вызывайте обработчики `@export` на каждый запрос:

```lua
-- nginx.conf: init_by_lua_block / content_by_lua_block
local ns = {}
for chunk in io.lines("/srv/app/dist/chunks.txt") do
  assert(loadfile("/srv/app/dist/" .. chunk))(nil, ns)
end

-- Inside content_by_lua_block:
ns.exports.handle_request()
```

Для песочниц без `io`/`loadfile` (например, иерархии `ModuleScript` в Roblox или встроенных игровых песочниц) упакуйте или подключайте через `require` каждый чанк модуля в детерминированном топологическом порядке из `dist/chunks.txt`, передавая общую таблицу `ns` (`chunk(nil, ns)`). Подробная настройка `nullable`, `returns multi`, `returns nil_err` и снимков глобального API хоста описана в [`docs/custom-hosts.md`](https://github.com/bondiano/flick-lua/blob/main/docs/custom-hosts.md) и [`docs/backends/lua-profiles.md`](https://github.com/bondiano/flick-lua/blob/main/docs/backends/lua-profiles.md) репозитория `bondiano/flick-lua`.

### Интерактивный Lua REPL (`flick repl`)

Внутри проекта с закреплённым `flick/lua` в `[build.backend]` (или при заданной переменной `FLICK_BACKENDS_PATH`):

```sh
flick repl --target lua
```

- `flick inspect --emit output App.Main` — просмотреть сгенерированные чанки Lua (`--profile release` для оптимизированного вывода).
- `:backend lua` — переключить активную сессию REPL на Lua 5.1 / LuaJIT с повторным воспроизведением привязок сессии.
- `:compare --backends vm,lua <expr>` — вычислить `<expr>` параллельно на `vm` и `lua`.

## HTTP-серверы на ВМ

На `--target vm` функция `Http.Server.serve` запускает слушатель, которым
владеет ВМ. Для этого нужен `flick`, собранный с Cargo-фичей `http`, которая
есть в сборке по умолчанию; `flick` без неё отклоняет программу с вызовом
`serve` ошибкой `FLICK-P012` на проверке таргета в `flick run`, `flick build`
и `flick test`, а также в `flick check` проекта с таргетом `vm`, до запуска
программы. Сервер говорит на HTTP/1.0 и HTTP/1.1 поверх TCP; HTTP/2, TLS,
потоковых тел и HTTP-клиента на ВМ пока нет.

Слушатель работает без асинхронного рантайма: поток-акцептор и до четырёх
рабочих потоков, по числу ядер машины, ждут неблокирующие сокеты стандартной
библиотеки Rust. Акцептор отдаёт каждое соединение один раз наименее
загруженному рабочему потоку. Рабочий поток читает и разбирает запросы своих
соединений и исполняет каждый в одном из двух мест:

- **На рабочей ВМ**, если ВМ сертифицирует обработчик при запуске сервера.
  Каждая функция, достижимая из обработчика, его захватов и глобалов,
  которые он читает, должна выполнять только операции, доступные рабочему
  потоку самостоятельно: среди захватов нет `Ref` и ленивых значений, а в
  коде нет `Ref`, ленивых значений, арен, сервисов хоста, консоли, часов,
  случайных чисел и окружения, таймеров, файберов, `Deferred` и эффектов
  контекста вызывающего. Тогда каждый рабочий поток загружает один и тот же
  неизменяемый снимок обработчика с сохранением алиасов в свою приватную
  кучу, один раз инициализирует глобалы, которые читает обработчик, и
  исполняет запросы по одному пачками инструкций, так что остальные его
  соединения не простаивают.
- **На ВМ, вызвавшей `serve`**, в остальных случаях. Рабочие потоки передают
  ей запросы через ограниченную очередь; она исполняет каждый на файбере, так
  что обработчик, разделяющий состояние через `Ref`, видит все запросы.

Запуск, ограничивающий топливо, стек, время или кучу, исполняет все
запросы на ВМ, вызвавшей `serve`, в пределах этих ограничений. В обоих
местах один и тот же колбэк исполняется на одном и том же запросе,
поэтому ответ не зависит от того, где он получен. Каждый запрос стартует в
эффектном контексте, в котором вызвали `serve`, а роутер передаёт
обработчику параметры пути как локальный для запроса
`Http.Router.RouteContext`. Горячая замена обработчика через
`repl --attach` переводит запросы сервера на ВМ-владельца, которая исполняет
новый код.

Соединение сохраняется между запросами HTTP/1.1, конвейерные запросы
получают ответы по порядку, и между запросами HTTP/1.0 с заголовком
`Connection: keep-alive`; простаивающее постоянное соединение остаётся
открытым, пока сервер не закроется. Лимиты слушателя:

| Лимит | Значение | Что происходит при его достижении |
| - | - | - |
| Живые соединения | 128 | Следующее соединение получает `503 Service Unavailable` и закрывается. |
| Заголовок запроса | 2 с с первого байта; для первого запроса — с открытия соединения | На неполный заголовок приходит `408 Request Timeout`, и соединение закрывается; новое соединение, которое ничего не прислало, просто закрывается. |
| Тело запроса | 10 с после заголовка | `408 Request Timeout`, затем соединение закрывается. |
| Бездействие тела | 2 с между байтами | `408 Request Timeout`, затем соединение закрывается. |
| Запросы, ждущие ВМ-владельца | 128 | Следующий запрос получает `503 Service Unavailable`. |
| Размер заголовка и тела | 64 КиБ и 16 МиБ | `400 Bad Request`, затем соединение закрывается. |

Когда scope сервера закрывается — возвратом, типизированной ошибкой или
прерыванием, — слушатель сразу перестаёт принимать соединения и читать
новые запросы. Выполняющиеся запросы завершаются в пределах
`gracefulShutdownTimeout`, по умолчанию 20 секунд, и их ответы несут
`connection: close`; простаивающие соединения закрываются, недочитанные
запросы отменяются. Когда срок истекает, всё, что ещё выполняется,
отменяется: файбер ВМ-владельца прерывается, а рабочий поток прерывает свой
колбэк между пачками инструкций, так что его фреймы разматываются и
финализаторы выполняются. Затем scope ждёт все потоки слушателя, и от
сервера не остаётся ни задач, ни потоков, ни сокетов.

`flick run --target vm` прерывает главный файбер по `SIGINT` и `SIGTERM`,
так что его scope закрываются, а их серверы останавливаются, как описано
выше; процесс завершается с кодом 130 или 143, а второй сигнал завершает его
сразу. Программа, которой больше нечего выполнять, ждёт этого сигнала, как
`Effect.never` на JS и Go.

## WebAssembly-среда выполнения ВМ (`flick-vm-wasm`)

Крейт `flick-vm` собирается под `wasm32-unknown-unknown` (как с функциями по умолчанию, так и с `--no-default-features`) без системных зависимостей ОС и нативного кодогенератора (`tokio`, `hyper`, `wasmtime`, `wasmparser`, `libffi`, `rustix` и `mio`). Крейт `flick-vm-wasm` предоставляет интерфейс `wasm-bindgen` с типами `VmSession` и `ReplVmSession` для браузеров и Node.js:

- **Образы в буферах байтов:** `load_image(bytes)` проверяет и связывает образы `.fvm` из буферов `Uint8Array`, а `save_image()` сохраняет живое состояние сессии обратно в `Uint8Array`.
- **Нативный код Движка в браузерных WebAssembly-регионах (`wasm-region-emit`):** `flick-vm-wasm` генерирует те же модули базового WebAssembly для целочисленных циклов и чистых регионов через чистый Rust `wasm-encoder` (`default-features = false`) и синхронно инстанцирует их движком `WebAssembly.Module` + `WebAssembly.Instance` браузера или Node.js после преодоления ленивого порога компиляции (модуль делит память с ВМ, работает прямо над её кучей и импортирует экспорты самой ВМ как `"flick_vm"`). Регионы включены по умолчанию (`native: true` в конфигурации сессии, переключаются через `set_native_enabled(bool)`), поддерживают `region_stats()`, `active_region_handles()`, живую инвалидацию `swap_definitions_from_image(...)`, детерминированное освобождение JS-дескрипторов через `Drop` при горячей замене, выгрузке, сбросе и завершении сессии и прозрачный откат в интерпретатор байткода Движка при провале гарда, ловушке или глубокой рекурсии.
- **Песочница и лимиты:** `VmSession` применяет те же наборы возможностей (`CapabilitySet`) и лимиты ресурсов (`fuel`, `heapBytes`, `wallTimeMs`, `maxStackDepth`), что и нативный `flick-vm`, причём `wallTimeMs` опирается на `performance.now()` в JS. По умолчанию сессия создаётся в недоверенном пресете (только чистые вычисления и консоль).
- **JS-колбэки хоста:** встраивающий код передаёт необязательные колбэки через `set_host_callbacks`: `writeStdout`, `writeStderr`, `currentTimeMillis`, `currentTimeNanos`, `monotonicTimeNanos`, `randomNext`, `envVar`, `envVars` и ограниченный возможностями `fetch` (требует `"net"`).
- **Однопоточное кооперативное пошаговое исполнение:** `start_eval(module, name, mainProtocol)` запускает вычисление, которое продвигается ограниченными квантами топлива через `step(fuel)` (возвращая `yielded`, `completed`, `limitExceeded` или `faulted`). Вызов `abandon()` чисто сворачивает открытые области видимости и исполняет финализаторы в порядке LIFO без утечки слотов кучи и без повреждения сессии для последующих вычислений.

### Операции, доступные только на нативном хосте (`wasm32`)

Поскольку на `wasm32-unknown-unknown` нет файловой системы ОС, таблицы процессов и нативных потоков, следующие возможности хоста скрыты за флагом `native-host` и недоступны на `wasm32`:

- Нативные сервисы файловой системы (`Host.File`, `Host.FileSystem`).
- Запуск дочерних процессов (`Host.Process`).
- Вызовы внешних функций через постоянный мост `HostBridge` (`ForeignCall` по-прежнему проверяет права доступа перед возвратом ошибки неподдерживаемой операции).
- Фоновые потоки задач ОС (`:bg`, `:jobs`, `:kill` в интерактивных REPL-сессиях).
- Прямое чтение переменных окружения ОС, текущего рабочего каталога и системных файлов часовых поясов TZif (чтение окружения на `wasm32` идёт только через установленные JS-колбэки `envVar`/`envVars`; без системных файлов TZif используется UTC).

Семантика ядра языка (владение, подсчёт ссылок, эффекты, файберы, области видимости, финализаторы и правила песочницы) полностью совпадает между нативным `flick-vm` и `flick-vm-wasm`; модель `flick-model` и формализация Lean в `formal/` не затрагиваются.

## Примеры миграции

### 1. Перенос устаревших настроек `[build]` и `[js]` в `[target.js]`

Устаревшие ключи в `[build]` (`emit`, `emit-dts`, `effect`, `promise-facade`, `schema-aot`, `ui`) и таблицы `[js]` / `[js.dependencies]` отклоняются с `FLICK-P057`. Замените их на `[build] target` и `[target.js]`:

Было:

```toml
[build]
emit = "ts"
emit-dts = true
effect = "effect"
promise-facade = true

[js.dependencies]
left-pad = "^1.3.0"
```

Стало:

```toml
[build]
target = "js"

[target.js]
typescript = true
declarations = true
runtime = "effect"
promise-facade = true

[target.js.dependencies]
left-pad = "^1.3.0"
```

### 2. Переключение между `rt` и `effect`

Чтобы перевести существующий проект с Effect на среду по умолчанию `rt` (или проверить совместимость до правки `flick.toml`), сначала проверьте один запуск с `--runtime rt`:

```sh
flick check --runtime rt
flick test --runtime rt
```

Когда предварительная проверка не находит достижимых привязок адаптера Effect (`FLICK-P064`), обновите `flick.toml` и оставьте `@flick-lang/runtime` в `package.json`:

```toml
[target.js]
runtime = "rt"
```

Чтобы включить адаптер Effect для проекта, использующего модули на основе Effect (например `Stream`), задайте `runtime = "effect"` и добавьте `@flick-lang/effect-ts` в `package.json`:

```toml
[target.js]
runtime = "effect"
```

### 3. Закрепление внешнего бэкенда (`[build.backend]`)

Чтобы закрепить внешний компонент бэкенда (например, `flick/lua` из [`bondiano/flick-lua`](https://github.com/bondiano/flick-lua) или собственный бэкенд, вызывающий инструмент хоста):

```toml
schema-version = 1

[project]
kind = "app"
entry = "App.Main"

[build]
environment = "lua/love"

[build.backend]
id = "flick/lua"
version = "0.1.0"
sha256 = "df5f328a67f0a5198f6f6ae007c0aaeeda218cfc7b5d60e6990f9228d5ec8087"
component = "backends/lua-component.wasm"

[target.lua]
dialect = "luajit"
```

Если внешний бэкенд объявляет шаги сборки `ToolchainStep` (например, вызывая `go` или `node`), выдайте разрешение на нужный инструмент в `[tools]`:

```toml
[tools]
"example/backend" = ["go"]
```
