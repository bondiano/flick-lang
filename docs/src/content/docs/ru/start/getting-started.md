---
title: Начало работы
description: Установите инструменты, создайте приложение и запустите его.
source_hash: "b50e01479661915e"
---

## Установка

Для локального приложения нужны компилятор Flick, Node.js 24.18 или новее
и pnpm. В macOS и Linux последний релиз ставится в `~/.local/bin` одной
командой:

```sh
curl -fsSL https://flick-lang.dev/install.sh | sh
flick --version
```

Архив релиза включает официальные пакеты стандартной библиотеки в каталоге
`seed/`, а установщик заполняет локальное хранилище пакетов и один раз
проверяет `std`, чтобы первая фраза REPL или сборка сразу работали без сети.

Чтобы обновить `flick` и `flick-vm` вместе, выполните `flick upgrade` из любого
каталога. Если в вашей версии компилятора этой команды ещё нет, запустите
установщик повторно, чтобы получить релиз с её поддержкой.

Для установки через Homebrew выполните `brew install bondiano/tap/flick`, для
обновления — `brew upgrade bondiano/tap/flick`. Можно также скачать
архив `flick` для своей платформы со страницы
[релизов](https://github.com/bondiano/flick-lang/releases) или
[собрать его из исходников](#из-исходников).

В Windows распакуйте `.zip` и добавьте каталог с `flick.exe` в `PATH`.

Официальные пакеты этого выпуска уже входят в архив релиза, поэтому отдельные
файлы и проекты на этих пакетах работают без сети и без `git`.
`git` в `PATH` и доступ к github.com нужны только для загрузки `git`-зависимостей
или версий официальных пакетов, которых нет в `seed/`. Рабочая копия
репозитория или переменная `FLICK_STD_PATH` с путём к `packages/std` подменяют
официальные пакеты локально, а зависимостям по пути сеть не нужна.

Проект закрепляет версию pnpm в `package.json`, и `flick install` ничего не
меняет, если `pnpm --version` выдаёт другую. Включите нужную командой
`corepack prepare pnpm@12.16.1 --activate` (эту версию записывает `flick new`;
если в `package.json` указана другая, подставьте её) или установите через
`npm install --global pnpm@12.16.1`. Команда `flick doctor` показывает
найденные версии рядом с теми, что нужны проекту.

### Непрерывная интеграция

Репозиторий работает и как GitHub Action: он скачивает архив релиза, сверяет его
`.sha256` и добавляет `flick` в `PATH` для остальных шагов задачи.

```yaml
- uses: actions/checkout@v7
- uses: bondiano/flick-lang@main # закрепите тег релиза, в котором есть action
  with:
    version: latest # или v0.1.0
- run: flick --version
```

### Из исходников

Версию Rust задаёт `rust-toolchain.toml` в корне репозитория:

```sh
git clone https://github.com/bondiano/flick-lang
cd flick-lang
cargo build --release -p flick
./target/release/flick --version
```

Собранный так компилятор берёт `std` из этой копии репозитория, поэтому
оставьте её там, где собирали, или укажите её каталог `packages/std` в
`FLICK_STD_PATH`.

## Первая программа

Самая маленькая программа печатает строку:

```flick
module Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line "Hello from Flick"
```

`->{Host.Console}` показывает, что эффектная функция `main` требует консоль, в
которую пишет `Platform.stdout_line`; саму консоль предоставляет `flick run`.
Привязки `foreign` по-прежнему принимаются на веру: подробности есть в разделе
[Зачем Flick](../why/#ограничения).

## Проект

Flick компилирует код в ES-модули JavaScript. Они работают в собственной среде
выполнения Flick (`@flick-lang/runtime`), а зависимости устанавливаются через
pnpm. Создайте проект и запустите его:

```sh
flick new my-app
cd my-app
flick install
flick run
```

`flick new` создаёт `flick.toml`, `package.json` с закреплённой версией
среды выполнения, `src/App/Main.fl`, подключаемый из него модуль
`src/App/Greeting.fl` и тест `test/App/GreetingTest.fl`:

```flick
module App.Main exposing (main)

import App.Greeting exposing (greet)
import Host

run : Unit ->{Host.Arguments, Host.Console} Unit
let run () =
  let name = Host.Arguments.args () |> List.head |> Option.with_default "world"
  Host.Console.stdout_line (greet name)

main : Unit ->{IO; AppError} Unit
let main () = provide (Layer.merge Host.arguments Host.console) { run () }
```

Функция `run` указывает, какие сервисы `Host` ей нужны, а `main` передаёт их
рабочие слои, поэтому тест может вызвать `run` со своими реализациями.
Команда `flick run -- Ada` выводит `Hello, Ada!`.

Первый вызов `flick new` или первая сборка скачивает выбранный официальный
бэкенд (это отдельный файл релиза, он не встроен в компилятор) и закрепляет его
в `flick.lock`; дальнейшие сборки работают без сети.

Шаблоны предоставляет выбранный бэкенд или сторонний пакет:

```sh
# Выбрать шаблон JavaScript-бэкенда по умолчанию (app, cli, fullstack, lib, plugin)
flick new my-cli --template cli

# Создать проект под Go (app, cli, lib, plugin; без package.json, нужен Go в PATH)
flick new my-go-app --target go --template app

# Создать проект из стороннего пакета шаблонов (путь, URL tar.gz + --sha256 или git + --tag)
flick new my-starter --from ./my-template-pkg --template starter
flick new my-starter --from https://example.com/starter.tgz --sha256 <64-hex> --template starter

# Добавить проект в существующий непустой каталог, сохранив уже имеющиеся файлы
flick init --target go --template lib
```

Если передать неподдерживаемый `--template`, компилятор выдаст `FLICK-P060` со
списком доступных шаблонов этого источника. Флаг `--from` проверяет источники
так же, как `flick add`, и закрепляет пакет в `flick.lock`.

Для проверки типов без запуска выполните `flick check`. Команда
`flick build` сохраняет JavaScript в `dist/`, а `flick test` запускает
тесты из каталога, указанного в настройках проекта. Во время разработки
используйте `flick dev`: она пересобирает и перезапускает приложение
после изменений. Все команды описаны в
[справочнике командной строки](../../reference/cli/).

Файл `AGENTS.md` в проекте предназначен для код-агентов: в нём указано, где
искать синтаксис и API Flick, и что перед завершением работы нужно выполнить
`flick fmt`, `flick check --warnings-as-errors` и `flick test`.

Следующий шаг — [спроектировать программу с эффектами](../../handbook/designing-with-effects/):
отделить логику поиска пользователей от внешних вызовов и предоставить
разные сервисы в приложении и его тестах.

## На веб-странице

В Astro и Vite модули `.fl` можно импортировать через `@flick-lang/astro`:
плагин собирает каждый импортированный `.fl` командой `flick build`. Пакет
опубликован в npm и версионируется вместе с компилятором, а его
[исходники](https://github.com/bondiano/flick-lang/tree/main/tools/astro-flick)
лежат в репозитории Flick. Поместите `.fl` внутрь проекта Flick: конфигурация
нового проекта по умолчанию использует RT, как и импорт ниже.

```js
// astro.config.mjs
import flick from "@flick-lang/astro";

export default defineConfig({ integrations: [flick()] });
```

```astro
<div id="app"></div>
<script>
  import { runMain } from "@flick-lang/runtime/rt";
  import { main } from "../app/Main.fl";

  runMain(main);
</script>
```

[Песочница](../../play/) на этом сайте устроена так же: это модуль на Flick с
представлением `ui`, а ваш код проверяет и компилирует WebAssembly-версия
компилятора. На вкладке JavaScript видно сгенерированный код для отладочного
или релизного профиля.
