# Аппликативный обход для `List` и `Option` (`traverse-a`)

Импортируемая библиотека на Flick с классом `TraversableA` и методом
`traverse_a` для `List` и `Option`, а также клиентское приложение импорта
накладной, которое использует один и тот же валидатор строки и один и тот же
обход в двух режимах: с накоплением всех ошибок через `Validation` и с возвратом
ошибок первой ошибочной строки через `Result`.

В отличие от `Prelude.traverse`, принимающего функцию со строкой эффектов Flick,
`TraverseA.traverse_a` работает с произвольным `Applicative f`.

| Часть | Где |
| - | - |
| Манифест библиотеки (`kind = "lib"`, `name = "traverse-a"`, `version = "0.1.0"`) | `library/flick.toml` |
| Класс `TraversableA` и инстансы для `List` и `Option` | `library/src/TraverseA.fl` |
| Юнит- и property-тесты (строки накладной, сохранение порядка, законы тождества и композиции) | `library/test/TraverseATest.fl` |
| Манифест приложения с зависимостью `traverse-a = { path = "../library" }` | `app/flick.toml` |
| Приложение импорта накладной для `Validation`, `Result`, `Option` и пустого списка | `app/src/Import.fl` |
| Ожидаемый вывод `stdout`, общий для VM, JS и Go | `expected.stdout` |

## Запуск из корня репозитория

Подготовьте [сборку из исходников](../../README.md#build-from-source):
закреплённый тулчейн Rust, Node.js, pnpm и Go (для цели Go):

```sh
cargo build -p flick

# Проверка и тесты библиотеки (VM, JS, Go)
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick check --project examples/traverse-a/library --warnings-as-errors --offline
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick test --project examples/traverse-a/library --target vm --offline --seed 7
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick test --project examples/traverse-a/library --target js --offline --seed 7
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick test --project examples/traverse-a/library --target go --offline --seed 7

# Приложение импорта накладной (VM, JS, Go)
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick run --project examples/traverse-a/app --target vm --offline
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick run --project examples/traverse-a/app --target js --offline
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick run --project examples/traverse-a/app --target go --offline

# Сборка платформонезависимого архива исходников Flick
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick pack --project examples/traverse-a/library --target vm --offline --out-dir examples/traverse-a/dist
```

Для запуска цели JS в чистом рабочем дереве один раз соберите пакеты JS-рантайма:

```sh
pnpm install --frozen-lockfile
pnpm -C runtime build
pnpm -C packages/effect-ts build
```

Запуск `app` печатает [`expected.stdout`](expected.stdout) одинаково на VM, JS
и Go:

```text
Err ["line 7: missing SKU", "line 7: units must be positive", "line 9: units must be positive"]
Err ["line 7: missing SKU", "line 7: units must be positive"]
Ok (Some { sku = "PEN", units = 2 })
Ok None
Ok []
```

## `Validation` против `Result`

- В контексте `Validation (List String)` вызов `traverse_a validate_line sample`
  накапливает ошибки всех строк в исходном порядке: обе ошибки строки 7 и ошибку
  количества на строке 9.
- В контексте `Result (List String)` вызов
  `traverse_a (validate_line >> Validation.to_result) sample` возвращает обе
  ошибки первой некорректной строки (строки 7), поскольку `validate_line`
  собирает ошибки строки до преобразования в `Result`. Это задаёт возвращаемое
  значение; строгая свёртка по-прежнему может вычислять последующие колбэки.
- Для `Option` корректная строка даёт `Ok (Some { sku = "PEN", units = 2 })`,
  отсутствующая строка — `Ok None`, а пустой список `List` — `Ok []`.

## Упаковка и подключение архива

Команда `flick pack --project library --target vm --offline --out-dir ./dist`
создаёт архив `traverse-a-0.1.0.tgz` с файлами `package/flick.toml` и
`package/src/TraverseA.fl`. Другой проект может распаковать архив и подключить
его через `traverse-a = { path = "../package" }` (либо установить через
`flick add traverse-a --url <url> --sha256 <sha>`), а затем собрать и запустить
на VM, JS или Go.

## Тесты

`library/test/TraverseATest.fl` проверяет:

- `List`: пустой список (`Ok []`), сохранение порядка элементов на корректных
  строках и в многозначном аппликативе `List`, накопление ошибок строк 7, 7 и 9
  в `Validation` и возврат ошибок строки 7 в `Result`.
- `Option`: корректная строка (`Ok (Some { sku = "PEN"; units = 2 })`),
  отсутствующая строка (`Ok None`) и ошибки некорректной строки.
- Законы `TraversableA`: закон тождества (`Identity`) и закон композиции
  (`ComposeOption` с `Validation (List String)`, `ComposeResult` с `Option`)
  юнит- и property-тестами для `List` и `Option`.
