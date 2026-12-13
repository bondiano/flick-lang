# Portable memory contract

Run `just memory-contract` from a checkout with the [development tools](../../CONTRIBUTING.md#setup)
and `pnpm install --frozen-lockfile`. The suite builds the CLI and host, checks the
component pins and compiles the same [Flick module](Memory.fl) offline. Each
row in [the input tables](vectors.mjs) gives two arguments and an expected
result. Independent Node tests check all four tables.

For `scan(start, end)`, the end is exclusive. The 64 bytes follow `(73 * i + 19) % 256` from `i = 0`. Count bytes at least
128, including the value at position 5. Prefixes of length 0, 16 and 64 contain
0, 7 and 28 such bytes. A rejected slice returns −1. Failure to pack or to read
inside a valid slice fails the test. The host checks empty, offset, last-byte,
reversed, negative and oversized ranges too.

The `read(capacity, index)` queries create a size at run time, initialize
`[19, 92, 165]` and take a two-element view at offset 1. One generic reader
uses the same `Fin` for both. The result is 1000 times the original element
plus the element in the view. An invisible or uninitialized element contributes
zero. Negative capacity, insufficient capacity and invalid indices give −1,
−2 and −3 respectively.

The `write(index, value)` queries start with two sevens in four slots.
An alias replaces an element or appends the next one. An invalid index or
a gap must leave the entire prefix unchanged. The result spells the snapshot
as three digits, padded on the right, with a minus sign on rejection.
Before checking both snapshots the fixture fills slot zero and calls
`LocalBuffer.build` with a writer that stores 4. It copies that value to slot
one and rejects a fill whose end would overflow. Both aliases must see the
successful edits and no partial change from the rejected fill.

The `wire(index, padding)` queries decode a fixed 16-byte packet and compare
its five fields with typed values. The encoder then writes those fields.
A separate JavaScript `DataView` checks each byte, including both byte orders
and zero padding. Nonzero alignment padding returns −2. Reading at offset
16 returns −3.

| Host | `just memory-contract smoke` in CI | Full run |
| --- | --- | --- |
| Direct Wasm core on Node and WIT component on Wasmtime | debug | debug, release |
| Compiled Go, JS RT, JS Effect | debug | debug, release |
| VM Reference and Engine with native disabled | debug | debug, release |
| VM Engine with native enabled | — | debug, release |

The smoke run takes the first six queries from each table (24 total).
Each command prints the path to
`report.json` under `target/memory-contract/`. It identifies the source, artifact,
tool versions and components. The core runner checks live objects and bytes
after every call. It counts guest allocations and linear memory growth
separately. VM counts refer to the managed heap and include the console
adapter. Allocations must balance frees. The Engine reports native loop
and region calls separately from the requested mode.

`null` means unmeasured, including physical copies without instrumentation.
Process time includes host startup. Core call time covers the calls and their
live-heap assertions after instantiation. Neither time is a CI limit.
This suite uses desktop hosts. Board measurements require their own run.

The [negative fixture](RequiresExternal.fl) passes a managed buffer to a driver
that requires external RAM. JS, Go, VM and Wasm builds must diagnose the
argument with `FLICK-T003` and leave a pre-existing output directory untouched.
The report stores the four source spans for each profile in `rejections`.
This checks the static location boundary. Actual device permissions are
tested with the host mapping API in `cargo test -p flick-vm --lib embed::memory`.

### Full run with bounded buffers

All eight host configurations passed all 47 queries in debug and release on
macOS arm64 with Flick and flick-vm 0.3.0, IR 0.25.0, Node 24.18.0, Go 1.27.5
and Wasmtime 48.0.8. The SHA-256 prefixes of the fixture and the Wasm
component were `3f505bc4001f` and `36d856c8650c`.

| Measurement across all queries | Debug | Release |
| --- | ---: | ---: |
| Core Wasm allocation requests | 12,956 | 12,956 |
| Core Wasm backing growth (bytes) | 196,608 | 196,608 |
| Core Wasm peak live payload (bytes) | 596 | 596 |
| Core Wasm retained after each call (bytes) | 0 | 0 |
| VM Reference allocations and frees | 23,114 | 22,717 |
| VM Engine allocations and frees, native off | 18,326 | 17,946 |
| VM Engine allocations and frees, native on | 12,402 | 12,125 |
| VM Engine native region calls | 9,496 | 9,507 |

These counters describe one run and set no limits.

## Проверка на русском

Установите [инструменты разработки](../../CONTRIBUTING.md#setup) и выполните
`pnpm install --frozen-lockfile`. Из корня репозитория запустите
`just memory-contract` для полной матрицы или `just memory-contract smoke`
для первых шести запросов каждого вида в debug (всего 24). Компилятор
собирает один модуль Flick с закреплёнными компонентами. В каждой строке
[таблиц](vectors.mjs) указаны два аргумента и ожидаемый ответ. Независимые
тесты Node проверяют все четыре таблицы.

В `scan(start, end)` правая граница не входит в диапазон.
В массиве из 64 байтов по формуле `(73 * i + 19) % 256` при `i` от нуля
считаются значения от 128 включительно. Для длин 0, 16 и 64 ответы равны
0, 7 и 28. Недопустимый срез даёт −1. Проверяются также пустой срез,
смещение, последний байт, перепутанные и выходящие за пределы границы.

В `read(capacity, index)` ёмкость задаётся во время исполнения. Из
инициализированного префикса `[19, 92, 165]` берётся срез длиной два со
смещением один. Одна обобщённая функция читает по одному и тому же `Fin`
из буфера и из среза. Ответ равен первому значению, умноженному на 1000,
плюс второе. Недоступные и неинициализированные элементы дают ноль.
Для отрицательной ёмкости ответ равен −1, для недостаточной — −2,
для индекса за пределами ёмкости — −3.

В `write(index, value)` из четырёх ячеек первые две содержат семёрки.
Через вторую ссылку можно заменить элемент или дописать следующий.
Пропуск позиции или выход за границы должен оставить весь префикс без
изменений. Три цифры ответа показывают снимок с дополнением нулём справа.
Минус означает отказ. Перед проверкой снимков программа заполняет нулевую
ячейку и вызывает `LocalBuffer.build` с функцией, которая записывает 4.
Затем программа копирует это значение в следующую ячейку и пробует
заполнить диапазон с переполнением. Через обе ссылки видны успешные изменения. Отклонённая
операция должна оставить ячейки нетронутыми.

В `wire(index, padding)` программа декодирует пакет из 16 байтов и сравнивает
пять полей с типизированными значениями. Затем она кодирует эти поля.
Отдельная проверка через `DataView` в JavaScript сверяет каждый байт, включая
оба порядка байтов и нулевое заполнение. Ненулевой байт выравнивания даёт
−2, чтение со смещением 16 даёт −3.

Путь к `report.json` в `target/memory-contract/` печатается в конце.
В отчёте указаны версии, хеши и профиль каждого запуска. Для Wasm Core
проверяется возврат числа живых объектов и байтов к исходным значениям
после каждого вызова. Рост линейной памяти учитывается отдельно.
VM считает выделения и освобождения в управляемой куче, включая вывод
результатов. Для Engine показаны вызовы нативных циклов и регионов.
`null` означает, что измерения нет. Время процесса включает запуск хоста,
а время вызовов Wasm Core отсчитывается после создания экземпляра.
Результаты настольной машины не описывают расход памяти платы.

[Негативный пример](RequiresExternal.fl) передаёт обычный буфер драйверу,
которому нужна внешняя RAM. Сборки для JS, Go, VM и Wasm должны указать
на аргумент с кодом `FLICK-T003` и сохранить исходное содержимое каталога
сборки. В поле `rejections` отчёта записаны четыре позиции для каждого
профиля. Права на реальный диапазон отдельно проверяет хост в тестах
`cargo test -p flick-vm --lib embed::memory`.

### Полный прогон с буферами

Все 47 запросов прошли в debug и release во всех восьми конфигурациях
на macOS arm64. Использованы Flick и flick-vm 0.3.0, IR 0.25.0, Node 24.18.0,
Go 1.27.5 и Wasmtime 48.0.8. Префиксы SHA-256 исходного модуля и компонента
Wasm — `3f505bc4001f` и `36d856c8650c`.

| Измерение за все запросы | Debug | Release |
| --- | ---: | ---: |
| Запросы на выделение памяти в Wasm Core | 12 956 | 12 956 |
| Рост линейной памяти Wasm Core, байт | 196 608 | 196 608 |
| Пик живых данных Wasm Core, байт | 596 | 596 |
| Остаток после каждого вызова Wasm Core, байт | 0 | 0 |
| Выделения и освобождения в VM Reference | 23 114 | 22 717 |
| Выделения и освобождения в VM Engine без нативного исполнения | 18 326 | 17 946 |
| Выделения и освобождения в VM Engine с нативным исполнением | 12 402 | 12 125 |
| Вызовы нативных регионов VM Engine | 9 496 | 9 507 |

Эти числа описывают один прогон и не задают лимиты.
