# Portable memory contract

Run `just memory-contract` from a checkout with the [development tools](../../CONTRIBUTING.md#setup)
and `pnpm install --frozen-lockfile`. The suite builds the CLI and host, checks the
component pins and compiles the same [Flick module](Memory.fl) offline. Each
line in [the input table](vectors.mjs) gives the start, exclusive end and expected
result. An independent Node test checks the table.

The 64 bytes follow `(73 * i + 19) % 256` from `i = 0`. Count bytes at least
128, including the value at position 5. Prefixes of length 0, 16 and 64 contain
0, 7 and 28 such bytes. A rejected slice returns −1. Failure to pack or to read
inside a valid slice fails the test. The host checks empty, offset, last-byte,
reversed, negative and oversized ranges too.

| Host | `just memory-contract smoke` in CI | Full run |
| --- | --- | --- |
| Direct Wasm core on Node and WIT component on Wasmtime | debug | debug, release |
| Compiled Go, JS RT, JS Effect | debug | debug, release |
| VM Reference and Engine with native disabled | debug | debug, release |
| VM Engine with native enabled | — | debug, release |

The smoke run uses the first six queries. Each command prints the path to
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

### First full run

On macOS arm64 at base `394c471db`, Flick and flick-vm 0.3.0, IR 0.25.0,
Node 24.18.0, Go 1.27.5 and Wasmtime 48.0.8 passed all 12 queries in every
row above. Debug and release gave the same counters on this host. Core Wasm
made 981 guest allocation requests, grew by 196,608 bytes, peaked at 368 live
payload bytes and retained zero after each call. Reference made 819 managed
allocations and Engine made 597 with either setting. Native Engine recorded
1,141 region calls. These observations describe one run, with no budget implied.

## Проверка на русском

Установите [инструменты разработки](../../CONTRIBUTING.md#setup) и выполните
`pnpm install --frozen-lockfile`. Из корня репозитория запустите
`just memory-contract` для полной матрицы или `just memory-contract smoke`
для шести первых диапазонов в debug. Компилятор собирает один модуль Flick
с закреплёнными компонентами. Каждый запуск сверяется с [таблицей](vectors.mjs)
из начала, исключающей правой границы и ожидаемого ответа.

В массиве из 64 байтов по формуле `(73 * i + 19) % 256` при `i` от нуля
считаются значения от 128 включительно. Для длин 0, 16 и 64 ответы равны
0, 7 и 28. Недопустимый срез даёт −1. Проверяются также пустой срез,
смещение, последний байт, перепутанные и выходящие за пределы границы.

Путь к `report.json` в `target/memory-contract/` печатается в конце.
В отчёте указаны версии, хеши и профиль каждого запуска. Для Wasm Core
проверяется возврат числа живых объектов и байтов к исходным значениям
после каждого вызова. Рост линейной памяти учитывается отдельно.
VM считает выделения и освобождения в управляемой куче, включая вывод
результатов. Для Engine показаны вызовы нативных циклов и регионов.
`null` означает, что измерения нет. Время процесса включает запуск хоста,
а время вызовов Wasm Core отсчитывается после создания экземпляра.
Результаты настольной машины не описывают расход памяти платы.


В первом полном прогоне на macOS arm64 с базовой ревизией `394c471db`
использованы Flick и flick-vm 0.3.0, IR 0.25.0, Node 24.18.0, Go 1.27.5
и Wasmtime 48.0.8. Все 12 запросов прошли во всех режимах. В debug и
release счётчики совпали. В Wasm Core зарегистрирован 981 запрос на выделение,
рост памяти на 196 608 байт, пик в 368 живых байт и ноль оставшихся байт
после каждого вызова. В Reference было 819 выделений, в Engine при обеих
настройках — 597. При включённом нативном исполнении Engine зарегистрировал
1 141 вызов региона. Эти числа описывают один прогон.
