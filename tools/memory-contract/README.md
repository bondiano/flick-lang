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
Direct Wasm also counts every prefix from 0 to 64 bytes: `scan` matches each
`Bytes.at` at once, so all of them must take the same number of allocations.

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

[Owners.fl](Owners.fl) is a second program for storage that has an owner. It
prints ten lines, and each host's output is compared with `owners` in
[the tables](vectors.mjs):

- **Arena.** A budget of 20 bytes holds one buffer of two bytes with its
  16-byte slot. The second request is refused, takes nothing from the budget
  and leaves the first buffer readable. An index outside the buffer has no `Fin`.
- **Buffer pool.** The third request for one of two slots is `Exhausted`. A
  refused index changes neither slot. A released slot can be acquired again
  and keeps what its previous holder wrote.
- **Cancellation.** A fiber is cancelled while it holds both slots and has
  released neither. Both are free after its scope closes, and one is acquired
  and filled again.

[Instances.fl](Instances.fl) claims a static area, counts its start in it and
waits. [js.mjs](js.mjs) starts it in two workers of one Node process, stops the
first while both hold the area and starts it again. Each of the three must find
the area as the program reserved it. JavaScript needs this check because its
runs can share a process; on the other hosts a run is a process or an instance
of its own.

[NoAlloc.fl](NoAlloc.fl) counts the same prefixes and writes to a buffer of four
slots in functions marked `@no_alloc`. Direct Wasm and the Engine confirm them.
The guest counter of direct Wasm is a separate check: each call must take as
much memory for 0 bytes as for 64, and for one round of writes as for seven,
since only the setup before the marked functions allocates. The Reference tier
allocates freely and refuses to run the program.

| Host | `just memory-contract smoke` in CI | Full run |
| --- | --- | --- |
| Direct Wasm core on Node and WIT component on Wasmtime | debug | debug, release |
| The same two of `native/wasm32`, with `opt`, `llc`, `clang` and `wasm-ld` | — | debug, release |
| Compiled Go, JS RT, JS Effect | debug | debug, release |
| VM Reference and Engine with native disabled | debug | debug, release |
| VM Engine with native enabled | — | debug, release |

Direct Wasm has no arena allocator, so `Owners.fl` runs on every host but
those two. There the suite checks that the build is refused. On
`native/wasm32` its pools and arenas build, but it also waits for a `Deferred`,
which that target refuses with `FLICK-P012`. They have tests of their own in
[storage.rs](../../flick/tests/backends/llvm_wasm_migration/storage.rs).
`NoAlloc.fl` runs on Wasm core of both backends and on the Engine.

The smoke run takes the first six queries from each table (24 total).
Each command prints the path to
`report.json` under `target/memory-contract/`. It identifies the source, artifact,
tool versions and components. The core runner checks live objects and bytes
after every call. It counts guest allocations and linear memory growth
separately. VM counts refer to the managed heap and include the console
adapter. Allocations must balance frees. The Engine reports native loop
and region calls separately from the requested mode. The memory log of a VM run
adds what its storage took, by part, and the peak of the allocator; it has to
name the hash of the image and what nothing measured.

`null` means unmeasured, including physical copies without instrumentation.
Process time includes host startup. Core call time covers the calls and their
live-heap assertions after instantiation. Neither time is a CI limit.
This suite uses desktop hosts. Board measurements require their own run.

Some programs must not build. Each is diagnosed with one error at the exact
expression, and a file that was in the output directory stays as it was:

| Program | Targets | Error |
| --- | --- | --- |
| [RequiresExternal.fl](RequiresExternal.fl) passes a managed buffer to a driver that requires external RAM | JS, Go, VM, Wasm | `FLICK-T003` at the argument |
| [OverlappingLoan.fl](OverlappingLoan.fl) borrows a lease that is already lent | JS, Go, VM, Wasm | `FLICK-T135` at the second loan |
| [Owners.fl](Owners.fl) lends a pool's slot | Wasm | `FLICK-P013`, no `storage.borrow` |
| [HiddenAllocation.fl](HiddenAllocation.fl) calls a function that makes a list from a marked one | VM, Wasm | `FLICK-T145` at the call |
| [HiddenAllocation.fl](HiddenAllocation.fl), any marked function | JS, Go | `FLICK-T145` at the attribute: the engine or the Go compiler decides what goes to the heap |
| [HostStack.fl](HostStack.fl) asks for a buffer on the stack of the host | JS, Go, VM, Wasm | `FLICK-T150` at the buffer: linear memory, JavaScript locals, Go's escape analysis and VM frames do not say where it is. Only native programs for Linux do |

The report stores the source span of each in `rejections`. The first row
checks the static location boundary. Actual device permissions are
tested with the host mapping API in `cargo test -p flick-vm --lib embed::memory`.

Each result also holds `memoryReport`: what
[`flick build --memory-report`](../../docs/src/content/docs/reference/cli.md#memory-profile-and-report)
says about that very file. Its figures are exact, a limit or unknown. The
counters under `metrics` were taken during the run. The two are never added up.

The board made of software runs the same readings by scripted events:
`just embedded-test`. A test compares the counts in
[its scenarios](../../vm/embedded-test/scenarios) with the formula and the
table here. A pool that is exhausted, a wait that is cancelled and a slot that
is acquired again are in both.

### What a turn over a pool takes

Tests pin these exact counts for a pool that already exists, in debug and
release alike. A turn is one round of a loop, and the round of an empty loop is
subtracted. The slot is far larger than any other object, so a request of its
size is a new block or a copy of the slot.

| On the VM, 4,096-byte slots | Requests to the allocator, Reference | Engine, native off | VM objects, Reference | Engine | New blocks and copies |
| --- | ---: | ---: | ---: | ---: | ---: |
| `acquire`, `release` | 61 | 8 | 6 | 3 | 0 |
| `acquire`, a loan that writes one element, `release` | 146 | 18 | 17 | 7 | 0 |
| `acquire` answers `Exhausted` | 60 | 6 | 8 | 2 | 0 |

| In a host that embeds the VM, 16,384-byte slots | Requests to the allocator | Copies of the slot |
| --- | ---: | ---: |
| a host function without a lease | 13 | 0 |
| `acquire`, `release` | 66 | 0 |
| a host function gets the lease and answers at once | 84 | 1 |
| the host keeps the lease, waits and answers with `complete_lease` | 90 | 2 |
| `Exhausted`, because the host still has the slot | 65 | 0 |

A lease crosses to the host as one copy. The second is the test's: it clones the
`HostLease` to keep it. `complete_lease` writes into the slot itself.

The Go runtime allocates once for a slot it lends, the lease with the `Some`
around it, and not at all for a refusal. A release build of a loop adds nothing
to either. On JavaScript a pool lends each slot as a new lease over the one
typed array of its block, and a refusal makes no object.
Its engines count no single allocation, so how many small objects a turn makes
there is not measured.

`cargo test -p flick-vm-host --test pool_allocations`,
`cargo test -p flick-vm-c --test lease_costs`, `go test ./flickrt -run BufferPool`
in `runtime-go` and `node --test test/rt-arena.test.ts` in `runtime` repeat them.

### What a pool costs on Go

`go test ./flickrt -run '^$' -bench BufferPool` in `runtime-go` measures each
phase on its own. These are the times of one machine (Linux x86-64, Go 1.27.5)
for slots of 4,096 bytes and set no limits; the counts are exact. In a turn and
in a close every other slot is lent to a scope of its own.

| Phase | 2 slots | 1,024 slots | Allocations | Bytes |
| --- | ---: | ---: | ---: | ---: |
| reserve and fill the pool | 2.2 µs | 0.6 ms | 6 | the block, and 8 for each slot |
| take a slot and return it | 71 ns | 67 ns | 1 | 112 |
| `Exhausted` | 19 ns | 19 ns | 0 | 0 |
| the close of a scope that holds a slot, with the scope | 166 ns | 630 ns | 4 | 352 |

A lease is an object of 32 bytes of its own. One that was returned is refused
by a second `release`, also when its slot is lent again. `BufferPool.slots`
minus `BufferPool.free` is the number of leases that are out, and
`Arena.offset` is how much of the block is taken. The block stays until the
scope of the arena closes; then only Go's collector decides when the process
gives the memory back.

### What Go code takes from the heap

[Allocations.fl](Allocations.fl) has a function for each way a program may or
may not allocate. [go.mjs](go.mjs) runs every case twice with `FLICK_MEMORY`, for
1,000 and for 2,000 rounds, and divides the difference of the counted objects.
It fails when a case begins to allocate or stops. The counts are in
[the documentation](../../docs/src/content/docs/reference/codegen.md#what-is-known-about-memory-on-go).

[js.mjs](js.mjs) runs the same cases with both runtimes, with a Flick function in
place of the one of Go. The runtime counts blocks, views, leases and copies, and
only the leases of `lent` may grow with the rounds. The bytes come from V8, from
runs whose young generation is so large that nothing is collected. For a release
build on RT the check says which cases take any, because a counter that stands
still does not show it. The program also keeps four bytes of a block of a
megabyte: what the engine still holds at the end has to include all of it. The
numbers are in
[the documentation](../../docs/src/content/docs/reference/codegen.md#what-a-run-took).

Beside each count `goHeap` in the report has the values that escape to the heap
in the functions a round runs, as `go build -gcflags=-m` says of the emitted
sources. The two are different evidence:

| Case | Counted in a round | Escapes, by the compiler | Why they differ |
| --- | ---: | ---: | --- |
| `reserved`, a write and a read of a lent slot | 0 | 1 | the failure of a closed arena, a path no round takes |
| `error`, `Err` of a text | 1 | 0 | the Flick runtime joins the text |

Then the suite names the log as `measured` in `flick.toml`: the report of the
same file shows it, that of the other profile does not.

### Full run with bounded buffers

All eight host configurations passed all 47 queries in debug and release on
macOS arm64 with Flick and flick-vm 0.3.0, IR 0.25.0, Node 24.18.0, Go 1.27.5
and Wasmtime 48.0.8. The SHA-256 prefixes of the fixture and the Wasm
component were `98c4b4e2c6ee` and `3e366e1fe7d8`.

| Measurement across all queries | Debug | Release |
| --- | ---: | ---: |
| Core Wasm allocation requests | 12,956 | 12,956 |
| Core Wasm backing growth (bytes) | 196,608 | 196,608 |
| Core Wasm peak live payload (bytes) | 596 | 596 |
| Core Wasm retained after each call (bytes) | 0 | 0 |
| VM Reference allocations and frees | 23,114 | 22,717 |
| VM Engine allocations and frees, native off | 18,326 | 17,946 |
| VM Engine allocations and frees, native on | 12,402 | 12,125 |
| VM Engine native region calls | 9,667 | 9,678 |

These counters describe one run and set no limits.

### Full run with owned storage

All eight host configurations passed the 47 queries, and the six that have
arenas passed the ten lines of `Owners.fl`, in debug and release on Linux
x86-64 with Flick and flick-vm 0.4.0, IR 0.34.0, Node 24.22.3, Go 1.27.4 and
Wasmtime 48.0.8. All 18 builds that must be refused were.

| Allocations and frees in `Owners.fl` | Debug | Release |
| --- | ---: | ---: |
| VM Reference | 622 | 613 |
| VM Engine, native off | 341 | 336 |
| VM Engine, native on | 309 | 305 |

### Full run with `@no_alloc` and memory reports

All host configurations passed their queries in debug and release on Linux
x86-64 with Flick and flick-vm 0.4.0, IR 0.35.0, Node 24.22.3, Go 1.27.4 and
Wasmtime 48.0.8: 47 rows of `Memory.fl` on eight, ten lines of `Owners.fl` on
six and six rows of `NoAlloc.fl` on direct Wasm core and both modes of the
Engine. All 26 builds that must be refused were, and the Reference tier refused
`NoAlloc.fl` in both builds. The SHA-256 prefixes of `NoAlloc.fl` and the Wasm
component were `dd8c2a413dad` and `2759effd1879`.

| Release | Counted in the run | `memoryReport` |
| --- | --- | --- |
| `Memory.fl`, Wasm core | 12,841 allocation requests, 596 bytes live at the peak | 61,093 bytes of `program.wasm`, 65,536 of linear memory at the start |
| `NoAlloc.fl`, Wasm core | 294 allocation requests, 368 bytes live at the peak | 13,783 bytes of `program.wasm`, 65,536 of linear memory at the start |
| `NoAlloc.fl`, VM Engine, native off | 105 allocations and frees | 83,644 bytes of `main.fvm` |
| `NoAlloc.fl`, VM Engine, native on | 99 allocations and frees | the same image |
| `Memory.fl`, Go | unknown | 3,056,849 bytes of the executable |

The allocations of `NoAlloc.fl` belong to the setup and, on the VM, to printing
the results.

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

[Owners.fl](Owners.fl) — вторая программа, про память с владельцем. Она
печатает десять строк, вывод каждого хоста сверяется с `owners` в
[таблицах](vectors.mjs):

- **Арена.** В бюджет 20 байтов помещается один буфер из двух байтов с
  ячейкой в 16 байтов. Второй запрос получает отказ, ничего не берёт из
  бюджета и не портит первый буфер. Для индекса за границей нет `Fin`.
- **Пул буферов.** Третий запрос при двух ячейках возвращает `Exhausted`.
  Недопустимый индекс не меняет ни одну ячейку. Освобождённую ячейку можно
  получить снова, в ней остаются данные прежнего владельца.
- **Отмена.** Файбер отменяется, пока держит обе ячейки и не освободил ни
  одной. Когда его область закрывается, свободны обе, и одну из них
  программа получает и заполняет заново.

[Instances.fl](Instances.fl) занимает статическую область, отмечает в ней свой
запуск и ждёт. [js.mjs](js.mjs) запускает её в двух воркерах одного процесса
Node, останавливает первый, пока область держат оба, и запускает его снова.
Каждый из трёх запусков должен увидеть область такой, какой её зарезервировала
программа. Это проверяется для JavaScript, потому что там запуски могут делить
процесс; на остальных хостах у каждого запуска свой процесс или экземпляр.

В прямом Wasm нет аллокатора арен, поэтому там проверяется отказ сборки, а
на остальных хостах программа выполняется. На `native/wasm32` пулы и арены
этой программы собираются, но она ещё ждёт `Deferred`, а его там нет:
`FLICK-P012`. Пулы и арены проверяет отдельный набор
[storage.rs](../../flick/tests/backends/llvm_wasm_migration/storage.rs).
Полный прогон собирает остальные программы и для `native/wasm32`, ядром и
компонентом; ему нужны `opt`, `llc`, `clang` и `wasm-ld`.

[NoAlloc.fl](NoAlloc.fl) считает те же префиксы и пишет в буфер из четырёх
ячеек в функциях с пометкой `@no_alloc`. Прямой Wasm и Engine это
подтверждают. Отдельно проверяется счётчик выделений в прямом Wasm: вызов для
0 байтов должен занять столько же памяти, сколько для 64, а один круг записи —
столько же, сколько семь, ведь память берёт только подготовка до помеченных
функций. Reference выделяет память свободно и отказывается запускать такую
программу.

Путь к `report.json` в `target/memory-contract/` печатается в конце.
В отчёте указаны версии, хеши и профиль каждого запуска. Для Wasm Core
проверяется возврат числа живых объектов и байтов к исходным значениям
после каждого вызова. Рост линейной памяти учитывается отдельно.
VM считает выделения и освобождения в управляемой куче, включая вывод
результатов. Для Engine показаны вызовы нативных циклов и регионов. Журнал
памяти запуска VM добавляет, сколько взяла каждая часть её хранилища, и пик
аллокатора; он должен называть хеш образа и то, что не измерено.
`null` означает, что измерения нет. Время процесса включает запуск хоста,
а время вызовов Wasm Core отсчитывается после создания экземпляра.
Результаты настольной машины не описывают расход памяти платы.

Некоторые программы собираться не должны. Для каждой ожидается одна ошибка
точно на нужном выражении, а файл, лежавший в каталоге сборки, остаётся
прежним:

| Программа | Цели | Ошибка |
| --- | --- | --- |
| [RequiresExternal.fl](RequiresExternal.fl) передаёт обычный буфер драйверу, которому нужна внешняя RAM | JS, Go, VM, Wasm | `FLICK-T003` на аргументе |
| [OverlappingLoan.fl](OverlappingLoan.fl) занимает ячейку, которая уже отдана | JS, Go, VM, Wasm | `FLICK-T135` на втором займе |
| [Owners.fl](Owners.fl) отдаёт ячейку пула | Wasm | `FLICK-P013`, нет `storage.borrow` |
| [HiddenAllocation.fl](HiddenAllocation.fl) вызывает из помеченной функции другую, которая строит список | VM, Wasm | `FLICK-T145` на вызове |
| [HiddenAllocation.fl](HiddenAllocation.fl), любая помеченная функция | JS, Go | `FLICK-T145` на атрибуте: что попадёт в кучу, решает движок или компилятор Go |
| [HostStack.fl](HostStack.fl) просит буфер на стеке хоста | JS, Go, VM, Wasm | `FLICK-T150` на буфере: линейная память, локальные переменные JavaScript, escape-анализ Go и кадры VM не говорят, где он лежит. Это знают только нативные программы для Linux |

Позиции ошибок записаны в поле `rejections` отчёта. Права на реальный
диапазон отдельно проверяет хост в тестах
`cargo test -p flick-vm --lib embed::memory`.

В каждом результате есть и `memoryReport`: что
[`flick build --memory-report`](../../docs/src/content/docs/ru/reference/cli.md#профиль-и-отчёт-о-памяти)
говорит именно об этом файле. Его значения точные, предельные или неизвестные.
Счётчики в `metrics` сняты во время запуска. Одни с другими не складываются.

Те же показания читает плата, сделанная программой, по событиям сценария:
`just embedded-test`. Тест сверяет числа в
[её сценариях](../../vm/embedded-test/scenarios) с формулой и с таблицей
отсюда. Исчерпанный пул, отменённое ожидание и повторно взятая ячейка есть и
там, и здесь.

### Сколько берёт один круг по пулу

Тесты закрепляют эти точные числа для уже созданного пула, одинаковые в debug и
release. Круг — это один проход цикла, проход пустого цикла вычтен. Слот намного
больше любого другого объекта, поэтому запрос такого размера — это новый блок
или копия слота.

| На VM, слоты по 4096 байтов | Запросы к аллокатору, Reference | Engine без native | Объекты VM, Reference | Engine | Новые блоки и копии |
| --- | ---: | ---: | ---: | ---: | ---: |
| `acquire`, `release` | 61 | 8 | 6 | 3 | 0 |
| `acquire`, заём с записью одного элемента, `release` | 146 | 18 | 17 | 7 | 0 |
| `acquire` отвечает `Exhausted` | 60 | 6 | 8 | 2 | 0 |

| В программе, которая встраивает VM, слоты по 16 384 байта | Запросы к аллокатору | Копии слота |
| --- | ---: | ---: |
| функция хоста без аренды | 13 | 0 |
| `acquire`, `release` | 66 | 0 |
| функция хоста получает аренду и отвечает сразу | 84 | 1 |
| хост оставляет аренду себе, ждёт и отвечает через `complete_lease` | 90 | 2 |
| `Exhausted`, потому что слот ещё у хоста | 65 | 0 |

К хосту аренда приходит одной копией. Вторую делает сам тест: он клонирует
`HostLease`, чтобы оставить его себе. `complete_lease` пишет прямо в слот.

Рантайм Go делает одно выделение на выданный слот, `Some` вокруг аренды, и ни
одного на отказ. Цикл в сборке release ничего к этому не добавляет. В JavaScript
пул отдаёт каждую ячейку новым объектом поверх одного типизированного массива
своего блока, а отказ не создаёт объектов. Движки не считают отдельные
выделения, поэтому число мелких объектов за круг там не измерено.

Повторить измерения можно командами
`cargo test -p flick-vm-host --test pool_allocations`,
`cargo test -p flick-vm-c --test lease_costs`, `go test ./flickrt -run BufferPool`
в `runtime-go` и `node --test test/rt-arena.test.ts` в `runtime`.

### Что код на Go берёт из кучи

В [Allocations.fl](Allocations.fl) на каждый способ взять или не взять память
есть своя функция. [go.mjs](go.mjs) запускает каждый случай с `FLICK_MEMORY`
дважды, на 1000 и на 2000 проходов, и делит разницу посчитанных объектов. Если
случай начал или перестал выделять память, проверка падает. Сами числа —
[в документации](../../docs/src/content/docs/ru/reference/codegen.md#что-известно-о-памяти-на-go).

[js.mjs](js.mjs) запускает те же случаи с обеими средами выполнения; вместо
функции Go там функция на Flick. Среда выполнения считает блоки, представления,
заимствования слотов и копии, и с числом проходов могут расти только
заимствования в `lent`. Байты сообщает V8: в этих запусках молодое поколение
кучи так велико, что сборки мусора не бывает. Для релизной сборки с RT проверка
знает, какие случаи берут память, потому что неподвижный счётчик этого не
покажет. Программа также хранит четыре байта из блока в мегабайт: в конце движок
должен удерживать его целиком. Числа —
[в документации](../../docs/src/content/docs/ru/reference/codegen.md#сколько-взял-запуск).

Рядом с каждым числом в `goHeap` отчёта указано, сколько значений уходит в кучу
в функциях одного прохода, по словам `go build -gcflags=-m` о сгенерированном
коде. Это разные свидетельства:

| Случай | Посчитано за проход | Уходит в кучу, по словам компилятора | Почему расходятся |
| --- | ---: | ---: | --- |
| `reserved`, запись и чтение одолженного слота | 0 | 1 | ошибка закрытой арены, туда проходы не попадают |
| `error`, `Err` с текстом | 1 | 0 | текст собирает среда выполнения Flick |

Затем этот файл назван в `flick.toml` как `measured`: отчёт о том же файле его
показывает, а отчёт о другом профиле — нет.

### Полный прогон с буферами

Все 47 запросов прошли в debug и release во всех восьми конфигурациях
на macOS arm64. Использованы Flick и flick-vm 0.3.0, IR 0.25.0, Node 24.18.0,
Go 1.27.5 и Wasmtime 48.0.8. Префиксы SHA-256 исходного модуля и компонента
Wasm — `98c4b4e2c6ee` и `3e366e1fe7d8`.

| Измерение за все запросы | Debug | Release |
| --- | ---: | ---: |
| Запросы на выделение памяти в Wasm Core | 12 956 | 12 956 |
| Рост линейной памяти Wasm Core, байт | 196 608 | 196 608 |
| Пик живых данных Wasm Core, байт | 596 | 596 |
| Остаток после каждого вызова Wasm Core, байт | 0 | 0 |
| Выделения и освобождения в VM Reference | 23 114 | 22 717 |
| Выделения и освобождения в VM Engine без нативного исполнения | 18 326 | 17 946 |
| Выделения и освобождения в VM Engine с нативным исполнением | 12 402 | 12 125 |
| Вызовы нативных регионов VM Engine | 9 667 | 9 678 |

Эти числа описывают один прогон и не задают лимиты.

### Полный прогон с памятью, у которой есть владелец

Все 47 запросов прошли во всех восьми конфигурациях, десять строк
`Owners.fl` — в шести, где есть арены, в debug и release на Linux x86-64.
Использованы Flick и flick-vm 0.4.0, IR 0.34.0, Node 24.22.3, Go 1.27.4 и
Wasmtime 48.0.8. Все 18 сборок, которые должны быть отклонены, отклонены.

| Выделения и освобождения в `Owners.fl` | Debug | Release |
| --- | ---: | ---: |
| VM Reference | 622 | 613 |
| VM Engine без нативного исполнения | 341 | 336 |
| VM Engine с нативным исполнением | 309 | 305 |

### Полный прогон с `@no_alloc` и отчётами о памяти

Все конфигурации прошли свои запросы в debug и release на Linux x86-64 с Flick
и flick-vm 0.4.0, IR 0.35.0, Node 24.22.3, Go 1.27.4 и Wasmtime 48.0.8: 47 строк
`Memory.fl` на восьми, десять строк `Owners.fl` на шести и шесть строк
`NoAlloc.fl` на прямом Wasm core и в обоих режимах Engine. Все 26 сборок,
которые должны быть отклонены, отклонены, а Reference отказался запускать
`NoAlloc.fl` в обеих сборках. Начала SHA-256 у `NoAlloc.fl` и у компонента
Wasm: `dd8c2a413dad` и `2759effd1879`.

| Release | Посчитано при запуске | `memoryReport` |
| --- | --- | --- |
| `Memory.fl`, Wasm core | 12 841 запрос памяти, 596 живых байтов в пике | 61 093 байта `program.wasm`, 65 536 байтов линейной памяти на старте |
| `NoAlloc.fl`, Wasm core | 294 запроса памяти, 368 живых байтов в пике | 13 783 байта `program.wasm`, 65 536 байтов линейной памяти на старте |
| `NoAlloc.fl`, VM Engine без native | 105 выделений и освобождений | 83 644 байта `main.fvm` |
| `NoAlloc.fl`, VM Engine с native | 99 выделений и освобождений | тот же образ |
| `Memory.fl`, Go | неизвестно | 3 056 849 байтов исполняемого файла |

Выделения в `NoAlloc.fl` приходятся на подготовку, а в VM ещё и на печать
результатов.
