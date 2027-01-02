---
title: "Стандартная библиотека"
source_hash: "aad6d9e761b92192"
---

Стандартная библиотека написана на Flick и использует адаптер среды выполнения
(см. [Функции высшего порядка и обход коллекций](../../spec/04-higher-order/), [Schema и стандартные типы данных](../../spec/07-schema/), [CLI компилятора](../cli/)).
Её модули распределены по официальным пакетам исходников, которые проект
объявляет в `[dependencies]` (см. [Зависимости Flick](../project/#зависимости-flick)).
Модуль сначала импортирует такой модуль, а затем обращается к нему по
полному имени (`import Duration`, затем `Duration.seconds`), или импортирует
из него отдельные имена, как из любого другого модуля
(`import File exposing (FileSystem, OpenError)`). Полное имя без импорта —
ошибка `FLICK-R022`, безопасное исправление которой добавляет импорт. Без
импорта доступны модули, которые открывает `Std.Prelude` (`List`, `String`,
`Option`, `Result`, `Int`, `Float` и `Seq`), и собственные модули языка
(`Scope`, `Layer`, `Fiber`, `Exit`), а код, который порождают `deriving` или
блок, обращается к нужным ему модулям и без импорта. Имена из Prelude
доступны в каждом модуле без квалификатора, а в проекте, который объявляет
`std`, — и имена из `Std.Prelude`.
Сервис или тип, объявленный в программе, затеняет операции одноимённого
встроенного модуля: если объявлен `service Log`, то `Log.write` —
операция этого сервиса.

Сигнатуры в библиотеке дословно совпадают со спецификацией.
Это проверяет `flick-core/tests/stdlib_signatures.rs`.

[Сгенерированный API пакета](../../api/) — полный справочник по всем модулям `core`, `std` и других официальных пакетов: с кликабельными сигнатурами, таблицами `Instances`/`Implementors`, поиском по символам и сигнатурам типов и проверяемыми примерами из `flick doc --std`.

Модули `Js.Array`, `Js.Buffer`, `Js.Shared` и `JsError` описаны в разделе о [взаимодействии с JavaScript](../ffi/).

## Язык и `std`

Пакет языка (`core`) входит в компилятор, и каждый модуль видит его без
объявления зависимостей: его [Prelude](../../api/prelude/) и модули
[Instances](../../api/instances/), [Row](../../api/row/), [Symbol](../../api/symbol/),
[Services](../../api/services/), [Errors](../../api/errors/), [Record](../../api/record/),
[Enum](../../api/enum/), [TypeEq](../../api/typeeq/), [Numeric](../../api/numeric/),
[CallSite](../../api/callsite/), [Fail](../../api/fail/), [FuncRef](../../api/funcref/),
[Flick.Defect](../../api/flick.defect/), [Flick.Debug](../../api/flick.debug/),
[Flick.Seq](../../api/flick.seq/), [Local.Array](../../api/local.array/),
[Fiber](../../api/fiber/), [Scope](../../api/scope/), [Layer](../../api/layer/) и
[Exit](../../api/exit/). Все остальные модули принадлежат официальным пакетам,
в том числе `std`: `List`, `String`, `Option`, `Result`, `Int`, `Float`, `Seq`,
`NonEmpty`, `Collections`, `Validation` и `Ref`.

Проекту без `std` доступны типы и конструкторы из Prelude, такие как `List`,
`Option` и `Some`, но не `List.map` и не `identity`: обращение к ним — ошибка
`FLICK-R021`, исправление которой объявляет `std`. Вне проекта (отдельные файлы
`.fl` и REPL без манифеста) граф хоста даёт только `core`, `std` и
`Std.Prelude`; необязательные официальные пакеты (`stream`, `http`, `ui`, `cli`,
`rpc`, `machine`, `process`, `observability`, `js`, `vm-host`, `device`,
`plugin-sdk`) всегда требуют проекта, который объявляет их в `[dependencies]`.

## Prelude

Каждый модуль видит [Prelude](../../api/prelude/) без импорта:

| Имя | Назначение |
| - | - |
| `Eq`, `Ord`, `Hash`, `Show` | каноническое равенство, полный порядок, хеширование, представление для вывода |
| `Display` | текст для читателя, то, что подставляет дырка `\{e}` строки: `String` без кавычек |
| `Functor`, `Applicative`, `Monad` | классы для конструкторов типов `f : Type -> Type`: `map`, `pure` и `map2`, `flat_map` |
| `Alternative` | `nothing` и `or_else` |
| `from_result` | `Result (Errors e) a ->{; e} a` |
| `Failure`, `Exit`, `RawCause`, `CauseReport` | непрозрачные исходы выполнения |

## `Std.Prelude`

Проекту, который объявляет `std`, имена из [Std.Prelude](../../api/std.prelude/)
доступны в каждом модуле без импорта, если зависимость не указывает
`prelude = false`. Объявляет их модуль [Std.Base](../../api/std.base/).

| Имя | Назначение |
| - | - |
| `Into` | `into`, преобразование без потерь в тип, которого ждёт место: `Int` в `Float` или `BigInt` |
| `Foldable`, `Traversable` | `fold` и `fold_map`, `traverse` |
| `Semigroup`, `Monoid` | `combine` и `empty` (`String`, `List a` и обёртки из [Monoids](../../api/monoids/)) |
| `identity` | функция, которая возвращает свой аргумент |
| `bind`, `bind_eff` | последовательное выполнение для любой монады и для `Eff` с объединением строк |
| `parallel`, `parallel_all`, `parallel_results`, `parallel_exits`, `race_success`, `race_first`, `timeout`, `timeout_option`, `TimeoutError` | структурированная конкурентность, см. [среду выполнения](../runtime/) |
| `field`, `optional_field`, `option_as_null`, `option_as_nullish`, `on_missing`, `ignore_extra_fields`, `FieldCodec` | поля блока `codec` (`field` и `on_missing` работают и с чистыми, и с эффектными кодеками и фабриками) |

Для `Option`, `Result`, `List`, `Seq`, `NonEmpty`, `Chunk`, `NonEmptyChunk`,
`HashMap`, `HashSet`, `Trie`, `PriorityQueue`, `OrderedMap`, `OrderedSet`,
`Bytes` и `Eff r e` определены те экземпляры перечисленных классов и
[Collections](../../api/collections/), чьи законы они выполняют; полная
иерархия, законы, матрица экземпляров и оценки сложности приведены в разделе
[классы типов для коллекций](../collections/).

## Модули

Полный каталог по пакетам и тематическим категориям открывается на
[портале API](../../api/) (или напрямую на страницах
[core](../../api/packages/core/) и [std](../../api/packages/std/)).

| Область | Ключевые модули |
| - | - |
| Ядро языка и типы | [Prelude](../../api/prelude/), [Row](../../api/row/), [Symbol](../../api/symbol/), [Record](../../api/record/), [Numeric](../../api/numeric/), [Enum](../../api/enum/), [TypeEq](../../api/typeeq/), [FuncRef](../../api/funcref/), [Scope](../../api/scope/), [Layer](../../api/layer/), [Fiber](../../api/fiber/), [Exit](../../api/exit/), [Local.Array](../../api/local.array/), [Flick.Defect](../../api/flick.defect/) |
| Прелюдия и алгебра | [Std.Prelude](../../api/std.prelude/), [Monoids](../../api/monoids/), [Order](../../api/order/), [Equivalence](../../api/equivalence/), [EqHash](../../api/eqhash/), [Predicate](../../api/predicate/), [Optic](../../api/optic/), [Generic](../../api/generic/), [Loop](../../api/loop/) |
| Числа и случайность | [Bool](../../api/bool/), [Int](../../api/int/), [Int8](../../api/int8/)…[UInt64](../../api/uint64/), [Float](../../api/float/), [Float32](../../api/float32/), [BigInt](../../api/bigint/), [BigDecimal](../../api/bigdecimal/), [ByteSize](../../api/bytesize/), [Random](../../api/random/) |
| Текст и форматирование | [String](../../api/string/), [RegExp](../../api/regexp/), [Markdown](../../api/markdown/), [Formatter](../../api/formatter/), [Inspectable](../../api/inspectable/) |
| Коллекции | [Collections](../../api/collections/), [List](../../api/list/), [NonEmpty](../../api/nonempty/), [Seq](../../api/seq/), [Chunk](../../api/chunk/), [HashMap](../../api/hashmap/), [HashSet](../../api/hashset/), [OrderedMap](../../api/orderedmap/), [OrderedSet](../../api/orderedset/), [PriorityQueue](../../api/priorityqueue/), [Trie](../../api/trie/), [Graph](../../api/graph/), [HashRing](../../api/hashring/) |
| Поток, ошибки и эффекты | [Option](../../api/option/), [Result](../../api/result/), [Validation](../../api/validation/), [Failure](../../api/failure/), [Cause](../../api/cause/), [Effect](../../api/effect/), [ExecutionPlan](../../api/executionplan/), [Context](../../api/context/), [LayerMap](../../api/layermap/), [LayerRef](../../api/layerref/), [Resource](../../api/resource/), [Request](../../api/request/), [RequestResolver](../../api/requestresolver/) |
| Конкурентность, файберы и STM | [Ref](../../api/ref/), [Atomic](../../api/atomic/), [SynchronizedRef](../../api/synchronizedref/), [SubscriptionRef](../../api/subscriptionref/), [Deferred](../../api/deferred/), [Latch](../../api/latch/), [Semaphore](../../api/semaphore/), [Queue](../../api/queue/), [PubSub](../../api/pubsub/), [Cache](../../api/cache/), [Pool](../../api/pool/), [FiberHandle](../../api/fiberhandle/), [FiberMap](../../api/fibermap/), [Parallel](../../api/parallel/), [Tx](../../api/tx/) (`Tx*`) |
| Память, байты и буферы | [Bytes](../../api/bytes/), [Buffer](../../api/buffer/), [Buffer.Local](../../api/buffer.local/), [Buffer.Stack](../../api/buffer.stack/), [BufferPool](../../api/bufferpool/), [Arena](../../api/arena/), [OwnedArray](../../api/ownedarray/), [MutableArray](../../api/mutablearray/) |
| Время и расписания | [Clock](../../api/clock/), [Duration](../../api/duration/), [DateTime](../../api/datetime/), [Cron](../../api/cron/), [Schedule](../../api/schedule/) |
| Схемы, кодеки, JSON, FLN и SQL | [Schema](../../api/schema/), [Codec](../../api/codec/), [Json](../../api/json/), [JsonPointer](../../api/jsonpointer/), [JsonPatch](../../api/jsonpatch/), [JsonSchema](../../api/jsonschema/), [Route](../../api/route/), [Fln](../../api/fln/), [Sql](../../api/sql/), [Database](../../api/database/), [Database.Migrate](../../api/database.migrate/) |
| Криптография и безопасность | [Crypto](../../api/crypto/), [Jwt](../../api/jwt/), [Redacted](../../api/redacted/) |
| Платформа, хост, ввод-вывод и логи | [Host](../../api/host/), [Platform](../../api/platform/), [File](../../api/file/), [FileSystem](../../api/filesystem/), [Path](../../api/path/), [Net](../../api/net/), [Console](../../api/console/), [Terminal](../../api/terminal/), [ConfigProvider](../../api/configprovider/), [Log](../../api/log/), [Logger](../../api/logger/), [Metric](../../api/metric/), [Tracer](../../api/tracer/) |
| Тестирование | [Test](../../api/test/), [Fixture](../../api/fixture/), [Gen](../../api/gen/), [Check](../../api/check/), [Arbitrary](../../api/arbitrary/) |
| Необязательные пакеты | [stream](../../api/packages/stream/), [http](../../api/packages/http/), [ui](../../api/packages/ui/), [cli](../../api/packages/cli/), [rpc](../../api/packages/rpc/), [machine](../../api/packages/machine/), [process](../../api/packages/process/), [observability](../../api/packages/observability/), [js](../../api/packages/js/), [vm-host](../../api/packages/vm-host/), [device](../../api/packages/device/), [plugin-sdk](../../api/packages/plugin-sdk/) |

Детали по отдельным модулям — `List.group_on`, функции уровня типов из `Row`
и `Symbol`, режимы округления `BigDecimal`, хранение срезов `Bytes`,
хеширование паролей `Crypto` и проверка `Jwt` — находятся прямо на страницах
этих модулей в [API](../../api/). У каждого экспорта закреплённой версии Effect
есть обёртка или явно записанное решение в манифесте, которое проверяет линтер;
см. [покрытие Effect](../runtime/#покрытие-effect).

## Хеш-коллекции

[HashSet](../../api/hashset/) (`HashSet w a`) и [HashMap](../../api/hashmap/)
(`HashMap w k v`) хранят свидетельство равенства и хеширования, с которым
создана коллекция, и его идентичность `w` входит в тип коллекции.
Вызов `HashSet.empty` использует канонические экземпляры классов (`w` — это
`EqHash.Canonical`). Вызов `EqHash.with eq hash body` из
[EqHash](../../api/eqhash/) создаёт свидетельство с новой идентичностью и
передаёт его в `body`, откуда нельзя вернуть ни само свидетельство, ни значение,
в типе которого оно упоминается. `HashMap.from_seq` и `HashSet.from_seq` один
раз обходят конечную последовательность без промежуточного списка, а `to_seq`
возвращает ленивый перезапускаемый обход как источник для `for`.

Вставка и поиск используют свидетельство самой коллекции. Вызов `HashSet.union`
для множеств с разными свидетельствами приводит к ошибке типов: перед
объединением переведите множество на другое свидетельство через
`HashSet.rehash witness set`.

```flick
import EqHash
import HashSet

case_blind : Int
let case_blind =
  EqHash.with
    (fun a b -> String.to_lower a == String.to_lower b)
    (fun s -> hash (String.to_lower s))
    (fun witness -> HashSet.size (HashSet.insert "ADA" (HashSet.insert "ada" (HashSet.with witness))))
```

## Дочерние процессы

`stdout` и `stderr` процесса — это pipe (см. [ChildProcess](../../api/childprocess/)
в пакете `process`). Оба target ограничивают буфер непрочитанного вывода и
дренируют его в `wait` и `exit_code`:

| | JS-target (Node) | Go-target |
| - | - | - |
| до `wait` / чтения | Node ставит поток на паузу при заполнении буфера pipe (~64 КиБ) | `outputQueue` буферизует до 64 КиБ на поток, затем тормозит запись |
| при `wait` / `exit_code` | параллельно дренирует `stdout`/`stderr` и возвращает код без deadlock | сбрасывает буфер и входящий вывод (`drain()`), возвращая код без роста памяти |

Примеры:

```flick
import Host
import PlatformError
import ChildProcess

// a. spawn и только wait: 1 МиБ, который никто не читает
waits : Unit ->{Host.Process, Async; PlatformError.PlatformError} Int
let waits () = scope {
  let p = ChildProcess.spawn (ChildProcess.make "sh" ["-c", "head -c 1048576 /dev/zero"])
  ChildProcess.wait p // JS: 0; Go: 0 (непрочитанный вывод дренируется)
}

// b. exit_code команды с большим выводом: так же
chatty : Unit ->{Host.Process, Async; PlatformError.PlatformError} Int
let chatty () =
  ChildProcess.exit_code (ChildProcess.make "sh" ["-c", "head -c 1048576 /dev/zero"]) // JS: 0; Go: 0

// c. бесконечный непрочитанный вывод (`yes`): до `wait` ограничен ~64 КиБ;
//    во время `wait` оба target дренируют вывод в ограниченной памяти до `kill` или закрытия scope
```

Читайте вывод дочернего процесса (`stdout`, `stderr`, `string`, `lines`) или
перенаправьте его через `inherit_output` — оба target ведут себя одинаково.
На rt это собственные границы рантайма: `ChildProcess` не требует адаптера, а
столбец JS-target выше описывает поведение rt.
Поведение закреплено тестом `tests/run/stdlib/process/wait_large_output.fl` и
`TestChildProcessUnreadOutputDoesNotBlock` в `runtime-go/flickrt/process_test.go`.

## Тесты

Модуль из корневого каталога тестов экспортирует `tests : List Test.Test`,
который объявляют блоки `suite` и `test` (см. [тестирование](../testing/))
или который собирается вручную через [Test](../../api/test/),
[Fixture](../../api/fixture/) и [Gen](../../api/gen/):

```flick
module Test.Text exposing (tests)

import Test
import Gen

tests : List Test.Test
let tests =
  [
    Test.test "trims" (fun () -> Test.equal "a" (String.trim " a ")),
    Test.effect_test "reads" (task { Test.check (Test.equal 1 1) }),
    Test.property "reverse twice" (Gen.list 10 (Gen.int 0 9)) (fun xs ->
      Test.equal xs (List.reverse (List.reverse xs))),
    Test.group "numbers" [Test.test "adds" (fun () -> Test.equal 2 (1 + 1))],
  ]
```

Полный список конструкторов (`test`, `effect_test`, `clock_test`, `property`,
матчеры `expect`, хуки, фикстуры, `suite` и `it`) приведён на странице
[Test](../../api/test/). Набор сквозных тестов один раз запускает общие
сервисы в слое и шлёт запросы в собственный роутер сервера через
`HttpApi.Inject.call` (см. [HttpApi](../http-api/#клиенты-и-документы)):

```flick
# import Conduit.Api as Api
# import Conduit.Server.App as Server
# import Conduit.Server.Postgres as Postgres
# import Conduit.Server.ApiTest exposing (send, at, ada)
# import Crypto
# import Test
#
# let example = task {
let services = Layer.merge Postgres.layer (Layer.merge (Server.keys "test") Crypto.system)

tests : List Test.Test
let tests = [
  Test.suite "the API" services [
    Test.it "signing up answers a token" (task {
      let user = (send (at None () { user = ada }) Api.Public.endpoints.register).user
      Test.check (Test.is_true "a token" (user.token != ""))
    }),
  ],
]
# ()
# }
```

Так `examples/conduit/server/test` проверяет API RealWorld; его PostgreSQL
запускается из Flick через `ChildProcess`.

`flick test` собирает проект вместе с корневым каталогом тестов в `.flick/test/`
и запускает все тесты. Полное имя теста имеет вид `Module > group > name`.

| Параметр | Значение |
| - | - |
| `--filter <text>` | только тесты, полное имя которых содержит `text` |
| `--jobs <n>` | не более `n` тестов одновременно, по умолчанию `1` |
| `--seed <n>` | начальное значение генераторов; неудачный запуск выводит использованное значение |
| `--reporter human\|json` | отчёт со строкой для каждого теста и сводкой либо один объект JSON |
| `--watch` | повторный запуск при изменении файла проекта |
| `--target js\|go` | запуск на Node или одним исполняемым файлом Go, `.flick/test/flick-test`; по умолчанию по `build.target` |

Результат каждого теста — `passed` или `failed`. При сбое указываются место
объявления (`Module:line`, захватываемое через `CallSite` в `Test.test`,
`Test.effect_test`, `Test.clock_test`, `Test.property` и `Test.it`; печатается
под сбоем в человекочитаемом отчёте и передаётся полем `"place"` в
`--reporter json`) и причина: `assertion`, `failure` (типизированная ошибка),
`defect`, `cleanup` (область теста не закрылась корректно; даже если тело
выполнилось успешно, тест считается неудачным) или `interrupted`.
Код завершения — `0`, если прошли все тесты, иначе `1`.

Сигнал SIGINT прерывает выполняемые тесты. Каждый из них закрывает свою область
до завершения средства запуска. В режиме `--watch` изменение файла останавливает
текущий запуск тем же способом: наблюдатель закрывает stdin средства запуска,
что работает на всех платформах. Следующий запуск начинается только после этого.
