---
title: "Стандартная библиотека"
source_hash: "8cfccd00ebb2e1ae"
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

[Сгенерированный API пакета](../../api/) содержит публичные сигнатуры, doc comments и ссылки на исходники из `flick doc --std`.

Модули `Js.Array`, `Js.Buffer`, `Js.Shared` и `JsError` описаны в разделе о [взаимодействии с JavaScript](../ffi/).

## Язык и `std`

Пакет языка входит в компилятор, и каждый модуль видит его без всяких
зависимостей: его `Prelude` и модули `Instances`, `Row`, `Symbol`,
`Services`, `Errors`, `Record`, `Enum`, `TypeEq`, `Numeric`, `CallSite`,
`Fail`, `FuncRef`, `Flick.Defect`, `Flick.Debug`, `Flick.Seq`, `Fiber`,
`Scope`, `Layer` и `Exit`. Все остальные модули принадлежат официальным
пакетам, в том числе `std`: и `List`, `String`, `Option`, `Result`, `Int`,
`Float`, `Seq`, `NonEmpty`, `Collections`, `Validation` и `Ref`. Проекту без
`std` доступны типы и конструкторы из Prelude, такие как `List`, `Option` и
`Some`, но не `List.map` и не `identity`: обращение к ним — ошибка
`FLICK-R021`, исправление которой объявляет `std`. Вне проекта (отдельные файлы
`.fl` и REPL без манифеста) граф хоста даёт только пакет языка, `std` и
`Std.Prelude`; необязательные официальные пакеты (`stream`, `process`, `ui`,
`http`, `rpc`, `observability`, `cli`, `js`) всегда требуют проекта, который
объявляет их в `[dependencies]`.

## Prelude

| Имя | Назначение |
| - | - |
| `Eq`, `Ord`, `Hash`, `Show` | каноническое равенство, полный порядок, хеширование, представление для вывода |
| `Display` | текст для читателя, то, что подставляет дырка `\{e}` строки: `String` без кавычек |
| `Functor`, `Applicative`, `Monad` | классы для конструкторов типов `f : Type -> Type`: `map`, `pure` и `map2`, `flat_map` |
| `Alternative` | `nothing` и `or_else` |
| `from_result` | `Result (Errors e) a ->{; e} a` |
| `Failure`, `Exit`, `RawCause`, `CauseReport` | непрозрачные исходы выполнения |

## `Std.Prelude`

Проекту, который объявляет `std`, эти имена доступны в каждом модуле без
импорта, если зависимость не указывает `prelude = false`. Объявляет их модуль
`Std.Base`.

| Имя | Назначение |
| - | - |
| `Into` | `into`, преобразование без потерь в тип, которого ждёт место: `Int` в `Float` или `BigInt` |
| `Foldable`, `Traversable` | `fold` и `fold_map`, `traverse` |
| `Semigroup`, `Monoid` | `combine` и `empty` (`String`, `List a`, обёртки из `Monoids`) |
| `identity` | функция, которая возвращает свой аргумент |
| `bind`, `bind_eff` | последовательное выполнение для любой монады и для `Eff` с объединением строк |
| `parallel`, `parallel_all`, `parallel_results`, `parallel_exits`, `race_success`, `race_first`, `timeout`, `timeout_option`, `TimeoutError` | структурированная конкурентность, см. [среду выполнения](../runtime/) |
| `field`, `optional_field`, `option_as_null`, `option_as_nullish`, `on_missing`, `ignore_extra_fields`, `FieldCodec` | поля блока `codec` (`field` и `on_missing` работают и с чистыми, и с эффектными кодеками и фабриками; `field_effect` и `on_missing_effect` сохранены как устаревшие псевдонимы) |

Для `Option`, `Result`, `List`, `Seq`, `NonEmpty`, `Chunk`, `NonEmptyChunk`,
`HashMap`, `HashSet`, `Trie`, `PriorityQueue`, `OrderedMap`, `OrderedSet`,
`Bytes` и `Eff r e` определены те экземпляры перечисленных классов и
`Collections`, чьи законы они выполняют; полная иерархия, законы, матрица
экземпляров и оценки сложности приведены в разделе
[классы типов для коллекций](../collections/).

## Модули

| Модуль | Содержимое |
| - | - |
| `Collections` | общие классы возможностей коллекций (`ToSeq`, `Sized`, `Indexed`, `Keyed`, `Member`) и обобщённые операции с минимальными ограничениями (`take`, `find`, `any`, `all`, `each`, `fold`, `to_list`, `count`, `lookup_or`, `lookup_all`, `filter_members`, `all_in`, `endpoints`, `nth_from_end`); см. [классы типов для коллекций](../collections/) |
| `List` | объединённые чистые/эффектные `map`, `each`, `fold_left`, `filter`, `filter_map`, `flat_map`, а также `map_indexed`, `fold_right`, `find`, `sort` (стабильная сортировка по `Ord`), `sort_by`, `get`, `slice`, `range`, `zip`, … |
| `Seq` | ленивые последовательности, каждая итерация начинается заново: бесконечные `from`, `iterate`, `repeat`, `cycle`, `unfold`; `range`, `map`, `filter`, `flat_map`, `take`, `take_while`, `drop`, `zip`, `enumerate`, `scan`, `chunks`, `windows`, `find`, `first`, `to_list`, объединённые `fold` и `each`; `Monad` для `do`; `Stream.from_seq` превращает её в поток |
| `Monoids` | `Sum` и `Product` чисел, `First` и `Last` от `Option`, `Min` и `Max` по `Ord`: `fold_map Sum xs` говорит, как складывать числа. Обычный модуль пакета `std`: проект объявляет `std` в `[dependencies]` и пишет `import Monoids` (см. [Зависимости Flick](../project/#зависимости-flick)) |
| `Generic` | `Generic a rep` с `to_rep` и `from_rep`, который даёт типу `deriving Generic`, и его представление `Sum`, `Con`, `Field` (см. [автоматический вывод](../classes/#автоматический-вывод-экземпляров-классов)) |
| `Validation` | `Validation e a` — `Result`, у которого `map2` объединяет ошибки обоих значений через их `Semigroup`: группа `and` в `do` сообщает обо всех ошибках; `valid`, `invalid`, `from_result`, `to_result` |
| `Flick.Defect` | `defect`, останавливающая чистый код с сообщением, которое получает ближайший обработчик дефектов, как при `Int.unsafe_div` на ноль (см. [ядро](../kernel/#дефекты)) |
| `Form`, `Ui.Form` | описание формы из `deriving Form`, черновик, проверка и отправка ([Формы](../form/)) |
| `Route`, `Ui.Router` | URL типа с `deriving Url`: `print` и `parse`; `Ui.Router.request` определяет текущую страницу (см. [Маршруты](../route/)) |
| `Option`, `Result` | `map`, `bind`, `with_default` и преобразования |
| `NonEmpty` | списки как минимум с одним элементом |
| `Chunk` | последовательности для многократной конкатенации |
| `String` | `split`, `join`, `slice`, `index_of`, `to_number`, … над кодовыми единицами UTF-16 |
| `Markdown` | `to_html`: наиболее употребительные конструкции CommonMark (заголовки, абзацы, списки, цитаты, блоки кода, линии, `code`, жирный, курсив, ссылки) в HTML, где каждый текст экранирован, а ссылки ведут только на `http`, `https`, `mailto` и относительные URL, так что скрипт из исходника остаётся текстом; `escape` |
| `Int` | `to_float`, `from_float`, `truncate`, `parse`, побитовые `bit_*` и `shift_*`, проверяемые `checked_add`, `checked_div`, …, возвращающие `Result ArithmeticError Int`, и `unsafe_div`, `unsafe_rem` |
| `Float` | `strict_equal` (`===`), `same_value` (`Object.is`), округление, `parse`, `is_nan`, `is_finite`, … |
| `BigInt` | преобразования и проверяемые `divide`, `remainder` |
| `Ref` | `make`, `get`, `set`, `modify` и `same` для проверки идентичности; без `Eq` и `Hash` |
| `FuncRef` | `fun` — функция, на которую ссылается `FuncRef`: функция без захвата для хоста, который принимает обычный указатель на функцию (см. [внешние функции](../ffi/#функции-без-захвата-и-трамплины)) |
| `Redacted` | эффектные `make`, `reveal`; `show` выводит `<redacted>` |
| `BigDecimal` | десятичные числа: `from_string`, точные `add`, `subtract`, проверяемые `multiply`, `divide_to_scale` |
| `Duration` | длительности: проверяемые `nanos`, `millis`, `seconds`, `minutes`; для неограниченной длительности — явное `infinity` |
| `Bytes` | [компактные неизменяемые последовательности байтов](#компактные-байты) и преобразования для API на `List Int` |
| `Crypto` | сервис `Crypto` поверх Web Crypto (`Crypto.system`): `random_bytes`, `digest` (SHA-1, SHA-256, SHA-384, SHA-512), `hmac` поверх `digest` (RFC 2104), случайные числа, UUID и ULID; `pbkdf2` (RFC 8018), а также `hash_password` / `verify_password`: PBKDF2-HMAC-SHA256 на 600000 раундов со случайной солью, хранится как `$pbkdf2-sha256$i=<раунды>$<соль>$<хеш>` в URL-safe base64, проверка за постоянное время |
| `Jwt` | JSON Web Token с подписью HMAC-SHA256 (`alg` `HS256`): `sign` и `verify` над JSON-кодеком утверждений; `verify` отвергает другой `alg`, неверную подпись и просроченный токен (по значению `exp`) ошибкой `JwtError` (`Malformed`, `BadSignature`, `Expired`); `now` и `expires_in` дают `iat` и `exp` в секундах от эпохи |
| `EqHash`, `HashSet`, `HashMap` | хеш-коллекции, сохраняющие своё свидетельство |
| `Loop` | `loop` над `Step` и `Trampoline` для чистой рекурсии без переполнения стека |
| `Host` | шесть сервисов хоста `Console`, `Clock`, `Random`, `Environment`, `Arguments` и `Process`, их наборы `Live` (все шесть) и `BrowserLive` (первые три) и доверенные живые слои `console`, `clock`, `random`, `environment`, `arguments`, `process`, `live` и `browser_live`, которые выбирает вход; см. [Явные зависимости от хоста](../services/#явные-зависимости-от-хоста) |
| `Platform` | `stdout_line`, `stderr_line`, `stdout_write` через `Host.Console`, `args` через `Host.Arguments`, `env` через `Host.Environment` |
| `Log` | сервис `Log` с `info`, `warn`, `error`, `debug`; `from_console` делает слой `Log` из слоя `Host.Console`, а `Log.console`, сделанному из `Host.console`, ничего не нужно |
| `File` | сервис `FileSystem`: `open_scoped`, `read_all`, `read_text`, `write_text` и `File.node` |
| `ChildProcess` | дочерние процессы: команда `Command` (`make`, `set_cwd`, `set_env`, `set_stdin`, `prefix`, `pipe_to`, `inherit_output`) выполняется до конца через `string`, `lines` и `exit_code` или запускается `spawn` как `Process` scope'а, всё через `Host.Process`, с `stdout`, `stderr`, `output_string`, `output_lines`, `wait`, `is_running`, `kill` и `kill_with` |
| `Resource` | `own` для значения класса `Close`, которое область закрывает один раз с исходом тела, и `make`, который получает значение, освобождаемое областью с этим исходом (а `Scope.defer` — для очистки без значения), см. [resources.md](../resources/); `acquire_release` с передачей ресурса владельцу области и `bracket` |
| `Events` | политики `queue` и супервизор `log_failures` |
| `Ui.Core`, `Ui.Node`, `Ui.Browser` | программа MVU, дерево узлов и подключение к браузеру ([Интерфейсы](../ui/)) |
| `Sql`, `Database` | типизированные запросы PostgreSQL и сервис `Database`, см. [запросы SQL](../sql/) |
| `Rpc` | типизированные удалённые вызовы: процедуры с кодеками, группы, серверы и клиенты поверх HTTP, WebSocket, TCP и стандартных потоков, см. [типизированные RPC](../rpc/) |
| `Metric`, `Tracer` | метрики реестра программы и спаны вокруг её задач, см. [наблюдаемость](../observability/) |
| `Otlp`, `Prometheus`, `DevTools` | куда уходят спаны, записи журнала и метрики: коллектор OTLP, маршрут Prometheus, Effect DevTools, см. [наблюдаемость](../observability/) |
| `Fiber`, `Failure`, `Exit`, `RawCause` | дочерние задачи области и исходы выполнения |
| `Test`, `Gen` | тесты и генераторы, см. ниже |
| `Schedule` | расписания для `Effect.repeat` и `Effect.retry`: `recurs`, `spaced`, `exponential`, `fibonacci`, `up_to`, `while`, `tap`, … |
| `Effect` | операции над задачами, дополняющие встроенные возможности языка: `retry` (только типизированные ошибки), `repeat`, `schedule`, `sleep`, … |

### Другие модули

Каждый из этих модулей описан в своём исходнике в
`packages/<пакет>/src/`, в соответствующем
[официальном пакете исходников](../project/#зависимости-flick).
Например, `Clock` находится в `std`, `Stream` — в `stream`, а `HttpApi` — в `http`:

| Модуль | Содержимое |
| - | - |
| `Clock`, `Random` | чтение времени через `Host.Clock` по часам файбера, которые `Test.clock_test` делает виртуальными, и случайные числа через `Host.Random`; `Random.with_seed` повторяет числа задачи |
| `DateTime` | моменты времени в UTC или в часовом поясе с проверяемыми конструкторами; `now`, `is_past` и `is_future` читают `Host.Clock`, `now_in_current_zone` — ещё и `CurrentTimeZone` |
| `Config`, `ConfigProvider` | конфигурация, читаемая по пути: `Config.get` читает текущий `ConfigProvider` (из `ConfigProvider.layer`), а без него — `ConfigProvider.from_env` над переменными, которые перечисляет `Host.Environment.vars`, как и `ConfigProvider.layer_add`, `Cli.run` и экспортёры `Otlp`; `get_with` берёт этот запасной провайдер из собственной функции |
| `Console`, `Logger`, `LogLevel`, `ErrorReporter` | `log`, `info` и `debug` в stdout, `warn` и `error` в stderr через `Host.Console`, обработка каждого сообщения лога, уровни лога, упорядоченные по важности, и куда сообщаются необработанные сбои |
| `Cause` | построение, комбинирование и разбор причины сбоя поверх непрозрачного `Failure e` |
| `Cron` | множества моментов времени, при необходимости в часовом поясе; `Schedule.cron` работает по ним |
| `ByteSize` | точное неотрицательное число байт в десятичных или двоичных единицах |
| `Cache` | значения по ключу, вычисляемые по требованию не более одного раза одновременно на ключ, с ёмкостью и временем жизни |
| `Semaphore`, `PartitionedSemaphore` | разрешения, ограничивающие число одновременно выполняемых задач; разделённый семафор честно делит пул между ключами |
| `PubSub` | сообщения, доставляемые каждому подписчику; подписка принадлежит `scope` |
| `SynchronizedRef`, `SubscriptionRef` | ссылки, обновления которых могут выполнять задачи; вторая публикует каждое новое значение |
| `FiberHandle`, `FiberMap` | не больше одного потомка за раз или одного на ключ, во владении `scope` |
| `LayerMap`, `LayerRef` | слои, собираемые при первом использовании и разделяемые, пока используются: по ключу или один обновляемый слой |
| `ExecutionPlan` | шаги, каждый из которых предоставляет сервисы задачи; пробуются по порядку до первого успеха |
| `Request`, `RequestResolver` | запросы, на которые резолвер отвечает пакетами |
| `Scheduler` | очерёдность выполнения файберов |
| `Sink`, `ChannelSchema` | потребители потока и каналы, декодирующие или кодирующие каждый фрагмент кодеком |
| `Stream.Keyed` | отобранные по условию строки, их число и суммы, обновляемые по изменениям отдельных ключей |
| `Tx`, `TxRef`, `TxQueue`, `TxPriorityQueue`, `TxPubSub`, `TxHashMap`, `TxHashSet`, `TxChunk`, `TxDeferred`, `TxSemaphore`, `TxReentrantLock`, `TxSubscriptionRef` | транзакционные значения, которые читаются и меняются внутри `Tx.atomically` |
| `Order`, `Equivalence`, `Predicate`, `Filter`, `Function` | порядки, эквивалентности, предикаты, фильтры и вспомогательные функции как значения |
| `Combiner`, `Reducer` | способы объединить два значения, а с начальным значением — свернуть список |
| `Optic` | линзы, призмы и другие оптики, которые читают часть структуры и пересобирают её |
| `Graph`, `Trie`, `HashRing` | неизменяемые графы с алгоритмами, словари со строковыми ключами и поиском по префиксу, согласованное хеширование на взвешенные узлы |
| `PriorityQueue` | неизменяемая очередь с приоритетами для чистых алгоритмов: первым выходит наименьший приоритет, равные — в порядке вставки |
| `OrderedMap`, `OrderedSet` | персистентные словари и множества в порядке `Ord` с обходом по возрастанию и диапазонами ключей с включёнными границами |
| `JsonPatch`, `JsonPointer` | разница двух значений JSON (RFC 6902) и JSON Pointer (RFC 6901) |
| `Net` | сетевые адреса и записи DNS как JSON |
| `Terminal`, `PlatformError` | терминал как сервис и сбои платформенных сервисов |
| `Formatter`, `Inspectable` | текстовая и JSON-форма инертных данных |
| `Version` | версия Effect, на которой работает программа |

У каждого экспорта закреплённой версии Effect есть обёртка или другое
явно записанное решение в манифесте. Это проверяет линтер;
см. [покрытие Effect](../runtime/#покрытие-effect).

## Группировка соседних элементов

`List.group_on key xs` начинает новую группу при смене ключа. Функция сохраняет
порядок элементов и возвращает список непустых групп. Экземпляр `Eq` нужен
только для ключа. Пустому списку соответствует `[]`.

+```flick
import NonEmpty

type alias Row = { article_id : Int; tag : String }

rows : List Row
let rows = [
  { article_id = 2; tag = "b" },
  { article_id = 2; tag = "a" },
  { article_id = 1; tag = "c" },
  { article_id = 2; tag = "d" },
]

groups : List (List String)
let groups = rows |> List.group_on .article_id |> List.map (NonEmpty.to_list >> List.map .tag)
```

Здесь `groups` равен `[["b", "a"], ["c"], ["d"]]`. Последняя строка начинает
новую группу, хотя её ключ уже встречался. Для своего правила сравнения
используйте `List.group_with`. Чтобы собрать все строки с одинаковым строковым
ключом в одном поле записи только для чтения, используйте `List.group_by`.

## Функции уровня типов

Core даёт программам уровня типов библиотеку обычных `type let`, которые
вычисляются везде, где записан тип (см. [функции уровня типов](../syntax/)).
Каждая рекурсия в ней передаёт при каждом вызове меньшую часть одного
аргумента, а аргумент вычисляется, только когда тело его использует.

- `Row`: `Not`, `And`, `Or`, `Xor` и `If` над `Truth`, а также `Compose`.
  `And No t` — это `No`, даже когда `t` неизвестно.
- `List`:
  - свёртки и отображения: `Map`, `FoldLeft`, `FoldRight`, `MapIndexed`,
    `FlatMap`;
  - форма списка: `Reverse`, `Repeat`, `Drop`, `Append`, `Concat`, `Length`;
  - поиск: `Filter`, `Find`, `Any` и `All` (`Any` и `All` останавливаются
    на первом решающем элементе);
  - `ZipWith`, который останавливается на коротком списке;
  - сетки: `Chunks` (`Chunks 0` даёт `[]`, последняя группа хранит
    остаток), `Rectangular` и `Transpose`, который обрезает неровную сетку
    по самой короткой строке;
  - конечные множества со структурным сравнением: `Contains`, `Dedup`,
    `Union`, `Intersection`, `Difference`. Сравнение с неизвестным
    элементом ждёт.
- `List` для текста:
  - `Chars` разбивает символ на скаляры Unicode;
  - `ParseNat` даёт точное значение строки из цифр ASCII либо
    `Err EmptyLine` или `Err (NotADigit c)`;
  - `SplitOn` сохраняет каждый сегмент;
  - `ParseLines` сохраняет пустую строку внутри отчёта и отбрасывает строку
    после завершающего перевода строки.
- `Result`: вид `Outcome e a = Ok a | Err e` с `Map` и `Traverse`, который
  возвращает первую ошибку слева.
- `Symbol`: аналоги функций `String`. Каждая функция на уровне типов значит
  то же, что одноимённая функция во время выполнения.
  - Регистр:
    - `Upper` и `Lower` работают по тем же таблицам Unicode, что
      `String.to_upper` и `String.to_lower`: `Upper "straße"` равно
      `"STRASSE"`, а заглавная сигма в конце слова становится `ς`;
    - `Capitalize` и `Uncapitalize`.
  - Длина и поиск: `Length`, `IndexOf` и `Slice` считают кодовые единицы
    UTF-16, как `String`: `Length "🙂"` равно `2`. Ещё `StartsWith`,
    `EndsWith`, `Contains` и `CodePoint`.
  - Части: `Split` и `Join`, `ReplaceAll`, `Trim`, `TrimStart` и `TrimEnd`
    (пробельные символы те же, что у `String.trim`), `Repeat`, `PadStart` и
    `PadEnd`.
  - `Reverse` переставляет скаляры; в `String` такой функции нет.
    `FromChars` обратна `List.Chars`.

  Символ не может содержать одиночный суррогат. Поэтому позиция внутри
  пары скаляра выше U+FFFF даёт `FLICK-T096`. Это касается `Slice`,
  пустого разделителя в `Split` и `ReplaceAll` и заполнения, которое
  `PadStart` разрезает.

```flick
import Result exposing (Outcome(..))
import List exposing (NatError(..))

type Parsed (r : Outcome NatError (List Nat)) = Parsed

first_error : Parsed (Result.Traverse List.ParseNat [['1'], [], ['2']]) -> Parsed (Err EmptyLine)
let first_error p = p
```

## Числа

`Ord Float` задаёт полный порядок: `-Infinity` < конечные числа < `Infinity` <
`NaN`. Нули с разными знаками равны, как и все значения NaN.
Поэтому `List.sort` помещает `NaN` в конец.
Операторы `<`, `<=`, `>`, `>=` сохраняют семантику JS.

`BigDecimal.divide_to_scale scale mode dividend divisor` вычисляет
частное с `scale` знаками после десятичной точки, используя коэффициенты
типа BigInt. Глобальная настройка точности не нужна:

| `mode` | `5 / 2` | `-5 / 2` | `11 / 4` | `-11 / 4` |
| - | - | - | - | - |
| `TowardZero` | 2 | -2 | 2 | -2 |
| `Floor` | 2 | -3 | 2 | -3 |
| `Ceiling` | 3 | -2 | 3 | -2 |
| `HalfEven` | 2 | -2 | 3 | -3 |
| `HalfAwayFromZero` | 3 | -3 | 3 | -3 |
| `Exact` | `DecimalError` | `DecimalError` | `DecimalError` | `DecimalError` |

Если делитель нулевой или масштаб не является безопасным целым числом,
функция тоже возвращает `DecimalError`. Вызовы `Duration.millis (-1)`,
`Duration.millis Float.nan` и преобразование с переполнением дают
`Err (DurationError …)`. Неограниченная длительность задаётся как
`Duration.infinity`; для неё `Duration.to_millis` возвращает `None`.

## Компактные байты

`Bytes.Bytes` занимает один байт на элемент в средах выполнения JS и Go.
`Bytes.empty` — пустая последовательность, а `Bytes.length` считает байты.
`Bytes.at` принимает индекс с нуля. `Bytes.slice start end` принимает
полуоткрытый диапазон байтов. Обе операции возвращают `None` при выходе
за границы. Пустой диапазон в пределах границ даёт `Some Bytes.empty`.

`Bytes.from_list` копирует `List Int` и возвращает
`Err (Bytes.ByteOutOfRange index value)` для первого числа вне `0..255`.
`Bytes.to_list` создаёт новый список. Срезы могут использовать общую закрытую
память. Она остаётся неизменяемой, и API не даёт к ней изменяемого доступа.
На JS и Go срез удерживает всю эту память, даже если сам он короткий. На VM
срез короче половины этой памяти — копия, поэтому короткий срез не удерживает
длинное значение.

Для UTF-8 используйте `Bytes.encode_utf8` и `Bytes.decode_utf8`. Декодер
возвращает `None` для некорректного UTF-8 и сохраняет метку порядка байтов.
`Bytes.encode_base64url` выдаёт текст без заполнителя, а
`Bytes.decode_base64url` принимает текст с корректным заполнителем или без него.
`Bytes.equal_constant_time` проверяет каждый байт, если длины совпадают.

`Bytes.from_string`, `Bytes.to_string`, `Bytes.to_base64url`,
`Bytes.from_base64url` и `Bytes.equal` продолжают принимать или возвращать
`List Int`. Используйте `from_list` и `to_list` на границах с существующими
бинарными API.

## Хеш-коллекции

`HashSet w a` или `HashMap w k v` хранит свидетельство равенства и хеширования,
с которым создана коллекция. Идентичность этого свидетельства `w` входит
в тип коллекции. Вызов `HashSet.empty` использует канонические экземпляры
классов (`w` — это `EqHash.Canonical`). Вызов `EqHash.with eq
hash body` создаёт свидетельство с новой идентичностью и передаёт его в `body`.
Из `body` нельзя вернуть само свидетельство или значение, в типе которого упоминается его идентичность.
`HashMap.from_seq` и `HashSet.from_seq` один раз обходят конечную
последовательность без промежуточного списка, а `to_seq` возвращает
ленивый перезапускаемый обход как источник для `for`.

Вставка и поиск используют свидетельство самой коллекции. Вызов `HashSet.union`
для множеств с разными свидетельствами приводит к ошибке типов.
Перед объединением нужно перевести множество на другое свидетельство
с помощью `HashSet.rehash witness set`.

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

`stdout` и `stderr` процесса — это pipe. Оба target ограничивают буфер
непрочитанного вывода и дренируют его в `wait` и `exit_code`:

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
или который он собирает вручную:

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

| Функция | Тест |
| - | - |
| `Test.test name check` | чистый тест: `check ()` возвращает `Assertion` |
| `Test.expect actual \|> Test.to.equal expected`, `to.be_true`, `to.be_greater_than`, `to.contain`, `to.fail_with` | сопоставитель для значения `actual`, который проваливает тест с `AssertionFailed`, если оно не подходит; `to.equal` показывает построчный diff длинных значений (см. [тестирование](../testing/#утверждения)) |
| `Test.effect_test name task` | выполняет задачу в собственной области, которая владеет полученными ресурсами, с живыми сервисами хоста, которые переживают эту область: полученные ресурсы могут пользоваться ими при освобождении; `Test.check` завершает задачу с ошибкой, если утверждение не выполнено |
| `Test.clock_test name task` | как `effect_test`, но на собственных часах, которые начинаются с 0 и идут только от `Test.adjust duration` и `Test.set_time millis`: сон, таймаут или расписание повторов ждут виртуального времени, так что тест часового backoff проходит сразу |
| `Test.property name gen check` | выполняет `check` на 100 значениях `gen`, полученных из начального значения генератора данного запуска; `Gen.function result` (для аргумента с `Hash`) порождает чистые функции, нужные законам над функциями |
| `Test.group name tests` | добавляет `name >` перед именами из `tests` |
| `Test.skip test`, `Test.only test` | тест и каждый тест внутри него, пропущенные или помеченные `only` (см. [тестирование](../testing/#полные-имена-skip-и-only)) |
| `Test.before_all task`, `before_each`, `after_each`, `after_all` | хук группы или модуля, в списке которых он стоит, выполняемый вокруг тех их тестов, которые выбрал запуск (см. [тестирование](../testing/#хуки)) |
| `Test.timeout millis test` | тест и каждый тест внутри него без собственного таймаута, получающие `millis` на хуки `before_each` и тело (см. [тестирование](../testing/#таймауты)) |
| `Test.case_name name index parts` | имя случая `index` блока `test.each "name"`: `name [index]` или имя, где `{0}`…`{n}` заменены на `parts` |
| `Test.serial test` | тест и каждый тест внутри него, выполняемые по одному, в том числе при `--jobs` |
| `Test.fixture key init`, `Test.shared key init`, `Test.share fixture`, `Test.use fixture` | фикстура каждого теста или общая для запуска группы, в списке которой она стоит через `share`, и её `Lazy` для кода, который её использует: во что разворачивается `fixture` набора (см. [тестирование](../testing/#фикстуры)) |
| `Fixture.cleanup release value` | `value`, которое `release` освобождает, когда закрывается область создавшей его фикстуры |
| `Test.suite name layer specs` | тесты, совместно использующие сервисы, созданные `layer`: он строится один раз перед первым запущенным из них и освобождается после последнего — `beforeAll` и `afterAll` набора; каждый `Test.it name task` — это `effect_test` с сервисами слоя, а ошибка построения слоя приводит к сбою каждого из них |

Набор сквозных тестов один раз запускает то, что им нужно, например базу
в контейнере, и шлёт запросы в собственный роутер сервера через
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
что работает на всех платформах. Следующий запуск начинается только после
завершения текущего.
