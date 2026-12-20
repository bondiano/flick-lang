---
title: "Схемы и кодеки"
source_hash: "f295fc3bd93f144c"
---

Схема описывает структуру значений типа и доступна во время выполнения.
Кодек задаёт формат передачи данных и преобразует представление в этом
формате в значения программы и обратно (см. [Schema и стандартные типы данных](../../spec/07-schema/)).
Схемы и кодеки — значения программы. Их можно создавать из объявлений типов,
с помощью DSL или библиотечных комбинаторов.

Если декодирование не удалось, ошибка `SchemaError` содержит список проблем
`{ message; path }`. В нём есть пути к проблемным значениям, но никогда нет
самих входных данных.

## Уточнённые типы

```flick
import Checks

refined type Port = Float where fun n -> n > 0 && n < 65536
  deriving Eq, Schema

refined type Email = String where Checks.email
  deriving Eq, Hash, Schema
```

Уточнённый тип — отдельный номинальный тип. В него входят значения базового
типа, которые проходят предикат — чистую функцию с результатом `Bool`.
Конструктора, который программа могла бы назвать, у него нет. Вместо него
доступны функции `T.parse : U -> Result SchemaError T`, `T.value : T -> U` и
сам предикат `T.check : U -> Bool`.
С `deriving Schema` также появляется JSON-кодек `T.json`.
Во время выполнения значение представлено так же, как значение базового типа,
а другой модуль видит тип непрозрачным.

`refined type` — объявление плагина `std`: он пишет тип и его функции обычным
кодом языка, и `flick expand` его показывает. Слово `refined` не
зарезервировано.

Вызов `T.parse` с константой проверяется при компиляции, если компилятор
может выполнить предикат. Это возможно для известных функций из `Checks`
(`Checks.email`, `Checks.non_empty`, `Checks.positive`) и для `fun`,
тело которой сворачивается в литерал после подстановки константы вместо
параметра. Если константа не проходит проверку, возникает `FLICK-D006`.

### Доказательство уточнения

`T.prove v` создаёт значение `T` там, где компилятор доказывает, что
проверка выполняется для `v`: без `Result` и без повторного запуска
проверки. Во время выполнения это конструктор типа, поэтому `v`
вычисляется один раз.

```flick
refined type Port = Float where fun n -> n > 0 && n < 65536

refined type Positive = Float where fun n -> n > 0

as_port : Float -> Option Port
let as_port n = if n > 0 && n < 65536 then Some (Port.prove n) else None

positive_port : Port -> Positive
let positive_port p = Positive.prove (Port.value p)
```

Компилятор доказывает проверку из фактов пути к `T.prove`:

- условие охватывающего `if` — истинное в `then` и ложное в `else`, а также
  левая часть `&&` (истинная) или `||` (ложная);
- `T.check v`, вернувший `true`, или вызов той же функции, которую называет
  проверка, например `Checks.email v`: компилятор её не выполняет, а
  переиспользует результат;
- инвариант другого уточнённого значения: `Port.value p` больше 0 и меньше
  65536;
- сравнения `<`, `<=`, `>`, `>=` значения `Int` или `Float` с литералом и
  `==` с литералом.

Факт относится к одному значению: к имени, связанному один раз через `let`
или параметром, или к другому имени, которое `let` связывает с ним.
Затеняющее имя — другое значение, у переменной `let mut` фактов нет, а тело
`fun` или `task` начинается без фактов. Арифметика не читается: `x > 0`
ничего не говорит о `x + 1`, которое может переполниться. NaN при сравнении с
любым числом даёт `false`, поэтому `not (x <= 0)` не доказывает `x > 0`.

```flick fail T077
refined type Port = Float where fun n -> n > 0 && n < 65536

incomplete : Float -> Option Port
let incomplete n = if n > 0 then Some (Port.prove n) else None
```

`FLICK-T077` называет то, что не установлено, здесь `n < 65536`; значение
может пройти проверку, и `Port.parse n` проверит его во время выполнения.
`FLICK-T078` — проверка, которая по фактам не проходит. `T.prove` — не
функция: названная отдельно, переданная или сохранённая, она даёт
`FLICK-T079`. У типа с параметрами или с базой, отличной от `Int`, `Float`,
`String` и `Bool`, нет `T.prove`. Гарантия действует в пределах собственного
кода Flick: функция `foreign` или `unsafe`-схема всё ещё может создать
значение, не проходящее проверку.

Модуль, импортирующий `T`, доказывает `T.prove` так же: проверку несёт
интерфейс модуля `T`, поэтому после её изменения доказательства проверяются
заново везде, где доказывается `T`.

## Автоматический вывод схем

`deriving Schema` создаёт схему, доступную через `T.schema`. Её пишет на Flick
плагин `std` комбинаторами `Schema` из таблицы ниже; `flick expand` её
показывает:

| Объявление | Схема |
| - | - |
| `type Shape = …`, псевдоним записи или кортежа, `type error` | `Schema Shape` |
| `type Tree a = …` | `Schema a -> Schema (Tree a)` |
| `type alias PairOf f = { count : f Float }` | `(forall a. Schema a -> Schema (f a)) -> Schema (PairOf f)` |
| фантомный параметр, который не используется в представлении типа | схема параметра всё равно нужна |
| перечисление, `untagged type Method = Get = "GET" \| …` | `Schema Method`, в формате передачи — его литералы |

```flick
# type Tree a = Leaf | Node (Tree a) a (Tree a)
#   deriving Schema
#
tree_schema : Schema a -> Schema (Tree a)
let tree_schema = Tree.schema
```

Для каждого поля должна быть схема. Поддерживаются примитивы, `List`,
`Option`, `Result`, `Redacted`, кортежи и закрытые записи из таких типов,
параметры типа и типы, у которых тоже есть `deriving Schema`. Псевдоним
модуля раскрывается; тип другого модуля, в том числе псевдоним, называет
свою схему, поэтому тоже выводит `Schema`. Ссылки на типы того же модуля
раскрываются лениво, поэтому поддерживаются рекурсивные и взаимно
рекурсивные типы.

Для функции, `Ref`, ресурса с областью владения или описания для среды
выполнения (`Eff`, `Layer`, кодека) схемы нет. В таком случае `std/D001`
указывает путь к полю, например `Session.handler`. Выражение `T.schema`
для типа без `deriving Schema` приводит к `FLICK-D001`.

Внешняя форма перечисления — его литерал, `"GET"`; JSON Schema перечисляет
их как `{ "enum": ["GET", …] }`. `deriving Schema { wire = "tag" }`
сохраняет форму вариантного типа, `{ "_tag": "Get" }`. Литерал, которого
перечисление не знает, не декодируется. `Open t b` из модуля `Open` его
сохраняет: `Open.parse` даёт `Known` со значением перечисления или
`Unknown` с литералом, `Open.value` — литерал любого из них, а
`Open.schema Schema.string` декодирует любой литерал.

```flick
# import Open exposing (Open)
# untagged type Method = Get = "GET" | Post = "POST"
#   deriving Show, Schema
#
methods : Schema (Open Method String)
let methods = Open.schema Schema.string
```

Комбинаторы, которые используются при автоматическом выводе схем, — значения `Schema`; ими может
пользоваться и программа:

| Комбинатор | Схема |
| - | - |
| `Schema.int`, `Schema.number`, `Schema.string`, … | примитив |
| `Schema.unsafe_record [Schema.field "x" s, …]` | запись, поля в порядке меток |
| `Schema.unsafe_tuple [Schema.item s, …]` | кортеж |
| `Schema.unsafe_adt "Shape" [Schema.unsafe_case Circle [Schema.item s], …]` | тип-сумма, конструкторы — значения |
| `Schema.suspend "T" (fun _ -> s)` | ссылка с именем `T` в JSON Schema, создаётся при первом использовании |
| `Schema.recursive "T" (fun self -> s)` | рекурсивный тип, `self` — ссылка на него |
| `Schema.unsafe_unboxed s`, `Schema.unsafe_refined "T" known s T.parse` | `unboxed type` и уточнённый тип |
| `Schema.enum Schema.string`, `Schema.unsafe_enum_tags Schema.string [("Get", Get), …]` | перечисление, в формате передачи — литералы или `{ "_tag" }` |

Что части `unsafe_`-комбинатора — части его типа, никто не проверяет: вывод
пишет их под сигнатурой схемы.

## Класс типов Serializable

`Schema.Serializable a` связывает тип с его каноническим структурным
свидетелем `Schema a` через `schema_of : Schema a`. `std` предоставляет
экземпляры для скалярных типов (`Unit`, `Bool`, `Int`, `Float`, `BigInt`,
целых чисел фиксированной ширины и `Float32`, `String`, `Duration`,
`BigDecimal`) и стандартных контейнеров (`List`, `Option`, `Result`, `Chunk`,
`NonEmptyChunk`, `NonEmpty`, `Validation`, `OrderedMap`, `OrderedSet`, `Trie`
и обёрток из `Monoids`), поэтому обобщённый код может требовать сохраняющие
сериализуемость контейнеры через квантифицированные ограничения:

```flick
import Schema exposing (Serializable)
import Codec
import Json

round_trip_json :
  forall (f : Type -> Type) a.
    (forall x. Serializable x => Serializable (f x), Serializable a) =>
    f a -> Result SchemaError (f a)
let round_trip_json value =
  let codec = Codec.json Schema.schema_of
  do {
    wire <- Codec.encode_result codec value
    parsed <- Json.parse (Json.stringify wire)
    Codec.decode_result codec parsed
  }
```

`Serializable` гарантирует только наличие структурного свидетеля `Schema` для
кодеков вроде `Codec.json` и `Codec.fln`. Сам по себе этот контракт не
гарантирует стабильность бинарного формата между версиями, сериализуемость
замыканий или функций либо переносимость между рантаймами; у `Redacted`,
функций, `Ref`, ленивых `Seq` и ресурсов областей намеренно нет экземпляра
`Serializable`.

## DSL кодеков

Блок `codec` — плагин `codec` пакета `std`, который файл импортирует из
`Codec`. Свидетель типа — `T.schema`.

```flick
import Codec
import Checks
# refined type Email = String where Checks.non_empty
#   deriving Schema
# type alias Profile = { email : Email; nickname : Option String }
#   deriving Schema

profile_json : PureCodec Json Profile
let profile_json =
  codec Profile.schema {
    email = field "email_address" Email.json;
    nickname = field "nickname" (option_as_null String.json);
  }
```

В блоке `codec` для схемы записи нужно указать каждое поле ровно один раз.
Пропущенное поле приводит к `std/D002`, повторное — к `std/D003`,
поле, которого нет в записи, — к `std/D004`. Если у двух полей совпадают
имена в формате передачи, возникает `std/D005`. Блок для схемы, которая
не описывает запись, приводит к `std/D007`, а поле, кодек которого
декодирует не тот тип, что у поля записи, — к `std/D012`. Блок имеет тип `PureCodec` (`Codec none none`), если все поля чистые, либо
`Codec rd none` с сервисами эффектных `field` или `on_missing` (устаревшие
псевдонимы `field_effect` и `on_missing_effect` сохранены).
При декодировании неизвестные ключи отклоняются, если к кодеку не применён
`ignore_extra_fields`.

| Поле | Кодирование `None` | Декодирование |
| - | - | - |
| `field "x" codec` | по правилам кодека | ключ обязателен |
| `field "x" (option_as_null codec)` | `null` | `null` — это `None`; отсутствие ключа — ошибка |
| `optional_field "x" codec` | ключ опускается | отсутствие ключа — `None`; присутствующее значение обрабатывается кодеком |
| `field "x" (option_as_nullish codec)` | `null` | отсутствие ключа и `null` — это `None` |
| `field "x" (Codec.tagged_option codec)` | `{"_tag": "None"}` | `{"_tag": "None"}` или `{"_tag": "Some", "value": …}` |

`field … |> on_missing (fun () -> v)` задаёт значение по умолчанию `v`
для отсутствующего ключа. Фабрика вызывается один раз на декодирование.
`null` и неверное значение по-прежнему приводят к ошибке.
`on_missing` принимает как чистую (`Unit -> a`, сохраняя `PureCodec`), так и
эффектную фабрику (`Unit ->{r; SchemaError} a`, добавляя `r` к сервисам
декодирования; `on_missing_effect` сохранён как устаревший псевдоним).

Если ни одному полю не нужны сервисы для декодирования, блок имеет тип
`PureCodec Json R` (`Codec none none Json R`). В противном случае его тип:
`Codec rd none Json R`. Эффектный кодек нельзя использовать как `PureCodec`:
это ошибка типов.

## Кодеки

| Функция | Назначение |
| - | - |
| `Codec.decode`, `Codec.encode` | эффектные вызовы, которые могут завершиться ошибкой `SchemaError` |
| `Codec.decode_result`, `Codec.encode_result` | чистые функции для `PureCodec` |
| `Codec.json schema` | каноническая форма JSON: записи как объекты, варианты как `{"_tag": "Name", "_0": …}`, `Option` как значение или `null`, `Unit` как `null`, `BigInt` как строка |
| `Codec.fln schema` | каноническая форма FLN (`Fln.Value`): записи, кортежи, списки, тегированные варианты, перечисления, числовые суффиксы фиксированной ширины, `BigInt` и `()` без потерь JSON |
| `String.json`, `Float.json_finite`, `Float.json`, `BigInt.json`, `Codec.bool`, `Codec.list` | кодеки примитивов; `Float.json_finite` отклоняет `NaN` и бесконечности при кодировании и декодировании, `Float.json` записывает их как строки |
| `Codec.transform`, `Codec.transform_result` | объединённое чистое/эффектное преобразование и преобразование через `Result` (`Codec.transform_effect` — устаревший псевдоним) |
| `Codec.transform_as schema decode encode codec` | `transform`, значения которого — значения `schema`: объединение или ошибки эндпоинта `HttpApi` отличают их от других по конструкторам, а простой `transform` этого не может |
| `Codec.check predicate message` | чистая или эффектная проверка всего декодированного значения (двухаргументная `Codec.check_effect` без сообщения остаётся отдельно) |
| `Redacted.json_reveal codec`, `Redacted.json_masked` | явные политики для `Redacted`: раскрыть содержимое или использовать одностороннее представление `"<redacted>"` |

Без одной из этих политик у `Redacted` нет представления в JSON.
Если в схеме есть поле `Redacted`, `Codec.json` отказывается кодировать
и декодировать его, а не раскрывает содержимое.

Декодер читает только собственные свойства входного значения, в которых
хранятся данные. Если одно значение повторно встречается на текущем пути
декодирования, это цикл и ошибка. Общее значение на двух разных путях
допустимо. `Json.parse` преобразует текст JSON в `Unknown`, который затем
можно декодировать.

## FLN-кодеки и сущности времени выполнения

`Fln.Codec` строит прямое декодирование `.fln` и каноническую сериализацию
поверх `Codec.fln` без промежуточного представления в JSON. Ошибки декодирования
сохраняют одновременно путь в схеме и точный исходный диапазон `.fln` (`Fln.Span`).
`Fln.Codec.decode_with` применяет настраиваемые ограничения `Fln.Limits`
(`max_depth`, `max_nodes`, `max_collection_len`, `max_input_size`), значения полей
записей по умолчанию (`decode_with_defaults`), политики обработки неизвестных полей
(`Strict`, `Ignore`, `Preserve`) и цепочки версионных миграций (`apply_migrations`).

`Fln.Entity` предоставляет открытые расширяемые реестры (`Registry`, `ComponentDef`,
`ComponentBag`, `Entity`, `Scene`) для разнородных сущностей и деревьев компонентов
времени выполнения, сопоставляемых по тегу конструктора с зарегистрированными
схемами `Schema`, с поддержкой значений по умолчанию, миграций версий, политик
неизвестных компонентов (`RejectUnknown`, `IgnoreUnknown`, `PreserveUnknown`) и
детерминированного канонического форматирования `.fln`.

```flick
import Fln.Codec
import Fln.Entity as Entity

type alias Transform = { x : Float; y : Float; layer : UInt8 }
  deriving Schema

transform_def : Entity.ComponentDef Transform
let transform_def =
  Entity.component "Transform" Transform.schema
    |> Entity.with_default_value { x = 0.0; y = 0.0; layer = 0u8 }

registry : Entity.Registry
let registry = Entity.empty_registry |> Entity.register transform_def
```

## Экспортёры и адаптеры

`Codec.json_schema root codec` точно описывает формат передачи в JSON Schema
2020-12. Если узел нельзя описать точно, функция возвращает `ExportError`
с путём к нему: `Profile.session -> JSON Schema: scoped resource has no wire
codec`.

Экспортёр отклоняет проверки без точного представления в JSON Schema,
проверки значения после преобразования, преобразования с возможной ошибкой
и эффектные преобразования, резервные варианты декодирования, `Redacted`
без политики, непрозрачные схемы (`Schema.opaque`) и `Unknown`.
Вместо них не подставляются `{}` или `true`.

Из предикатов уточнённых типов экспортёр знает `Checks.email`,
`Checks.non_empty` и `Checks.positive`. Проверки из модуля `Check`
записываются своими ключевыми словами JSON Schema, но только
если они точно выражают проверку. Например, `Check.min_items 1`
превращается в `minItems`, а `Check.lowercased` отклоняется: его шаблон
менее строг, чем сама проверка.
Для рекурсивного типа создаётся `$ref` на определение в `$defs`;
`Codec.annotate` добавляет `title` и `description`.

Из командной строки `flick schema export <Module.value> --target json-schema-2020-12|openapi-3.1 --out <file>`
(добавленная команда `std`, также вызывается как `flick std:schema export`)
запускает `Codec.json_schema` или `HttpApi.openapi` через выбранный бэкенд
проекта (`flick/js` в режиме `rt` или `effect` либо `flick/go` с
`[tools] "flick/go" = ["go"]` и без Node). При `ExportError` файл не
записывается и выводится `FLICK-D008` с указанием на экспортируемое объявление.

`Codec.standard codec` создаёт объект Standard Schema V1 с синхронной
валидацией. `Codec.standard_async codec` — эффектный вызов.
У созданного объекта метод `validate` возвращает промис, который выполняется
с сервисами и в области создания объекта. После закрытия этой области
валидация сообщает о проблеме.

`Schema.arbitrary schema` генерирует значения для тестов свойств.
Для уточнённого типа нужно задать генератор через `Schema.with_generator`.

## Готовые проверки и кодеки

`Check.apply check codec` добавляет проверку при декодировании
и кодировании. Доступны проверки длины и кодовых точек, шаблонов и форматов
строк (`Check.uuid`, `Check.base64`), границ для чисел, `BigInt`, `BigDecimal`
и `Ord`, элементов и уникальности списка, размера множеств и ключей словаря
`Codec.entries`.

В `Codec` есть готовые преобразования (`Codec.trim`,
`Codec.number_from_string`, `Codec.base64_string`, `Codec.json_string`,
`Codec.split`), литералы, словари, резервные варианты декодирования
и кодирования, эффектные проверки и кодирование XML.
Для `Duration`, `BigDecimal`, `Chunk`, `HashSet` и `HashMap` есть JSON-кодеки.
Модули `Arbitrary`, `JsonSchema` и `Differ` предоставляют генераторы,
преобразования диалектов и патчи JSON.

## Выполнение декодеров

Схемы и кодеки представлены значениями Effect Schema. `Schema a` описывает
значения `a` в программе, а кодек преобразует данные из формата передачи
в значения программы и обратно. Поэтому код JS может использовать их
напрямую с Effect. При `--declarations` они получают тип
`Schema.Codec<A, I, RD, RE>`.

По умолчанию декодеры выполняет интерпретатор Effect.
При `flick build --schema-aot` (или `[target.js] schema-aot = true`) сборка один раз
загружает модули приложения в Node.js и передаёт созданные при загрузке
кодеки в `SchemaAOTCompiler` из Effect. Результат записывается
в статический модуль `schemas.aot.js`. Средство запуска собирает те же
кодеки и подключает этот модуль до вызова `main`.

Кодеки, созданные позднее, и узлы, которые компилятор не поддерживает,
продолжают использовать интерпретатор. Если модуль больше не соответствует
программе, он пропускается с предупреждением.
Оба способа выполнения дают одинаковый результат для любых входных данных;
тест сравнивает их на случайных данных.
