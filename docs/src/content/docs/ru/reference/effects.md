---
title: "Эффекты и ошибки"
source_hash: "2a49edad410b804e"
---

Компилятор проверяет, где допустимы эффектные вызовы, какие сервисы и ошибки
содержат их строки и как обработчики их снимают (см. [Прямые эффектные вызовы](../../spec/01-direct-calls/),
[Значения вычислений и их выполнение](../../spec/02-computations/),
[Ошибки, сервисы, ресурсы и конкурентность](../../spec/05-errors-and-concurrency/)).
Сервисы, слои и сервисы хоста описаны в разделе [Сервисы, слои и хост](../services/),
типы и кинды — в разделе [о типах](../types/).

## Стадии

Начните с уроков тура об [ошибках](../../tour/errors/), [приостановленных параметрах](../../tour/tasks/)
и [ленивости](../../tour/lazy/).

Каждая стрелка каррированной функции — отдельная *стадия*. Эффектный вызов
происходит при передаче аргумента эффектной стрелке:
в `A -> B ->{R; E} C` первое применение чистое, а второе — эффектное;
в `A ->{R; E} (B -> C)` эффектный вызов происходит уже после первого аргумента.
Тело функции выполняется на последней стадии её определения, поэтому
вызовы из тела учитываются в последней стрелке сигнатуры.

```flick
# service Log =
#   info : String ->{} Unit
#
greet : String -> String ->{Log; none} String
let greet prefix name =
  Log.info name
  "\{prefix}\{name}"

hello : String ->{Log; none} String
let hello =
  greet "Hello"
```

Эффектный вызов в чистом коде вызывает `FLICK-E001`. Это относится к функции
с последней стрелкой `->`, к переданной функции, от которой ожидается
чистота, и к инициализации модуля. Пустая эффектная стрелка `->{}`
(`->{none; none}`) тождественна чистой стрелке `->`, и `flick fmt` приводит её
к `->`. Неявные эффекты, которые раньше скрывались за `->{}`, отслеживаются
явно через запечатанную иерархию сервисов `Alloc ⊆ State ⊆ IO`: `Ref.make` и
`lazy { … }` требуют `Alloc`, `Ref.get`/`Ref.set`/`Ref.modify` и `await` на
`Lazy` требуют `State`, а неаннотированные `foreign`-объявления требуют `IO`.
Значения верхнего уровня вычисляются при загрузке модуля, поэтому их
определения должны быть чистыми. `task` на верхнем уровне допустим:
его тело выполняется позже.

В `let user = Users.get id` переменная связывается с результатом вызова —
значением `User`. Аргументы вычисляются, а стадии выполняются строго
слева направо.

## Требования вызовов и границы сигнатуры

Строки всех вызовов на одной стадии объединяются, а сигнатура задаёт
верхнюю границу требований (см. [Запись и объединение строк](../../spec/03-types-and-classes/#запись-и-объединение-строк)).
Реализация функции может требовать меньше сервисов и допускать меньше видов
ошибок, чем указано в сигнатуре, но не больше. При превышении границы возникает
`FLICK-E002`; сообщение перечисляет все лишние сервисы и ошибки:

```flick
# type UserId = UserId String
# type alias User = { name : String }
# type error NotFound = NotFound UserId
# service Users =
#   get : UserId ->{; NotFound} User
# service Log =
#   info : String ->{} Unit
#
load_name : UserId ->{Users, Log; NotFound} String
let load_name id =
  let user = Users.get id
  Log.info user.name
  user.name
```

Порядок элементов строки не имеет значения, повторяющиеся элементы
учитываются один раз. `r1 + r2` объединяет две строки одного кинда:

```flick
both : Eff r1 e1 a -> Eff r2 e2 b ->{r1 + r2; e1 + e2} (a, b)
let both left right =
  (await left, await right)
```

Для переданной функции используются строки из ожидаемого типа.
Если это переменные строк вызываемой функции, их значения определяются
по вызовам в теле переданной функции:

```flick
# service Log =
#   info : String ->{} Unit
#
log_all : List Float ->{Log; none} Unit
let log_all = List.each (fun n -> Log.info "number")
```

Комбинаторы стандартной библиотеки с одинаковой семантикой для чистых и
эффектных функций (`List.{map,filter,filter_map,flat_map,fold_left,each}`,
`Seq.{fold,each}`, `Collections.{fold,each}`, `Chunk.each`,
`Option.{map,bind,filter,filter_map,exists,match_,or_else_some,zip_with}`,
`Result.{map,map_err,bind,map_both,match_,or_else}`, `Codec.{transform,check}`,
`field`, `on_missing`, `SubscriptionRef`, `SynchronizedRef`, `Filter.make`,
`RequestResolver.from_function`, `Config.map`, `Http.Client.{map_request,map_request_input}`,
`Effect.{match_cause,match_cause_eager}` и преобразования `Stream`/`Channel`/`Sink`)
имеют по одной сигнатуре. Выведя строки переданной функции, компилятор
выбирает подходящую [специализацию по эффектам](../syntax/#специализация-по-эффектам).
Эффектные обходы выполняются последовательно и останавливаются на первой
типизированной ошибке. У отдельных функций `*_effect` семантика может отличаться.
Например, `Effect.filter_map_effect` (фильтрует по `Option`),
`Effect.replicate_effect` (запускает эффект на каждой итерации),
`DateTime.zone_make_named_effect` (возвращает `Result`), `Request.complete_effect`
(принимает холодный `Eff`), `Logger.write_effect` (возвращает `Eff`),
`Codec.{catch_decoding_effect,catch_encoding_effect}` (колбэк поднимает
`SchemaError` напрямую вместо `Result`), `Codec.check_effect` (двухаргументная
проверка без сообщения), `RequestResolver.set_delay_effect` и отдельные
комбинаторы `Stream`/`Channel`/`Sink` (`Stream.map_effect_par`,
`Stream.flatten_effect`, `Stream.from_effect`, `Channel.from_effect`,
`Channel.acquire_release_effect` и др.).

Значение, связанное `let` без типа, оставляет строки такого вызова
мономорфными: их определяют использования значения, а строки, которые ничто
не определило, закрываются пустыми. Тогда возможна чистая специализация.
`let c = Codec.transform (* 2) (/ 2) Float.json_finite` — это
`PureCodec Json Float`, как и с аннотацией `let c : PureCodec Json Float`, и
строка у `c` одна: использовать его и как `PureCodec`, и там, где ожидается
`Codec {Names} none Json Float`, — ошибка `FLICK-T003`. Функция вроде
`let m = List.map f` по-прежнему обобщает свои строки.

Если ожидаемый тип не задан, последняя стрелка лямбды становится эффектной
тогда и только тогда, когда в её теле есть эффектный вызов.
Поэтому `fun x -> normalize_name x` имеет тип `String -> String`,
`fun x -> task { Users.get x }` — чистая функция, создающая `Eff`, а
`fun x -> Users.get x` имеет тип `UserId ->{Users; NotFound} User`.

Там, где ожидаются эффектная функция или `Eff`, можно передать значение,
которому нужно меньше сервисов и которое возвращает меньше ошибок.
Чистую функцию тоже можно передать вместо эффектной: компилятор
преобразует её в эффектную. Обратного преобразования нет:
эффектная функция никогда не считается чистой.

### Строки, вычисленные `type let`

[`type let`](../syntax/#типы-строки-и-кинды) над `ServiceRow` задаёт общую
для сигнатур политику строк: `left + right` объединяет две строки, а
`{-Log | r}` убирает из строки `Log`. Вызов вычисляется там, где записан
тип, и проверка значений затем сверяет тело с полученной строкой. Вызов
заменяет целую строку, в том числе в стрелке: `->{ProductionNeeds r}`.

```flick
# service Log =
#   info : String ->{} Unit
# service Config =
#   mode : Unit ->{} String
#
type JoinServices : ServiceRow -> ServiceRow -> ServiceRow
type let JoinServices left right = left + right

type WithoutLog : ServiceRow -> ServiceRow
type let WithoutLog r = {-Log | r}

type LogNeeds : ServiceRow -> ServiceRow -> ServiceRow
type let LogNeeds inputs body = JoinServices inputs (WithoutLog body)

with_log : Layer ri el {Log} -> Eff rb eb a -> Eff (LogNeeds ri rb) (el + eb) a
let with_log layer work = task {
  provide layer { await work }
}
```

`LogNeeds {Config} {Log, Config}` равно `{Config}`: входы слоя и то, что
кроме `Log` нужно телу, каждое один раз, в любом порядке. На переменной
строки маска остаётся, `WithoutLog r` равно `{-Log | r}`, пока `r`
неизвестна; `r = none` никогда не выбирается. Политика вычисляет только
сигнатуру: без `provide` тело выше по-прежнему требует `Log`
(`FLICK-E002`). Маска на переменной убирает сервис по имени, поэтому
`{-Store | s}` — безопасный вход для слоя `Store Int`, а строка, которая
может содержать `Store String`, по-прежнему даёт `FLICK-E019`. `ErrorRow`
там, где ожидается `ServiceRow`, — ошибка кинда (`FLICK-T002`).

Политика может спросить строку об имени: `Services.HasName {Log} r` и
`Errors.HasName {; Timeout} e` дают `Yes`, когда строка содержит
единственное имя первой строки — по объявлению, а не по аргументам, — и
`No`, когда строка закрыта без него или маскирует его. Пока неизвестная
часть строки может содержать имя, ответ откладывается. Первая строка без
имён или с несколькими именами даёт `FLICK-T096` там, где нужен ответ.
Ответ ничего не говорит об обработчике: `Services.HasName {Store Int} r`
равно `Yes` и для `{Store String}`, а к провайдеру по-прежнему применяется
`FLICK-E019`.

```flick
# import Row exposing (Truth(..))
# service Log =
#   info : String ->{} Unit
# type error Timeout = Timeout
#
type NeedsAudit : ErrorRow -> ServiceRow
type let NeedsAudit errors =
  if Errors.HasName {; Timeout} errors then {Log} else none
```

`NeedsAudit {; Missing, Timeout}` равно `{Log}`, а `NeedsAudit {; Missing}`
— `none`. `NeedsAudit {; Missing | e}` ждёт, пока станет известна `e`, а
`NeedsAudit {; -Timeout | e}` равно `none`. `if` использует `Truth` из
`Row`, поэтому модуль импортирует его: `import Row exposing (Truth(..))`.

`match` разбирает `Eff r e a`, как любой конструктор типа, поэтому
политика может изменить ошибки задачи, сохранив её сервисы и результат.
С [`Row.MapTypes`](../classes/#примитивы-строк) она проходит по полям
записи:

```flick
# type error Missing = Missing String
# type WithoutMissing : ErrorRow -> ErrorRow
# type let WithoutMissing e = {; -Missing | e}
#
type OnTaskErrors : (ErrorRow -> ErrorRow) -> Type -> Type
type let OnTaskErrors change t =
  match t with
  | Eff r e a -> Eff r (change e) a
  | other -> other

type PublicJobs : Type -> Type
type let PublicJobs = Row.MapTypes (OnTaskErrors WithoutMissing)
```

`PublicJobs { fetch : Eff {Clock} {; Missing, Timeout} Int; version : Int }`
равно `{ fetch : Eff {Clock} {; Timeout} Int; version : Int }`. Эффектная
стрелка не является `Eff` и попадает во вторую ветвь, а неизвестный `t`,
который ещё может оказаться `Eff`, ждёт. `if` и `match` проверяют только
выбранную ветвь: `If Yes Int (Patch Int)` равно `Int`, а `Patch Int`,
который не является записью, даёт `FLICK-T096` там, где ветвь выбрана, — в
вызове, которому известно условие. Кинды каждой ветви всё равно
проверяются там, где она записана.

[Пример вычисляемых записей](https://github.com/bondiano/flick-lang/tree/main/examples/type-level-records) запускает `PublicJobs` вместе с
обработчиком. Обработчик заменяет `Missing` на `0`, а `Timeout` пропускает
дальше. Тесты примера проходят все три пути.

## Пустые строки: `none`

`none` — литерал пустой строки: он обозначает отсутствие сервисов или
ожидаемых ошибок (см. [Unit, Never и пустые строки](../../spec/02-computations/#unit-never-и-пустые-строки)).
Он подходит любому кинду строк. В зависимости от позиции это может быть
строка сервисов, ошибок или захватов. Все записи ниже обозначают
закрытую строку без элементов и хвоста:

| Запись | Где используется |
| - | - |
| `none` | любая позиция строки: `->{none; E}`, `Eff none none a`, `Layer none none {Clock}` |
| ничего | одна сторона стрелки: в `->{; E}` нет сервисов, в `->{R}` нет ошибок |
| `->{}` | то же, что чистая стрелка `->` (`flick fmt` приводит к `->`) |
| `{}` | строка в фигурных скобках: `Eff {} {} a` |

В стрелке перед `;` всегда записывается строка сервисов, а после него —
строка ошибок. Поэтому `->{; AppError}` и `->{none; AppError}` обозначают
один тип. Без `;` строка всегда содержит сервисы:
`->{Log}` означает `->{Log; none}`. Для ошибок нужно оставить `;`,
как в `->{; AppError}`.
`flick fmt` опускает пустые строки в стрелках: `->{none; E}` становится
`->{; E}`, `->{Log; none}` — `->{Log}`, а `->{none; none}` и `->{}` — `->`.
Завершающий `;` перед пропущенной строкой ошибок тоже удаляется.
Автоматически добавляемые сигнатуры используют те же сокращения.
В остальных позициях `none` сохраняется, например в `Eff none none a`.

```flick
# import App
#
# service Log =
#   info : String -> Unit
#
fail : String ->{; AppError} a
# let fail = App.fail

log_line : String ->{Log} Unit
# let log_line = Log.info
```

Поскольку `a ->{} b` и `a -> b` — один и тот же тип
([Чистота, пустые строки и иерархия `Alloc ⊆ State ⊆ IO`](../../spec/02-computations/#чистота-пустые-строки-и-иерархия-alloc--state--io)),
полиморфные функции высшего порядка (`(a ->{r; e} b)^c -> … ->{r; e} …`)
напрямую инстанцируются в чистую `->` при `r = none` и `e = none`. Выделение
памяти, разделяемое состояние (`Ref`/`Lazy`) и ввод-вывод хоста отслеживаются
явно через запечатанную встроенную иерархию сервисов `Alloc ⊆ State ⊆ IO`
(`Detached`, `NoControl`; поставляются корневыми раннерами, их нельзя передать
через пользовательский `provide` или скрыть маской).

`none` — не тип. Это не `Unit` (одно значение), не `Never` (нет значений)
и не `None` из `Option`. Записи `x : none` и `none -> Float` вызывают
`FLICK-T002`, как и `Eff Unit Unit a`: у `Unit` кинд `Type`, а не кинд
строки. Внутри строки `none`, как и переменная строки, обозначает строку
целиком. Поэтому `{Log, none}` вызывает `FLICK-T002`; нужно писать `{Log}`.

Правила проверки `none`:

- `Errors none` — это `Never`. Если `Errors e` с неизвестным `e`
  сопоставляется с `Never`, `e` становится `none`.
- Сигнатура задаёт верхнюю границу требований. Поэтому тело без требований
  подходит для любой строки, а функцию с `none` можно использовать там,
  где разрешено больше сервисов или ошибок.
- Строками связаны только `->` и `Eff`. Под любым другим конструктором
  строки должны совпадать: `List (Eff {Log} none Unit)` не подходит как
  `List (Eff {Log, Clock} none Unit)` (`FLICK-T003`).
- Параметр неизвестного типа, применённый к аргументу, считается чистой
  функцией, поэтому `let run = fun h -> h ()` и затем `run f` с эффектной
  `f` — это `FLICK-T003`. Эффектный колбэк получает тип из ожидаемого типа,
  из сигнатуры или из аргумента, если функцию применяют там же, где она
  записана: `(fun h -> h ()) f` и `f |> fun h -> h ()` проверяются без
  ошибок. Ошибка указывает на `h` и предлагает аннотацию,
  `fun (h : Unit ->{Log} Unit) -> h ()`.
- Если к концу объявления ограничения не определили строку, она становится
  `none`. Например, выведенная функция, которая не вызывает сервисы,
  получает пустую строку сервисов, а не свободную переменную строки.
- В сгенерированном коде пустая строка представлена как `never`
  в `Effect<A, E, R>`: так [Effect](https://effect.website/docs/v4/getting-started/the-effect-type)
  обозначает отсутствие требований или ошибок.

## `task` и `await`

`task { body }` создаёт `Eff r e a`, но не запускает вычисление.
Вызовы из тела определяют строки `r` и `e`. `await t` выполняет `t`
один раз в текущем файбере и снимает ровно один слой: ожидание
`Eff r e (Eff r2 e2 a)` даёт `Eff r2 e2 a`. Оператор `await` также принимает
[ленивые значения](#lazy) и значения других типов с
[экземпляром `Awaitable`](#awaitable).

`Effect.void : Eff none none Unit` — холодное вычисление, которое возвращает
`()`, не требует сервисов и не имеет ожидаемых ошибок. Передавайте его туда,
где аргумент `Eff` не должен ничего делать: само `()` — значение, а не
вычисление. `await Effect.void` запускает его; то же значение можно ожидать
повторно или передать в `Effect.all Effect.Sequential [Effect.void, Effect.void]`.

Функция, принимающая `Eff`, сама решает, когда его выполнять.
Но если в качестве аргумента записан эффектный вызов, он выполнится
ещё до начала работы функции. В этом случае предупреждение `FLICK-E003`
предлагает передать `task { … }`.

Функция может сама принимать аргумент незапущенным: параметр с пометкой
`~`, `~(Eff r e a)`, получает записанный там runtime-вызов как вычисление,
которое создал бы `task { … }`. Комбинаторы стандартной библиотеки,
выполняющие вычисление, помечают его, поэтому `Effect.or_die (Database.query q)`,
`timeout 500 (Http.get url)` и `Effect.retry policy (fetch id)` обходятся
без `task`; значение `Eff`, переданное туда, передаётся как есть.

```flick
twice : ~(Eff r e Int)^c ->{r; e} Int
let twice job = await job + await job
```

- `twice (count ())` выполняет `count ()` дважды, по разу на каждый `await`.
- Пометка не входит в тип: она относится к сигнатуре, хранится в интерфейсе
  модуля и действует там, где функция вызвана по имени. Конвейер `x |> f`
  по-прежнему сначала вычисляет `x`.
- `~` ставится только на параметр типа `Eff` (`FLICK-T076`).

### `Awaitable`

`await value` вызывает `Awaitable.await value`. В `Awaitable t r e a` тип
операнда `t` определяет требуемые сервисы `r`, возможные типизированные
ошибки `e` и тип результата `a`. Во Flick есть экземпляры для `Eff`
и `Lazy`. Добавим ещё один для `Ready`, который хранит готовое значение.

```flick
type Ready a = Ready a

instance Awaitable (Ready a) {} {} a =
  let await (Ready x) = x

unwrap : Awaitable t r e a => t ->{r; e} a
let unwrap value = await value

answer : Unit -> Int
let answer () = unwrap (Ready 42)
```

Функция `unwrap` принимает значения всех трёх типов. Для `Int` экземпляра
`Awaitable` нет, поэтому для `await 42` компилятор выдаст ошибку
[`E-AWAITABLE-MISSING`](../errors/e-awaitable-missing/).

## `lazy`

`lazy { body }` создаёт `Lazy r e a`. Как и `task`, он пока ничего не
выполняет, но первый `await` выполняет тело — в том файбере, который ждёт, —
а каждый следующий `await` получает тот же исход, не выполняя тело заново:
значение, типизированную ошибку или дефект. `lazy e` — это `lazy { e }`.

```flick
# type error Missing = Missing
# service Users =
#   find : Int ->{; Missing} String
names : Int ->{State, Users; Missing} (String, String)
let names id =
  let name = lazy { Users.find id }
  (await name, await name)
```

- Создание выделяет ячейку, как `Ref.make`, поэтому требует `Alloc`
  (`FLICK-E001` в чистой функции).
- `await` значения `Lazy r e a` требует `{State | r}` и может завершиться
  ошибками `e` (поскольку `Alloc ⊆ State`, функции, которая одновременно создаёт
  и ожидает `Lazy`, достаточно `State`). Файберы, одновременно ожидающие одно
  значение, разделяют одно выполнение. Ожиданием управляет рантайм.
- Прерывание не запоминается. Если файбер, выполняющий тело, прерван,
  следующий `await` выполнит тело снова; ожидавшие его файберы прерывания
  не видят.
- Тело выполняется синхронно в том файбере, который форсирует `lazy`, поэтому
  операция `abort` может раскрутиться к обработчику в этом файбере (сбрасывая
  ячейку), тогда как операция `control` не может его разорвать: `lazy` требует
  `NoControl r` (`FLICK-E017`), и всякое `Detached r` влечёт `NoControl r`.
- Значение, которое никто не ждёт, тело не выполняет.
- `Lazy` хранит захваченное телом и ошибку, с которой оно завершилось,
  поэтому не может пережить `scope` удерживаемого ресурса.

`let lazy x = e` связывает ленивое значение, принадлежащее только своей
функции, как `let mut` связывает переменную. Единственный способ чтения,
`await x`, в первый раз выполняет `e`, а затем возвращает сохранённый исход.
Замыкание или `task` не могут использовать эту переменную (`FLICK-G005`).
Общую ячейку создаёт `lazy { … }`. Значение, присвоенное `let lazy mut`
до первого `await`, отменяет выполнение `e`.

```flick
# service Config =
#   load : Unit ->{} String
banner : Bool ->{Config} String
let banner verbose =
  let lazy config = Config.load ()
  if verbose then await config else "quiet"
```

Формальные правила — в `docs/formal/lazy.md`. В Lean `lazy` и `await` для
`Lazy` входят в типизированное ядро, поэтому их покрывают его теоремы
корректности, а `formal/Formal/Lazy.lean` доказывает, что между двумя сбросами
инициализатор запускается не больше одного раза и что вычисленная ячейка
сохраняет свой исход. `formal/Formal/RT/LazyCell.lean` доказывает единственный
запуск из списка выше (R9) для любого чередования шагов ячейки. `let lazy` и
параметры `~` в эти доказательства не входят, и ни одно из них не доказывает
корректность компилятора или среды выполнения.

## Ожидаемые ошибки

`type error E = E T …` объявляет ошибку с единственным конструктором `E`.
Модуль и имя определяют номинальную идентичность ошибки, а `T …` — поля
конструктора. У `type error E` полей нет. Данные ошибки могут жить дольше
кода, в котором она возникла. Поэтому ячейка (`Ref`), вычисление (`Eff`),
слой, эффектная функция или `Unknown` в полях ошибки вызывают `FLICK-E005`,
в том числе если они входят в состав других типов.

У ошибки могут быть параметры типа. Например, `type error RetryExhausted e =
RetryExhausted e Float` сохраняет последнюю причину, а `type error SendFailed a =
SendFailed a` возвращает значение, которое не удалось отправить.
Строка различает ошибки по имени, а не по аргументам, поэтому содержит
не более одной `RetryExhausted`. Если в одной строке встречаются две такие
ошибки, их аргументы должны совпадать (`FLICK-T003`). Представление
в TypeScript устроено так же: `_tag` ошибки не зависит от её аргументов,
объединение ошибок содержит каждый тег один раз, а `catchTag` сужает его
до одного типа.

`try … with` обрабатывает ошибки своего тела. Ошибка удаляется из строки
только тогда, когда ветвь без условия `when` охватывает все её значения.
Ветвь с условием или частичный образец оставляет ошибку в строке.
Переменная или `_` соответствует любой ошибке как значению `Errors e`, где
`e` — все ошибки тела: как одну ошибку её можно использовать, только если тело
бросает лишь её.
Требования обработчиков добавляются к требованиям всего выражения:

```flick
# type UserId = UserId String
# type alias User = { name : String }
# type error NotFound = NotFound UserId
# service Users =
#   get : UserId ->{; NotFound} User
# type error DbUnavailable = DbUnavailable
# find_user : UserId ->{Users; NotFound, DbUnavailable} User
# let find_user = Users.get
#
find_optional : UserId ->{Users; DbUnavailable} Option User
let find_optional id =
  try
    Some (find_user id)
  with
  | NotFound _ -> None
```

Ветвь с образцом, который соответствует не ошибке, вызывает `FLICK-E007`.

Одна ветвь обработки ошибок в `try … with` или `catch` может объединять
несколько объявленных типов ошибок через `|`. Все альтернативы должны
связывать одни и те же имена с согласованными типами данных
(`FLICK-S012` / `FLICK-T003`); каждая ошибка, чьи альтернативы в ветви без
`when` покрывают все её значения, удаляется из строки. Смешивать образец
ошибки с операцией эффекта (`| NotFound _ | Ask.ask ()`) запрещено
(`FLICK-E007`), а избыточные альтернативы дают предупреждение `FLICK-T010`:

```flick
# type error Unauthorized = Unauthorized String
# type error Forbidden = Forbidden String
# type error NotFound = NotFound String
# fetch : Int ->{; Unauthorized, Forbidden, NotFound} String
# let fetch n = if n == 0 then Fail.fail (Unauthorized "u") else if n == 1 then Fail.fail (Forbidden "f") else Fail.fail (NotFound "n")
#
load_or_err : Int ->{} Result String String
let load_or_err n =
  try Ok (fetch n) with
  | Unauthorized msg | Forbidden msg | NotFound msg -> Err msg
```

Постфиксный `catch` — синтаксический сахар над `try … with` только для
типизированных ошибок с тем же порядком вычисления, вычитанием строк,
захватами и правилами изменяемости:

```flick
# type error FileNotFound = FileNotFound String
# type error InvalidConfig = InvalidConfig String
# type alias Config = { host : String }
# default_config : Config
# let default_config = { host = "localhost" }
# load_config : String ->{; FileNotFound, InvalidConfig} Config
# let load_config path = Fail.fail (FileNotFound path)
# load_backup : String ->{} Config
# let load_backup _ = default_config
#
read_config : String ->{} Config
let read_config path =
  load_config path catch
  | FileNotFound _ -> default_config
  | InvalidConfig details -> load_backup details
```

Приоритет `catch` слабее всех инфиксных операторов, а ведущий `|` обязателен
даже для одной ветви. Конвейер внутри ветви восстановления принадлежит этой
ветви; чтобы передать в конвейер результат всего `catch`, поставьте скобки
(`(load id catch | NotFound _ -> guest) |> format`), а для перехвата ошибок
из ветви восстановления заключите внутренний `catch` в скобки
(`(a catch | E -> b) catch | F -> c`). Ветви операций (`| S.op x -> …`),
ветви `return`, ветви `Fail.fail p` и `resume` в `catch` отклоняются
(`FLICK-E007` / `FLICK-T001`); для обработки операций эффектов используйте
`try … with`. Обработчик устанавливается до вычисления левого выражения,
условия `when` и тела восстановления выполняются вне этого обработчика
(поэтому ошибка того же номинального типа уходит во внешний обработчик, а не
в следующие ветви), чистые значения `Err` и холодные `task { … }` не
затрагиваются, а оператор `?` для `Option` не может пересекать границу
возврата `catch`.

### Строки ошибок, вычисленные `type let`

Политика восстановления над `ErrorRow` называет то, что оставляет `try`:
сначала из тела убираются ошибки, которые снимает ветвь, затем
добавляются ошибки самого обработчика, который выполняется вне тела.
Политика может принимать другую как аргумент и применяться частично:

```flick
# type error Missing = Missing String
# type JoinServices : ServiceRow -> ServiceRow -> ServiceRow
# type let JoinServices left right = left + right
#
type WithoutMissing : ErrorRow -> ErrorRow
type let WithoutMissing e = {; -Missing | e}

type AfterCatch : (ErrorRow -> ErrorRow) -> ErrorRow -> ErrorRow -> ErrorRow
type let AfterCatch transform handler body = transform body + handler

type AfterMissing : ErrorRow -> ErrorRow -> ErrorRow
type let AfterMissing = AfterCatch WithoutMissing

recover_with :
  (String -> Eff rh eh a) -> Eff rb eb a -> Eff (JoinServices rb rh) (AfterMissing eh eb) a
let recover_with fallback work = task {
  try await work with
  | Missing path -> await (fallback path)
}
```

`AfterMissing {; BadBackup} {; Missing, Offline}` равно
`{; BadBackup, Offline}`; резервный путь, который сам может завершиться
`Missing`, возвращает `{; Missing, Offline}`. Ошибку снимает только ветвь,
которая её покрывает: с условием, даже `when true`, или с образцом одного
значения, `Missing "cache"`, тело по-прежнему завершается `Missing`, и
сигнатура с `AfterMissing` даёт `FLICK-E002`; для такого тела подходит
`AfterCatch (fun e -> e)`. Ошибка — тег своего объявления: маска
`A.Missing` сохраняет `B.Missing`, а одно объявление с двумя типами данных,
`Failed Int` и `Failed String`, даёт `FLICK-T003` там, где строка
используется.

### `result { … }`

`result { body }` — энергичная граница типизированных ошибок: блок выполняется
один раз в текущем файбере, обычное значение оборачивается в `Ok`, а любая
типизированная ошибка — в `Err`, давая `Result (Errors e) a`. Это сокращение
для канонического обработчика `try`:

```flick
# type UserId = UserId String
# type alias User = { name : String }
# type error NotFound = NotFound UserId
# type error DbUnavailable = DbUnavailable
# service Users =
#   get : UserId ->{; NotFound, DbUnavailable} User
#
load_result : UserId ->{Users} Result (Errors {NotFound, DbUnavailable}) User
let load_result id =
  result {
    Users.get id
  }
```

- `result { … }` снимает типизированные ошибки тела с внешней строки ошибок,
  сохраняя требования к сервисам `r` и открытую строку ошибок `e`. Если тело не
  бросает типизированных ошибок, `Errors none` упрощается до `Never`
  (`Result Never a`); для одной ошибки `E` тип `Errors {E}` совпадает с `E`.
- Если тело не требует сервисов (`r = none`), `result { … }` снимает все
  типизированные ошибки и даёт чистое выражение: блок допустим и под чистой
  стрелкой `->`, и в эффектных функциях.
- Блок не разворачивает вложенный `Result` (`result { Err e }` даёт
  `Ok (Err e)`) и не запускает холодные значения `Eff` или `Lazy`, возвращённые
  из тела (для их запуска нужен `await` внутри блока).
- В `Err` попадают только типизированные ошибки: дефекты (`Effect.die`),
  прерывание файбера и раскрутка эффектов `abort`/`control` проходят насквозь,
  как в `try`.
- Слово `result` контекстно только непосредственно перед `{`; в остальных
  местах это обычное имя. Чтобы вызвать функцию с именем `result` с литералом
  записи, заключите функцию в скобки: `(result) { field = 1 }`.

`Errors e` преобразует строку ошибок в тип: `Errors none` — это `Never`,
`Errors {NotFound}` — это `NotFound`. `from_result` завершает вычисление
с ошибкой из `Err`. Для `Result NotFound a` строка ошибок — `{NotFound}`.
`Result String a` не подходит: вместо строки нужна объявленная ошибка:

```flick
# type alias User = { name : String }
# type error NotFound = NotFound String
#
checked : Result NotFound User ->{; NotFound} User
let checked = from_result
```

Значение `Errors e` можно разобрать как в ветви функции, так и в ветви
`match`. Образец `NotFound id` соответствует ошибке `NotFound` из строки.
Ветви без условия должны покрывать каждую ошибку закрытой строки, иначе
компилятор выдаст `FLICK-T009`,
а исправление добавляет недостающие ветви; строке с переменной нужна ещё ветвь
для остальных ошибок, а ветвь с ошибкой вне закрытой строки вызывает
`FLICK-T003`. `match` чист и не убирает ошибок из строки. Если ошибки значения
ещё не известны, как у переменной `try`, их задают образцы, в начале ветви или
внутри неё: в строку входят названные ими ошибки, а для остальных она остаётся
открытой, если ветвь без условия сопоставляется с любой ошибкой:

```flick
# type alias UserId = String
# type error NotFound = NotFound UserId
# type error DbUnavailable = DbUnavailable
# service Users =
#   get : UserId ->{; NotFound, DbUnavailable} String
#
problem : Errors {NotFound, DbUnavailable} -> String
let problem = fun
  | NotFound id -> "no user " ++ id
  | DbUnavailable -> "try again later"

name_or_problem : UserId ->{Users} String
let name_or_problem id =
  try Users.get id with
  | e -> problem e
```

Значение одной ошибки подходит туда, где ожидаются ошибки строки, в которой
она есть: в ветви `match`, в результате функции или в аргументе. Так функция
переводит одну строку ошибок в другую, как это нужно `Exit.map_error` и
`Layer.catch`. Это правило о значении, а не о построенных из него типах:
функция, возвращающая `NotFound`, не становится функцией, возвращающей
`Errors {NotFound, DbUnavailable}`, поэтому там пишут `fun x -> f x`. Если
ожидаемая строка ещё не известна, первая ошибка делает её строкой из одной
этой ошибки; строку значения, которое может быть одной из нескольких ошибок,
пишут явно:

```flick
# type alias UserId = String
# type error NotFound = NotFound UserId
# type error DbUnavailable = DbUnavailable
# type error Http404 = Http404 UserId
# type error Http503
#
to_http : Errors {NotFound, DbUnavailable} -> Errors {Http404, Http503}
let to_http = fun
  | NotFound id -> Http404 id
  | DbUnavailable -> Http503

mapped : Exit {NotFound, DbUnavailable} String -> Exit {Http404, Http503} String
let mapped = Exit.map_error to_http _
```

`Fail.fail` завершает вычисление с ошибкой напрямую. Вторая строка стрелки —
это эффект `Fail`: `->{Fail {NotFound}; }` то же, что `->{; NotFound}`, а ветка
`try` его ловит, в виде `| NotFound _ ->` или полностью
`| Fail.fail (NotFound _) ->`:

```flick
# type error NotFound = NotFound String
#
find : String ->{Fail {NotFound};} Int
let find name = Fail.fail (NotFound name)

found : String -> Int
let found name =
  try find name with
  | Fail.fail (NotFound _) -> 0
```

## Что может приостановиться: `Async`

Явное ожидание таймера, ввода-вывода или другого файбера требует `Async`
в строке. Примеры включают `Effect.sleep : Duration ->{Async} Unit`,
`Database.query`, `Http.Client.get`, `Fiber.join` и `Queue.take`. Обычные
эффектные вызовы и рекурсивные циклы имеют точки прерывания (в том числе под
`Alloc`, `State` и `IO`). Пустая строка не гарантирует завершения или атомарного
выполнения.
Рантайм также координирует работу [общих ленивых ячеек](#lazy). Чистые
вызовы и встроенные Sync-стадии UI остаются синхронными. У `Async` нет
операций. Планировщик обрабатывает его на корне, поэтому он может быть у
`main` и у задач `spawn` и `parallel`. `provide Async` — `FLICK-E016`.

```flick
wait : Float ->{Async} Unit
foreign wait from "./timers.mjs" "wait"

twice : Unit ->{Async} Unit
let twice () =
  wait 1
  wait 2
```

`foreign`, в строке которого есть `Async`, — вызов, результат JS которого —
промис; без него — вызов, который возвращается сразу. Если `foreign effect`
приостанавливается в ожидании асинхронной работы хоста, его сигнатура должна
объявлять `Async`. Приостановка для работы с хостом без этого объявления
считается дефектом. Вызов операции, требующей `Async`, из строки без этого
эффекта даёт `FLICK-E002`. Исправление добавляет `Async` в сигнатуру, `Eff`
или аргумент-строку, как в `Handlers none`.

## Эффекты и handlers

`effect E params =` объявляет эффект. Его операции вызываются так же, как
операции сервиса, `E.op x`, и вызову нужен `E` в строке его стадии. Перед
именем операции можно указать, как возвращается ветка handler для неё:

- `tail`, по умолчанию: ветка — значение операции;
- `abort`: операция не возвращается, поэтому её результат — своя
  переменная, `forall b. … -> b` (`FLICK-E014`), а ветка — значение handler;
- `control`: ветка — значение handler, а `resume` — остаток тела, который
  возвращает значение handler.

Сервис — эффект, у которого все операции `tail`: другой класс в `service` —
это `FLICK-E013`. Слова `effect`, `tail`, `abort` и `control` — ключевые
только там.

`try … with` обрабатывает операции так же, как ошибки. Ветка
`| E.op p… -> h` принимает аргументы вызова; `| return p -> h` принимает
значение тела, и тогда значение handler — `h`. Ветка `return` у handler
одна, без guard, и подходит под любое значение (`FLICK-E015`); без неё
значение тела и есть значение handler. Эффект уходит из строки тела, когда
ветки без guard принимают все аргументы каждой его операции; остальные его
вызовы уходят к handler снаружи. Ветки выполняются там, где стоит handler:
то, что им нужно, берётся из охватывающей стадии, а сбой ветки `tail`
принадлежит handler, и `try` внутри тела его не видит. Так же и тогда, когда
операцию вызвал файбер тела: scope между вызовом и handler закрываются, и ни
ожидание файбера, ни `Effect.exit` этого сбоя не видят. Дефект ветки `tail` и
её прерывание приходят в место вызова: их видят `Effect.catch_defect` и
`Effect.exit` вокруг вызова, и тело может продолжиться.

Эффект может принимать аргументы типов, как `Ask a` ниже. Handler отвечает на
один экземпляр — тот, для которого типизированы его ветки: `Ask String` в
`with_name`. Операцию он находит по имени, поэтому тело может выполнять `Ask`
только в этом экземпляре, а переменная строки тела, которая может держать
`Ask` с другими аргументами, — это `FLICK-E019`: уберите его из переменной,
`{-Ask | r}`, или назовите экземпляр, `{Ask String | r}`, как делает
`with_name`. `Ask Int` и `Ask String` остаются разными при подстановке, внутри
данных и в полиморфных аргументах, а `-Ask Int` — это `FLICK-T002`: `-` убирает
все экземпляры имени.

```flick
effect Ask a =
  ask : Unit ->{} a

effect Emit a =
  control emit : a ->{} Unit

effect Throw =
  abort throw : forall b. String ->{} b

with_name : forall a r e. String -> (Unit ->{Ask String | r; e} a) ->{r; e} a
let with_name name body =
  try body () with
  | Ask.ask () -> name

collect : forall a r e. (Unit ->{Emit a | r; e} Unit) ->{r; e} List a
let collect body =
  try body () with
  | Emit.emit x -> [x] ++ resume ()
  | return () -> []

attempt : forall a r e. (Unit ->{Throw | r; e} a) ->{r; e} Result String a
let attempt body =
  try Ok (body ()) with
  | Throw.throw message -> Err message
```

`abort` закрывает scope, из которых выходит, до запуска своей ветки. Ветка
`control`, которая закончилась без вызова `resume`, отпускает остаток тела,
и его scope тоже закрываются; второй вызов `resume` — дефект. `resume`
держит регион handler и поэтому остаётся в ветках: сохранённый в ячейке,
созданной снаружи, он даёт `FLICK-G002`:

```flick fail G002
# import Ref
#
# effect Emit a =
#   control emit : a ->{} Unit
# zero : Unit ->{} Int
# let zero () = 0
#
escaped : (Unit ->{Emit Int; none} Int) ->{State} Int
let escaped body =
  let cell = Ref.make zero
  try body () with
  | Emit.emit _ ->
    // FLICK-G002: `resume` stays in the arms of its handler
    Ref.set cell resume
    0
```

`provide S impl { body }` обрабатывает в теле сервис `S` записью
`impl : S.Impl`, каждую операцию её полем. Запись передаётся по имени или в
скобках: `provide S ({ op = … }) { … }`. То, что нужно её операциям, берётся в
месте `provide`, как для веток `try`. Ошибки операций приходят в место вызова,
как у [слоя](../services/#слои-и-provide): `try` в теле их видит. Эффект
обрабатывают ветки `try` (`FLICK-E016`).

```flick
# service Greeter =
#   greet : String ->{} String
#
greeter : Greeter.Impl
let greeter = { greet = ("hello, \{_}") }

greeted : Unit ->{} String
let greeted () = provide Greeter greeter { Greeter.greet "ada" }
```

```flick
# type error Lost = Lost String
#
# service Greeter =
#   greet : String ->{; Lost} String
#
missed : Unit ->{} String
let missed () = provide Greeter ({ greet = fun name -> Fail.fail (Lost name) }) {
  try Greeter.greet "ada" with
  | Lost name -> "no \{name}"
}
```

Задача, которую запускают `spawn`, `parallel`, гонки, `timeout`, `Effect.cached`,
конкурентные комбинаторы коллекций (`Effect.for_each`, `Effect.all`,
`Effect.partition`, `Effect.validate`, `Effect.filter`,
`Effect.filter_map_effect`) или `run` у `FiberSet`, `FiberMap` и `FiberHandle`,
выполняется в собственном файбере. Handler эффекта с операцией `control` или
`abort` находится в файбере, который его установил, поэтому такой задаче нужен
`Detached r`: ни у одного эффекта её сервисов нет ни той, ни другой операции.
Это ограничение требуется и для работы, зарегистрированной в регионе:
финализатора, освобождения ресурса, слушателя. Такая работа выполняется при
закрытии `scope`, когда обработчик мог уже отпустить тело, и ни `control`, ни
`abort` не могут раскрутиться обратно к нему. Инициализатор `lazy` выполняется
синхронно в форсирующем файбере, поэтому требует только суперкласс
`NoControl r` (без операций `control`; `abort` разрешён). Компилятор выводит
`Detached r` и `NoControl r` из строки; функция, которая запускает или
удерживает обособленную работу с сервисами переменной строки, указывает
`Detached r` в своей сигнатуре, а строящая только `lazy` — `NoControl r`.
Недопустимый эффект `control` или `abort`, либо переменная строки без
ограничения — это `FLICK-E017`:

```flick
# effect Emit a =
#   control emit : a ->{} Unit
# collect : forall a r e. (Unit ->{Emit a | r; e} Unit) ->{r; e} List a
# let collect body =
#   try body () with
#   | Emit.emit x -> [x] ++ resume ()
#   | return () -> []
#
both_of :
  forall r e c a.
  (Detached r, Send c, Send a, Send e) => (Eff r e a)^c -> (Eff r e a)^c ->{r; e} (a, a)
let both_of first second = parallel first second

children : Unit ->{} (List Int, List Int)
let children () =
  parallel (task { collect (fun () -> Emit.emit 1) }) (task { collect (fun () -> Emit.emit 2) })
```

Ветка `tail` выполняется в стеке вызывающего кода, который может относиться к
Sync-стадии. Вызов внутри ветки, требующий эффекта с операцией `control`,
`Async` или переменной строки, даёт `FLICK-E018`, если операция их не
объявляет и они не покрыты обработчиком внутри ветки.

Handlers работают на обеих целях. Ветке `control` нужно, чтобы тело ждало
как корутина: её выполняют Go и собственный рантайм Flick на JavaScript
(`[target.js] runtime = "rt"`), а адаптер Effect (`[target.js] runtime = "effect"`) её не выполняет и
сообщает `FLICK-P012`.
